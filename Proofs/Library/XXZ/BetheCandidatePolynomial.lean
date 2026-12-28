/- Port of this project's lean/XXZ/BetheCandidatePolynomial.lean, using the cleared numerator directly to Lean 4.36. -/
import XXZ.FcTransferSites

/-! Cancellation of the apparent denominators produces the scalar transfer
polynomial of degree at most the number of sites. -/
noncomputable section
open Complex Polynomial Finset Function
namespace XXZ.Bethe.Candidate

private structure Factor where
  dx : ℂ
  c : ℂ
  dy : ℂ

private def linear (f : Factor) : ℂ[X] := C f.dx*X+C f.c

/-- The coefficients of 1 and Y after reducing modulo Y² = X²-1. -/
private def reduceFactors : List Factor → ℂ[X] × ℂ[X]
  | [] => (1,0)
  | f::fs =>
    let (E,O) := reduceFactors fs
    (linear f*E+C f.dy*(X^2-1)*O,linear f*O+C f.dy*E)

private theorem reduce_eval (fs : List Factor) (x y : ℂ) (hy : y^2=x^2-1) :
    (reduceFactors fs).1.eval x+y*(reduceFactors fs).2.eval x =
      (fs.map (fun f => f.dx*x+f.c+f.dy*y)).prod := by
  induction fs with
  | nil => simp [reduceFactors]
  | cons f fs ih =>
    rw [List.map_cons,List.prod_cons,←ih]
    simp only [reduceFactors,linear,eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_one,eval_C]
    linear_combination -f.dy*((reduceFactors fs).2.eval x)*hy

private theorem reduce_degree (fs : List Factor) : (reduceFactors fs).1.natDegree≤fs.length ∧
    ((reduceFactors fs).2=0 ∨ (reduceFactors fs).2.natDegree+1≤fs.length) := by
  induction fs with
  | nil => simp [reduceFactors]
  | cons f fs ih =>
    let E := (reduceFactors fs).1
    let O := (reduceFactors fs).2
    have he : E.natDegree ≤ fs.length := ih.1
    have hl : (linear f).natDegree≤1 :=
      (natDegree_add_le _ _).trans (max_le (by simpa using natDegree_mul_le (p:=C f.dx) (q:=X)) (by simp))
    have hx : (C f.dy*(X^2-1)).natDegree≤2 :=
      (natDegree_C_mul_le ..).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    have e1 : (linear f*E).natDegree≤fs.length+1 := by
      have hh := natDegree_mul_le (p:=linear f) (q:=E); omega
    have e2 := (natDegree_C_mul_le f.dy E).trans he
    have eo : (C f.dy*(X^2-1)*O).natDegree≤fs.length+1 ∧ (linear f*O).natDegree≤fs.length := by
      rcases ih.2 with hh|hh
      · change O=0 at hh; simp [hh]
      · change O.natDegree+1≤fs.length at hh
        have h1 := natDegree_mul_le (p:=C f.dy*(X^2-1)) (q:=O)
        have h2 := natDegree_mul_le (p:=linear f) (q:=O)
        omega
    exact ⟨(natDegree_add_le _ _).trans (max_le e1 eo.1),
      Or.inr (Nat.succ_le_succ ((natDegree_add_le _ _).trans (max_le eo.2 e2)))⟩

def rapidityPolynomial {m : ℕ} (η : ℂ) (A : Fin m → ℂ) : ℂ[X] :=
  ∏ i, (X-C (cosh (2*A i+η)))

private def factors {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ) : List Factor :=
  (List.ofFn fun j => Factor.mk (cosh η) (-cosh (2*δ j)) (sinh η)) ++
  (List.ofFn fun i => Factor.mk (cosh (2*η)) (-cosh (2*A i+η)) (-sinh (2*η)))

def numerator {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ) : ℂ[X] :=
  let f := reduceFactors (factors η δ A)
  C 2*(f.1+C (sinh η)*f.2)

theorem numerator_degree {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ) :
    (numerator η δ A).natDegree≤L+m := by
  have b := reduce_degree (factors η δ A)
  simp only [factors,List.length_append,List.length_ofFn] at b
  apply (natDegree_C_mul_le ..).trans
  apply (natDegree_add_le _ _).trans (max_le b.1 _)
  apply (natDegree_C_mul_le ..).trans
  rcases b.2 with hz|hn
  · change (reduceFactors (factors η δ A)).2=0 at hz
    rw [hz,natDegree_zero]; omega
  · exact (Nat.le_succ _).trans hn

set_option maxHeartbeats 800000 in
theorem numerator_eval {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ) (z : ℂ) :
    sinh z*(numerator η δ A).eval (cosh z) =
      (sinh z+sinh η)*(latticeSitePolynomial δ).eval (cosh (z+η))*
        (rapidityPolynomial η A).eval (cosh (z-2*η)) +
      (sinh z-sinh η)*(latticeSitePolynomial δ).eval (cosh (z-η))*
        (rapidityPolynomial η A).eval (cosh (z+2*η)) := by
  let f := factors η δ A
  let E := (reduceFactors f).1.eval (cosh z)
  let O := (reduceFactors f).2.eval (cosh z)
  have hz : sinh z^2=cosh z^2-1 := by linear_combination -cosh_sq_sub_sinh_sq z
  have ev := reduce_eval f (cosh z) (sinh z) hz
  have od := reduce_eval f (cosh z) (-sinh z) (by simpa using hz)
  have plus :
      E+sinh z*O=(latticeSitePolynomial δ).eval (cosh (z+η))*
        (rapidityPolynomial η A).eval (cosh (z-2*η)) := by
    refine ev.trans ?_
    simp only [f,factors,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,comp_apply,
      latticeSitePolynomial,rapidityPolynomial,eval_prod,eval_sub,eval_X,eval_C,cosh_add,cosh_sub]
    apply congrArg₂ (· * ·) <;> apply prod_congr rfl <;> intro i _ <;> ring
  have minus :
      E-sinh z*O=(latticeSitePolynomial δ).eval (cosh (z-η))*
        (rapidityPolynomial η A).eval (cosh (z+2*η)) := by
    rw [sub_eq_add_neg, ← neg_mul]
    refine od.trans ?_
    · simp only [f,factors,List.map_append,List.prod_append,List.map_ofFn,List.prod_ofFn,comp_apply,
        latticeSitePolynomial,rapidityPolynomial,eval_prod,eval_sub,eval_X,eval_C,cosh_add,cosh_sub]
      apply congrArg₂ (· * ·) <;> apply prod_congr rfl <;> intro i _ <;> ring
  simp only [numerator,eval_mul,eval_add,eval_C]
  change sinh z*(2*(E+sinh η*O))=_
  rw [mul_assoc (sinh z+sinh η),mul_assoc (sinh z-sinh η),←plus,←minus]
  ring

theorem rapidityPolynomial_dvd {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ)
    (simple : Injective (fun i => cosh (2*A i+η)))
    (rows : ∀ i, (numerator η δ A).eval (cosh (2*A i+η))=0) :
    rapidityPolynomial η A ∣ numerator η δ A := by
  apply Fintype.prod_dvd_of_coprime
  · intro i j ne
    exact isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (simple.ne ne)).isUnit
  · intro i
    exact dvd_iff_isRoot.mpr (rows i)

private theorem cosh_difference (η u A : ℂ) :
    cosh (2*u+η)-cosh (2*A+η)=2*sinh (u+(A+η))*sinh (u-A) := by
  have a := cosh_add (u+(A+η)) (u-A)
  have b := cosh_sub (u+(A+η)) (u-A)
  rw [show u+(A+η)+(u-A)=2*u+η by ring] at a
  rw [show u+(A+η)-(u-A)=2*A+η by ring] at b
  linear_combination a-b

private theorem root_convert (η u A : ℂ)
    (hc : sinh (u+(A+η))≠0) (hd : sinh (u-A)≠0) :
    transferRootFirst A η u*(cosh (2*u+η)-cosh (2*A+η)) =
        cosh ((2*u+η)-2*η)-cosh (2*A+η) ∧
    transferRootSecond A η u*(cosh (2*u+η)-cosh (2*A+η)) =
        cosh ((2*u+η)+2*η)-cosh (2*A+η) := by
  rw [cosh_difference,show (2*u+η)-2*η=2*(u-η)+η by ring,cosh_difference,
    show (2*u+η)+2*η=2*(u+η)+η by ring,cosh_difference]
  have h₁ : sinh ((A+η)-u) = -sinh (u-η-A) := by rw [←sinh_neg]; congr 1; ring
  have h₂ : sinh (A-u) = -sinh (u-A) := by rw [←sinh_neg]; congr 1; ring
  have h₃ : sinh (A+η+u)=sinh (u+(A+η)) := by congr 1; ring
  constructor
  · unfold transferRootFirst
    rw [h₁,h₂,h₃,show u-η+(A+η)=A+u by ring]
    field_simp [hd,hc]
  · unfold transferRootSecond
    rw [show u+η+(A+η)=u+(A+η)+η by ring,show u+η-A=u-A+η by ring]
    field_simp [hd,hc]

theorem numerator_transfer {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ)
    (u : ℂ) (hu : TransferSpectralParameterRegular η A u) :
    siteTransferEigenvalue L η A (latticeSitePolynomial δ) u *
        (rapidityPolynomial η A).eval (cosh (2*u+η)) =
      (numerator η δ A).eval (cosh (2*u+η)) / (2*sinh η^2)^L := by
  let z := 2*u+η
  let Q := rapidityPolynomial η A
  let P := latticeSitePolynomial δ
  let c := (2*sinh η^2)^L
  have one : (∏ i, transferRootFirst (A i) η u)*Q.eval (cosh z)=Q.eval (cosh (z-2*η)) := by
    simp only [Q,rapidityPolynomial,eval_prod,eval_sub,eval_C,eval_X,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    obtain ⟨a,b,c,d⟩ := hu.2.2.2 i
    exact (root_convert η u (A i) c d).1
  have two : (∏ i, transferRootSecond (A i) η u)*Q.eval (cosh z)=Q.eval (cosh (z+2*η)) := by
    simp only [Q,rapidityPolynomial,eval_prod,eval_sub,eval_C,eval_X,←prod_mul_distrib]
    apply prod_congr rfl; intro i _
    obtain ⟨a,b,c,d⟩ := hu.2.2.2 i
    exact (root_convert η u (A i) c d).2
  have hv : sinh z≠0 := hu.1
  have n := numerator_eval η δ A z
  change ((1+sinh η/sinh z)*(P.eval (cosh (2*(u+η)))/c)*(∏ i,transferRootFirst (A i) η u)+
    P.eval (cosh (2*u))/c*((1-sinh η/sinh z)*(∏ i,transferRootSecond (A i) η u)))*Q.eval (cosh z)=_
  rw [add_mul,mul_assoc _ (∏ i,transferRootFirst (A i) η u),one,
    mul_assoc _ ((1-sinh η/sinh z)*_),mul_assoc (1-sinh η/sinh z),two,
    show 2*(u+η)=z+η by dsimp [z]; ring,show 2*u=z-η by dsimp [z]; ring]
  rw [sub_add_cancel]
  change _=(numerator η δ A).eval (cosh z)/c
  by_cases cc : c=0
  · simp [cc]
  have num : (numerator η δ A).eval (cosh z) =
      ((sinh z+sinh η)*P.eval (cosh (z+η))*Q.eval (cosh (z-2*η))+
       (sinh z-sinh η)*P.eval (cosh (z-η))*Q.eval (cosh (z+2*η)))/sinh z :=
    (eq_div_iff hv).mpr ((mul_comm ..).trans n)
  rw [num]
  field_simp [cc,hv]

/-- A regular solution of the site Bethe equations gives a polynomial
of degree at most L agreeing with the original transfer formula wherever
that formula has nonzero rapidity denominators. -/
theorem exists_candidate_polynomial {L m : ℕ} (η : ℂ) (δ : Fin L → ℂ) (A : Fin m → ℂ)
    (simple : Injective (fun i => cosh (2*A i+η)))
    (rows : ∀ i, (numerator η δ A).eval (cosh (2*A i+η))=0) :
    ∃ T : ℂ[X], T.natDegree≤L ∧ ∀ u, TransferSpectralParameterRegular η A u →
      T.eval (cosh (2*u+η))=siteTransferEigenvalue L η A (latticeSitePolynomial δ) u := by
  let Q := rapidityPolynomial η A
  let c := (2*sinh η^2)^L
  obtain ⟨T,hT⟩ := rapidityPolynomial_dvd η δ A simple rows
  have qd : Q.natDegree=m := by
    change (Lagrange.nodal univ (fun i => cosh (2*A i+η))).natDegree=m
    simp [Lagrange.natDegree_nodal]
  have q0 : Q≠0 := by simp [Q,rapidityPolynomial,prod_ne_zero_iff,X_sub_C_ne_zero]
  have td : T.natDegree≤L := by
    by_cases t0 : T=0
    · simp [t0]
    · have d := numerator_degree η δ A
      rw [hT,natDegree_mul q0 t0,qd] at d
      omega
  refine ⟨C c⁻¹*T,(natDegree_C_mul_le ..).trans td,fun u hu => ?_⟩
  have ne : Q.eval (cosh (2*u+η)) ≠ 0 := by
    simp only [Q,rapidityPolynomial,eval_prod,eval_sub,eval_X,eval_C,prod_ne_zero_iff]
    intro i _
    rw [cosh_difference]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (hu.2.2.2 i).2.2.1) (hu.2.2.2 i).2.2.2
  apply (mul_right_cancel₀ ne)
  have eq := numerator_transfer η δ A u hu
  rw [hT,eval_mul] at eq
  rw [eq]
  simp [c,Q,div_eq_mul_inv,mul_assoc,mul_comm]

end XXZ.Bethe.Candidate
