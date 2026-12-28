import XXZ.BetheTransferCrossing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Algebra.Polynomial.BigOperators

/-! Applying the auxiliary diagonal matrix diag(1,exp u) and extracting
one exp u from each local matrix makes its entries affine polynomials in
exp(2u). When the auxiliary spin is traced out, the diagonal factors
cancel. Crossing symmetry then gives a polynomial in cosh(2u+η). -/
noncomputable section
open Complex Polynomial Finset Function
open scoped BigOperators
namespace XXZ.Bethe.TransferPolynomial

section PolynomialRow
variable {I : Type*} [DecidableEq I]

private def diagonalWeight (η d : ℂ) : ℂ[X] :=
  C (exp d/(2*sinh η))*X-C (exp (-d)/(2*sinh η))

private theorem diagonalWeight_eval (η d u : ℂ) :
    (diagonalWeight η d).eval (exp (2*u)) = exp u*sinh (u+d)/sinh η := by
  by_cases hη : sinh η=0
  · simp [diagonalWeight,hη]
  simp only [diagonalWeight,eval_sub,eval_mul,eval_C,eval_X,
    show sinh (u+d)=(exp (u+d)-exp (-(u+d)))/2 from rfl,neg_add,
    show 2*u=u+u by ring,exp_add,exp_neg]
  field_simp [exp_ne_zero,hη]

private def gauge (u : ℂ) (b : Bool) := if b then exp u else 1

private theorem gauge_ne (u : ℂ) (b : Bool) : gauge u b ≠ 0 := by cases b <;> simp [gauge]

private def polyR (a b : I) (η d : ℂ) (P : (I → Bool) → ℂ[X]) (x : I → Bool) : ℂ[X] :=
  if x a=x b then diagonalWeight η (d+η)*P x
  else diagonalWeight η d*P x+(if x a then X else 1)*P (x ∘ Equiv.swap a b)

private theorem polyR_degree (a b : I) (η d : ℂ) (P : (I → Bool) → ℂ[X]) {k : ℕ}
    (bound : ∀ x, (P x).natDegree ≤ k) (x : I → Bool) :
    (polyR a b η d P x).natDegree ≤ k+1 := by
  have w (d : ℂ) : (diagonalWeight η d).natDegree ≤ 1 := by
    apply (natDegree_sub_le _ _).trans (max_le _ _)
    · exact (natDegree_C_mul_le _ _).trans_eq natDegree_X
    · simp
  have mul (A : ℂ[X]) (hA : A.natDegree≤1) (y : I → Bool) :
      (A*P y).natDegree≤k+1 := (natDegree_mul_le ..).trans
        ((Nat.add_le_add hA (bound y)).trans_eq (Nat.add_comm 1 k))
  unfold polyR
  split_ifs with he hb
  · exact mul _ (w _) _
  · exact (natDegree_add_le _ _).trans (max_le (mul _ (w _) _) (mul X (by simp) _))
  · exact (natDegree_add_le _ _).trans (max_le (mul _ (w _) _) (mul 1 (by simp) _))

private theorem polyR_eval (a b : I) (η d u k : ℂ) (P : (I → Bool) → ℂ[X])
    (w : SpinAmplitudes I) (h : ∀ x, (P x).eval (exp (2*u)) = k*gauge u (x a)*w x)
    (x : I → Bool) :
    (polyR a b η d P x).eval (exp (2*u)) =
      (k*exp u)*gauge u (x a)*localR a b η (u+d) w x := by
  by_cases he : x a=x b
  · simp [polyR,localR,he,diagonalWeight_eval,h,add_assoc]
    ring
  · have gx : (x ∘ Equiv.swap a b) a=x b := by simp
    simp only [polyR,localR,ite_eq_right he,eval_add,eval_mul,diagonalWeight_eval,h,gx,swapSpin]
    cases e₁ : x a <;> cases e₂ : x b <;> simp_all [gauge,two_mul,exp_add] <;> ring

private def polyRow (a : I) (η : ℂ) (δ : I → ℂ) :
    List I → ((I → Bool) → ℂ[X]) → (I → Bool) → ℂ[X]
  | [], P => P
  | b::bs, P => polyR a b η (-δ b) (polyRow a η δ bs (polyR a b η (δ b) P))

private theorem polyRow_degree (a : I) (η : ℂ) (δ : I → ℂ) (bs : List I)
    (P : (I → Bool) → ℂ[X]) {k : ℕ} (bound : ∀ x, (P x).natDegree ≤ k)
    (x : I → Bool) : (polyRow a η δ bs P x).natDegree≤k+2*bs.length := by
  induction bs generalizing k P x with
  | nil => simpa [polyRow] using bound x
  | cons b bs ih =>
    have z := polyR_degree a b η (-δ b) _
      (ih _ (polyR_degree a b η (δ b) P bound)) x
    simpa only [polyRow,List.length_cons,Nat.mul_add,Nat.mul_one] using
      z.trans_eq (by omega)

private theorem polyRow_eval (a : I) (η u : ℂ) (δ : I → ℂ) (bs : List I)
    (P : (I → Bool) → ℂ[X]) (w : SpinAmplitudes I) (k : ℂ)
    (h : ∀ x, (P x).eval (exp (2*u)) = k*gauge u (x a)*w x) (x : I → Bool) :
    (polyRow a η δ bs P x).eval (exp (2*u)) =
      (k*exp u^(2*bs.length))*gauge u (x a)*inhomogeneousSpinRow a η δ bs u w x := by
  induction bs generalizing P w k x with
  | nil => simpa [polyRow,inhomogeneousSpinRow] using h x
  | cons b bs ih =>
    have e := polyR_eval a b η (-δ b) u _ _ _
      (ih _ _ _ (polyR_eval a b η (δ b) u k P w h)) x
    simp only [polyRow,inhomogeneousSpinRow,sub_eq_add_neg,List.length_cons,Nat.mul_add,
      Nat.mul_one,pow_add,pow_two]
    rw [e]
    ring

private def diagEntryPolynomial (η : ℂ) (δ : I → ℂ) (bs : List I) (s : Bool)
    (w : SpinAmplitudes I) (x : I → Bool) : ℂ[X] :=
  polyRow none η (Option.elim' 0 δ) (bs.map some)
    (fun y => C (auxKet s w y)) (addAux s x)

private theorem diagEntryPolynomial_eval (η u : ℂ) (δ : I → ℂ) (bs : List I) (s : Bool)
    (w : SpinAmplitudes I) (x : I → Bool) :
    (diagEntryPolynomial η δ bs s w x).eval (exp (2*u)) =
      exp (2*u)^bs.length * inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u
        (auxKet s w) (addAux s x) := by
  have h (y : Option I → Bool) :
      (C (auxKet s w y)).eval (exp (2*u)) = (gauge u s)⁻¹*gauge u (y none)*auxKet s w y := by
    by_cases he : y none=s <;> simp [auxKet,he,gauge_ne]
  have e := polyRow_eval none η u (Option.elim' 0 δ) (bs.map some) _ _ _ h (addAux s x)
  rw [show addAux s x none=s from rfl,List.length_map] at e
  unfold diagEntryPolynomial
  rw [e,pow_mul,show exp (2*u)=exp u^2 by rw [two_mul,exp_add,pow_two]]
  simp [mul_comm,gauge_ne]

/-- Each matrix element of the physical traced double row is a Laurent
polynomial in exp(2u) whose exponents lie between -L and L. -/
theorem trace_laurent (η : ℂ) (δ : I → ℂ) (bs : List I)
    (w : SpinAmplitudes I) (x : I → Bool) :
    ∃ P : ℂ[X], P.natDegree≤2*bs.length ∧ ∀ u : ℂ, P.eval (exp (2*u)) =
      exp (2*u)^bs.length * partialTrace
        (inhomogeneousSpinRow none η (Option.elim' 0 δ) (bs.map some) u) w x := by
  let P := fun s => diagEntryPolynomial η δ bs s w x
  have db (s : Bool) : (P s).natDegree≤2*bs.length := by
    simpa [P,diagEntryPolynomial] using polyRow_degree none η (Option.elim' 0 δ) (bs.map some)
      (fun y => C (auxKet s w y)) (k:=0) (fun _ => by simp) (addAux s x)
  exact ⟨P false+P true,(natDegree_add_le _ _).trans (max_le (db false) (db true)),fun u => by
    simp [P,diagEntryPolynomial_eval,partialTrace,mul_add]⟩

end PolynomialRow

private theorem average_exp (η u d : ℂ) :
    exp (d*(2*u)) + exp (d*(2*(-u-η))) =
      2*(exp (-(d*η))*cosh (d*(2*u+η))) := by
  have p : exp (-(d*η))*exp (d*(2*u+η))=exp (d*(2*u)) := by
    rw [←exp_add]; congr 1; ring
  have q : exp (-(d*η))*exp (-(d*(2*u+η)))=exp (d*(2*(-u-η))) := by
    rw [←exp_add]; congr 1; ring
  rw [cosh]
  linear_combination -p-q

/-- Averaging the Laurent expansion at u and at -u-η converts each pair
of opposite exponential powers to one Chebyshev polynomial. -/
theorem exists_polynomial_of_crossing (L : ℕ) (η : ℂ) (F : ℂ → ℂ)
    (P : ℂ[X]) (hd : P.natDegree≤2*L)
    (hp : ∀ u : ℂ, P.eval (exp (2*u))=exp (2*u)^L * F u)
    (hc : ∀ u, F (-u-η)=F u) :
    ∃ T : ℂ[X], T.natDegree≤L ∧ ∀ u, T.eval (cosh (2*u+η))=F u := by
  let d := fun i : ℕ => (i:ℤ)-(L:ℤ)
  let b := fun i : ℕ => P.coeff i * exp (-((d i:ℂ)*η))
  let T : ℂ[X] := ∑ i ∈ range (2*L+1), C (b i)*Chebyshev.T ℂ (d i)
  have deg : T.natDegree≤L := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have bd := mem_range.mp hi
    have absd : (d i).natAbs≤L := by dsimp [d]; omega
    exact (natDegree_C_mul_le ..).trans ((Chebyshev.natDegree_T ℂ (d i)).trans_le absd)
  have repr (u : ℂ) : F u=∑ i ∈ range (2*L+1), P.coeff i*exp ((d i:ℂ)*(2*u)) := by
    have e (i : ℕ) : exp ((d i:ℂ)*(2*u))=exp (2*u)^i/exp (2*u)^L := by
      simp only [d,Int.cast_sub,Int.cast_natCast,sub_mul,exp_sub,exp_nat_mul]
    simp_rw [e,←mul_div_assoc]
    rw [←sum_div,←eval_eq_sum_range' (Nat.lt_succ_of_le hd),hp]
    field_simp
  refine ⟨T,deg,fun u => ?_⟩
  simp only [T,eval_finsetSum,eval_mul,eval_C,Chebyshev.T_complex_cosh]
  apply mul_left_cancel₀ (two_ne_zero : (2:ℂ)≠0)
  rw [show (2:ℂ)*F u=F u+F (-u-η) by rw [hc,two_mul],repr u,repr (-u-η),
    ←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only [b]
  linear_combination -(P.coeff i)*average_exp η u (d i)

theorem sectorTransfer_laurent (L M : ℕ) (η : ℂ) (δ : Fin L → ℂ)
    (s t : XXZ.Sector L M) : ∃ P : ℂ[X], P.natDegree≤2*L ∧
      ∀ u, P.eval (exp (2*u))=exp (2*u)^L*inhomogeneousSectorTransfer L M η δ u s t := by
  simpa [inhomogeneousSectorTransfer] using trace_laurent η δ
    (List.ofFn (id : Fin L → Fin L)) (basisAmplitude t) (sectorBits s)

/-- A single matrix of degree at most L represents the actual transfer
matrix in its physical magnetization sector at all spectral parameters. -/
theorem sectorTransfer_polynomial (L M : ℕ) {η : ℂ} (hη : sinh η ≠ 0)
    (δ : Fin L → ℂ) :
    ∃ T : Matrix (XXZ.Sector L M) (XXZ.Sector L M) ℂ[X],
      (∀ s t, (T s t).natDegree≤L) ∧
        ∀ u s t, (T s t).eval (cosh (2*u+η))=inhomogeneousSectorTransfer L M η δ u s t := by
  have one (s t : XXZ.Sector L M) : ∃ Q : ℂ[X], Q.natDegree≤L ∧
      ∀ u, Q.eval (cosh (2*u+η))=inhomogeneousSectorTransfer L M η δ u s t := by
    obtain ⟨P,hd,hp⟩ := sectorTransfer_laurent L M η δ s t
    exact exists_polynomial_of_crossing L η _ P hd hp (fun u =>
      congrFun (congrFun (inhomogeneousSectorTransfer_crossing L M hη δ u) s) t)
  choose T hd ht using one
  exact ⟨T,hd,fun u s t => ht s t u⟩

end XXZ.Bethe.TransferPolynomial
