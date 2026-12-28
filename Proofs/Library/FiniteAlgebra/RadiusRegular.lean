import XXZ.PhaseThreeRadiusWronskian
import XXZ.PhaseThreePrimitiveLimit

/-! Rational continuation of the companion equation. Adapted from
Lean 4.19 XXZ.PhysicalBaxterRationalContinuation 13–66 and
XXZ.PhysicalOperatorWronskian 83–225. The required real identities
are supplied here by (F) on the simultaneous basis at each positive
real parameter. -/
noncomputable section
open Complex Polynomial Matrix Finset
namespace XXZ.Arithmetic.Exterior.Wronskian
open Step33 Step37 Step61.Fixed.Comparison

private abbrev Parameter := {η : ℂ // ‖exp (-η)‖<1}
private def q (a : Parameter) := exp (-a.val)
private def Regular (f : Parameter→ℂ) : Prop :=
  ∃ P D : ℂ[X], ∀ a, D.eval (q a)≠0 ∧ f a=P.eval (q a)/D.eval (q a)

private theorem poly (P : ℂ[X]) : Regular (fun a => P.eval (q a)) :=
  ⟨P,1,fun _ => by simp⟩
private theorem const (b : ℂ) : Regular (fun _ => b) := by simpa using poly (C b)
private theorem add {f g : Parameter→ℂ} (F : Regular f) (G : Regular g) :
    Regular (fun a => f a+g a) := by
  obtain ⟨p,d,h⟩ := F
  obtain ⟨b,c,j⟩ := G
  refine ⟨p*c+b*d,d*c,fun a => ?_⟩
  obtain ⟨nd,ef⟩ := h a
  obtain ⟨nc,eg⟩ := j a
  simp only [eval_mul,eval_add,ef,eg]
  exact ⟨mul_ne_zero nd nc,by field_simp⟩

private theorem mul {f g : Parameter→ℂ} (F : Regular f) (G : Regular g) :
    Regular (fun a => f a*g a) := by
  obtain ⟨p,d,h⟩ := F
  obtain ⟨b,c,j⟩ := G
  exact ⟨p*b,d*c,fun a => by
    simp only [eval_mul,(h a).2,(j a).2]
    exact ⟨mul_ne_zero (h a).1 (j a).1,div_mul_div_comm ..⟩⟩

private theorem sub {f g : Parameter→ℂ} (F : Regular f) (G : Regular g) :
    Regular (fun a => f a-g a) := by
  simpa only [neg_one_mul,←sub_eq_add_neg] using add F (mul (const (-1)) G)

private theorem sum {I : Type*} (s : Finset I) (f : I→Parameter→ℂ)
    (h : ∀ i∈s, Regular (f i)) : Regular (fun a => ∑ i∈s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact add (h i (mem_insert_self ..)) (ih (fun j hj => h j (mem_insert_of_mem hj)))


private def RegularMatrix {I : Type*} (A : Parameter→Matrix I I ℂ) :=
  ∀ i j, Regular (fun a => A a i j)

section RegularOperations
variable {I : Type*}

private theorem rconst (M : Matrix I I ℂ) : RegularMatrix (fun _ => M) := fun i j => const (M i j)
private theorem radd {A B : Parameter→Matrix I I ℂ} (hA : RegularMatrix A) (hB : RegularMatrix B) :
    RegularMatrix (fun a => A a+B a) := fun i j => add (hA i j) (hB i j)
private theorem rsub {A B : Parameter→Matrix I I ℂ} (hA : RegularMatrix A) (hB : RegularMatrix B) :
    RegularMatrix (fun a => A a-B a) := fun i j => sub (hA i j) (hB i j)
private theorem rsmul {c : Parameter→ℂ} {A : Parameter→Matrix I I ℂ}
    (hc : Regular c) (hA : RegularMatrix A) : RegularMatrix (fun a => c a • A a) :=
  fun i j => mul hc (hA i j)
private theorem rmul [Fintype I] {A B : Parameter→Matrix I I ℂ} (hA : RegularMatrix A) (hB : RegularMatrix B) :
    RegularMatrix (fun a => A a*B a) := fun i j =>
  sum univ (fun k a => A a i k*B a k j) (fun k _ => mul (hA i k) (hB k j))
private theorem rsum {J : Type*} (T : Finset J) (A : J→Parameter→Matrix I I ℂ)
    (hA : ∀ k∈T, RegularMatrix (A k)) : RegularMatrix (fun a => ∑ k ∈ T, A k a) := by
  intro i j
  simp only [Matrix.sum_apply]
  exact sum T _ (fun k h => hA k h i j)

end RegularOperations

private theorem posPower (k : ℕ) : Regular (fun a => (q a)^k) := by simpa using poly (X^k)
private theorem negPower (k : ℕ) : Regular (fun a => ((q a)⁻¹)^k) := by
  refine ⟨1,X^k,fun a => ?_⟩
  simp [q,exp_ne_zero,inv_pow]
private theorem rdiff (i k : ℕ) : Regular (fun a => difference (q a) i k) :=
  sub (mul (negPower _) (posPower _)) (mul (posPower _) (negPower _))

private theorem rpivot (k : ℕ) (pos : 0<k) : Regular (fun a => (difference (q a) k 0)⁻¹) := by
  refine ⟨X^k,1-(X^k)^2,fun a => ?_⟩
  have nq : q a≠0 := exp_ne_zero _
  have less := pow_lt_one₀ (norm_nonneg (q a)) a.property pos.ne'
  have reg : 1-((q a)^k)^2≠0 := by
    intro h
    have e := congrArg norm (sub_eq_zero.mp h)
    simp only [norm_one,norm_pow] at e
    exact (pow_lt_one₀ (pow_nonneg (norm_nonneg _) _) less (by decide : 2≠0)).ne e.symm
  simp only [eval_sub,eval_one,eval_pow,eval_X,difference,pow_zero,mul_one,inv_pow]
  refine ⟨reg,?_⟩
  rw [inv_eq_one_div,div_eq_div_iff (by simpa [difference,inv_pow] using pivot_ne nq a.property pos) reg]
  field_simp


theorem spin_eq (n k : ℕ) (η : ℂ) :
    spinA n η k = if k ≤ 2*n then physical n η (min k (2*n-k)) else 0 := by
  ext i j
  simp only [spinA,matrixCoeff,baxter,Matrix.map_apply,finsetSum_coeff,coeff_monomial,Finsupp.single_apply]
  split
  next h =>
    let a : Fin (2*n+1) := ⟨k,by omega⟩
    rw [sum_eq_single a]
    · simp [a]
    · intro l _ ne
      exact ite_eq_right (fun e => ne (Fin.ext e))
    · simp
  next h =>
    exact sum_eq_zero fun a _ => ite_eq_right (by omega)

private theorem rA (n k : ℕ) : RegularMatrix (fun a => spinA n a.val k) := by
  simp only [spin_eq]
  split
  next hk =>
    let l := min k (2*n-k)
    intro i j
    refine ⟨(cleared n l i j).map (Int.castRingHom ℂ),
      (denominator n l).map (Int.castRingHom ℂ),fun a => ?_⟩
    dsimp only
    rw [physical_eq n a.property (k := min k (2*n-k)) (by omega),eval_map,eval_map]
    refine ⟨denominator_ne_complex n l (exp_ne_zero _) a.property,?_⟩
    change (numericC (q a) (denominator n l))⁻¹ * numericC (q a) (cleared n l i j) =
      numericC (q a) (cleared n l i j) / numericC (q a) (denominator n l)
    rw [div_eq_mul_inv,mul_comm]
  next => exact rconst 0

private theorem rterm (n i k : ℕ) : RegularMatrix (fun a => term (q a) (spinA n a.val) i k) := by
  unfold term
  apply radd (rsmul (rdiff _ _) (rA _ _))
  split
  · exact rconst 0
  · exact rsmul (rdiff _ _) (rA _ _)

private theorem rpair (n k : ℕ) : RegularMatrix (fun a => pair (q a) (spinA n a.val) k) := by
  exact rsum univ _ (fun i _ => rsmul (mul (negPower _) (posPower _)) (rmul (rA _ _) (rA _ _)))

private theorem rtarget (n k : ℕ) :
    RegularMatrix (fun a => target (2*n) (q a) (spinA n a.val) k) := by
  unfold target
  apply rsub (rconst _) (rsmul (const _) (rsub _ (rpair _ _)))
  split
  · exact rconst 0
  · exact rpair _ _

private theorem rcoefficient (n k : ℕ) :
    RegularMatrix (fun a => coefficient (2*n) (q a) (spinA n a.val) k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => simpa only [coefficient] using (rconst (0:Matrix (Sector (2*n) n) _ ℂ))
    | succ k =>
      simp only [coefficient]
      exact rsmul (rpivot _ (by omega)) (rsub (rtarget _ _)
        (rsum univ _ (fun i _ => rmul (ih i.val i.isLt) (rterm n i.val _))))

private theorem rtruncated (n k : ℕ) :
    RegularMatrix (fun a => truncate (2*n) (q a) (spinA n a.val) k) := by
  unfold truncate
  split
  · exact rcoefficient _ _
  · exact rconst 0

private def defect (n k : ℕ) (η : ℂ) :=
  let z := exp (-η)
  let A := spinA n η
  ∑ i : Fin (k+1), truncate (2*n) z A i.val * term z A i.val (k-i.val) - target (2*n) z A k

private theorem rdefect (n k : ℕ) : RegularMatrix (fun a => defect n k a.val) :=
  rsub (rsum univ _ (fun i _ => rmul (rtruncated n i.val) (rterm n i.val (k-i.val)))) (rtarget n k)


private theorem spin_at_zero (n : ℕ) (η : ℂ) : spinA n η 0 = 1 := by
  rw [spin_eq,ite_eq_left (Nat.zero_le _),Nat.zero_min,physical]

theorem real_rows (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ∃ P : ℕ → Sq n ℂ, P 0 = 0 ∧ (∀ k, 2*n < k → P k = 0) ∧
      ∀ k, Row (2*n) (exp (-(a:ℂ))) (spinA n a) P k := by
  obtain ⟨p,rfl⟩ := frame_exists n ha
  let A i := FcWronskian.A n (p.line i).w
  let P i := Fused.companion (p.line i)
  have ev (i) (x : ℂ) : value n p.η x *ᵥ p.basis i = (A i).eval x • p.basis i := by
    rw [value_real n ha]
    have h := (p.line i).eigen_A x
    rw [p.q_eq,p.v_eq] at h
    exact h
  refine basis_companions _ _ _ p.basis A P
    (fun i => coefficients_on_line (baxter n p.η) _ _ (ev i)) ?_ ?_ ?_ ?_
  · intro i
    rw [← coeff_zero_eq_eval_zero]
    exact (FcWronskian.A_leading n _).2.2
  · exact fun i => (FcWronskian.A_leading n _).2.1.le
  · intro i
    unfold P Fused.companion
    exact natDegree_mul_le.trans (by
      apply le_trans (b := 0 + 2*n)
      · exact Nat.add_le_add (by rw [←map_mul,natDegree_C]) (centered_degree _ _)
      · simp)
  · intro i
    have he := Fused.physical_wronskian (p.line i)
    rw [p.q_eq] at he
    exact he

private theorem real_zero (n k : ℕ) (a : ℝ) (ha : 0 < a) : defect n k a = 0 := by
  obtain ⟨P,z,bd,rows⟩ := real_rows n ha
  have rep (j : ℕ) : truncate (2*n) (exp (-(a:ℂ))) (spinA n a) j = P j := by
    unfold truncate
    split
    · exact recovered (exp_ne_zero _) (norm_exp_small ha) (spin_at_zero ..) z rows j
    · exact (bd _ (by omega)).symm
  unfold defect
  dsimp only
  simp_rw [rep]
  exact sub_eq_zero.mpr (rows k)

theorem full {n : ℕ} {η : ℂ} (sm : ‖exp (-η)‖ < 1) : Full n η := by
  intro k
  apply sub_eq_zero.mp
  ext i j
  obtain ⟨P,T,reg⟩ := rdefect n k i j
  have zero : P = 0 := P.eq_zero_of_infinite_isRoot (physical_infinite.mono (by
    rintro _ ⟨x,hx,rfl⟩
    let a : Parameter := ⟨x,norm_exp_small hx⟩
    obtain ⟨nd,re⟩ := reg a
    have e := (eq_div_iff nd).mp re
    change defect n k x i j*T.eval (q a)=P.eval (q a) at e
    rw [real_zero n k x hx,Matrix.zero_apply,zero_mul] at e
    exact e.symm))
  change defect n k η i j=0
  simpa only [zero,eval_zero,zero_div] using (reg ⟨η,sm⟩).2

end XXZ.Arithmetic.Exterior.Wronskian
