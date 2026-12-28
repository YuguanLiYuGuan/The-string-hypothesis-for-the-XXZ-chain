import XXZ.PhaseThreePrimitiveLines

/-! Step 28 real §6. Recreate the definitions from the 4.19 files
PhysicalTransferCoefficientOperators, PhysicalBaxterOperatorRecursion,
PhysicalBaxterResidual, PhysicalJordanBaxterMultiplicity and PhysicalBaxterDiskTest.
The homogeneous matrix in those files is the zero-shift matrix by the old
Bethe.inhomogeneousSectorTransfer_zero. Compare the coefficient matrices on
the whole punctured disk. Reciprocity of the full sequence is used only at
a real anchor. -/
noncomputable section
open Polynomial Matrix Complex Finset Filter
namespace XXZ.Arithmetic.Exterior
open Step33 Step37 Step61.Fixed.Comparison
variable {n : ℕ} {η : ℂ}

def raw (n : ℕ) (η : ℂ) (i j : Word n) : ℂ[X] :=
  Classical.choose (Bethe.TransferPolynomial.sectorTransfer_laurent (2*n) n η 0 i j)

def normalizedMatrix (n : ℕ) (η : ℂ) : Sq n ℂ[X] :=
  fun i j =>
    let q := exp (-η)
    C ((1-q^2)^(2*(2*n))/(q^3)^(2*n)) * (1-C (q^4)*X^2) *
      (raw n η i j).comp (C (q^3)*X)

def charge (n : ℕ) (η : ℂ) (k : ℕ) : Sq n ℂ :=
  (normalizedMatrix n η).map (fun P => P.coeff k)

def physical (n : ℕ) (η : ℂ) (k : ℕ) : Sq n ℂ :=
  match k with
  | 0 => 1
  | j+1 =>
    let q := exp (-η)
    (pivot q (j+1))⁻¹ • ∑ i : Fin (j+1),
      (((q^2)^i.val) • charge n η (j+1-i.val) -
        scalar (2*n) q (j+1) i.val • 1) * physical n η i.val
termination_by k
decreasing_by exact i.isLt

def baxter (n : ℕ) (η : ℂ) : Sq n ℂ[X] :=
  fun s t => ∑ j : Fin (2*n+1),
    monomial j.val (physical n η (min j.val (2*n-j.val)) s t)

def value (n : ℕ) (η y : ℂ) : Sq n ℂ :=
  (baxter n η).map (Polynomial.eval y)

def PhysicalLine (n : ℕ) (η : ℂ) (P : ℂ[X]) : Prop :=
  ∃ (v : Word n → ℂ) (τ : ℂ → ℂ), v ≠ 0 ∧
    (∀ u, Step60.Fusion.T n η u *ᵥ v = τ u • v) ∧
    P.Monic ∧ P.natDegree = 2*n ∧ P.eval 0 = 1 ∧
    ∀ y, value n η y *ᵥ v = P.eval y • v

theorem sinh_ne (sm : ‖exp (-η)‖ < 1) : sinh η ≠ 0 := by
  intro he
  have h := (vacuum_cleared η 0).1
  rw [he,mul_zero] at h
  have hl := pow_lt_one₀ (norm_nonneg _) sm (by decide : 2 ≠ 0)
  rw [← norm_pow,← sub_eq_zero.mp h.symm,norm_one] at hl
  exact lt_irrefl _ hl

theorem normalized_eval (n : ℕ) (η u y : ℂ) (h : (exp u)^2 = (exp (-η))^3*y)
    (s t : Word n) :
    (normalizedMatrix n η s t).eval y =
      transferScalar (2*n) (exp (-η)) y * Step60.Fusion.T n η u s t := by
  have ha : exp (2*u) = (exp (-η))^3*y := by rwa [two_mul,exp_add,←sq]
  have hr : (raw n η s t).eval (exp (2*u)) =
      exp (2*u)^(2*n) * Step60.Fusion.T n η u s t :=
    (Classical.choose_spec (Bethe.TransferPolynomial.sectorTransfer_laurent
      (2*n) n η 0 s t)).2 u
  simp only [normalizedMatrix,eval_mul,eval_C,eval_sub,eval_one,eval_pow,eval_X,eval_comp]
  rw [← ha,hr,ha,transferScalar,mul_pow]
  field_simp [exp_ne_zero]

theorem normalized_eq (n : ℕ) (sm : ‖exp (-η)‖ < 1) (s t : Word n) :
    normalizedMatrix n η s t =
      ∑ j ∈ range (2*(2*n)+2+1), monomial j (normalizedCharge n (exp (-η)) j s t) := by
  let q := exp (-η)
  have hq : q ≠ 0 := exp_ne_zero _
  apply eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_cofinite_ne (0:ℂ),eventually_cofinite_ne q⁻¹] with y hy he
  let u := log (q^3*y) / 2
  have h : (exp u)^2 = q^3*y := by
    rw [sq,← exp_add,show u+u=log (q^3*y) by unfold u; ring,
      exp_log (mul_ne_zero (pow_ne_zero _ hq) hy)]
  have hx : (exp u)^2 - q^2 ≠ 0 := by
    rw [h]
    intro e
    apply he
    apply mul_left_cancel₀ (pow_ne_zero 3 hq)
    rw [sub_eq_zero.mp e]
    field_simp
  have hs := congrArg (fun M : Sq n ℂ => M s t)
    (S_physical n η u y h hx (sinh_ne sm))
  rw [normalized_eval n η u y h]
  simp only [S,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul] at hs
  simp only [eval_finsetSum,eval_monomial]
  exact hs.symm.trans (sum_congr rfl fun _ _ => mul_comm _ _)

theorem charge_eq (n : ℕ) (sm : ‖exp (-η)‖ < 1) {k : ℕ} (hk : k ≤ 2*n) :
    charge n η k = normalizedCharge n (exp (-η)) k := by
  apply Matrix.ext
  intro s t
  rw [charge,Matrix.map_apply,normalized_eq n sm,finsetSum_coeff,sum_eq_single k]
  · simp
  · intro j _ hj
    simp [coeff_monomial,hj]
  · intro hk'
    exact False.elim (hk' (mem_range.mpr (by omega)))

theorem physical_eq (n : ℕ) (sm : ‖exp (-η)‖ < 1) {k : ℕ} (hk : k ≤ 2*n) :
    physical n η k = normalizedBaxter n (exp (-η)) k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero => rw [physical,normalizedBaxter_zero]
    | succ j =>
      rw [physical]
      apply smul_right_injective _ (pivot_ne_complex sm (Nat.succ_pos j))
      dsimp only
      rw [smul_inv_smul₀ (pivot_ne_complex sm (Nat.succ_pos j)),
        normalizedBaxter_rec n j (exp_ne_zero _) sm]
      apply sum_congr rfl
      intro i _
      rw [charge_eq n sm (by omega),ih i i.isLt (by omega)]
      rfl

theorem value_sum (n : ℕ) (sm : ‖exp (-η)‖ < 1) (y : ℂ) :
    value n η y = ∑ j : Fin (2*n+1), y^j.val •
      normalizedBaxter n (exp (-η)) (min j.val (2*n-j.val)) := by
  apply Matrix.ext
  intro s t
  simp only [value,baxter,Matrix.map_apply,eval_finsetSum,eval_monomial,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  rw [physical_eq n sm (by omega),mul_comm]

theorem value_real (n : ℕ) {a : ℝ} (ha : 0 < a) (y : ℂ) :
    value n a y = A n (exp (-(a:ℂ))) y := by
  rw [value_sum n (norm_exp_small ha),A,← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro j _
  rcases min_choice j.val (2*n-j.val) with e|e
  · rw [e]
  · rw [e,(normalized_full n ha).2.1 j.val (by omega)]

theorem value_mem (n : ℕ) (sm : ‖exp (-η)‖ < 1) (y : ℂ) :
    value n η y ∈ fcAlgebra n (2*cosh η) := by
  let q := exp (-η)
  have hx : 2*cosh η = q + q⁻¹ := by
    rw [two_cosh,add_comm]
    simp [q,exp_neg]
  have hm (k : ℕ) : normalizedCharge n q k ∈ fcAlgebra n (2*cosh η) := by
    rw [normalizedCharge_eq n k (exp_ne_zero _),hx]
    apply Subalgebra.smul_mem
    apply Subalgebra.sum_mem
    intro i _
    apply Subalgebra.smul_mem
    exact Algebra.subset_adjoin ⟨i,rfl⟩
  have hb (k : ℕ) : normalizedBaxter n q k ∈ fcAlgebra n (2*cosh η) := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero => rw [normalizedBaxter_zero]; exact Subalgebra.one_mem _
      | succ j =>
        rw [← inv_smul_smul₀ (pivot_ne_complex sm (Nat.succ_pos j))
          (normalizedBaxter n q (j+1)),normalizedBaxter_rec n j (exp_ne_zero _) sm]
        apply Subalgebra.smul_mem
        apply Subalgebra.sum_mem
        intro i _
        apply Subalgebra.mul_mem _ _ (ih i i.isLt)
        exact Subalgebra.sub_mem _ (Subalgebra.smul_mem _ (hm _) _)
          (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)
  rw [value_sum n sm]
  exact Subalgebra.sum_mem _ fun j _ => Subalgebra.smul_mem _ (hb _) _

end XXZ.Arithmetic.Exterior
