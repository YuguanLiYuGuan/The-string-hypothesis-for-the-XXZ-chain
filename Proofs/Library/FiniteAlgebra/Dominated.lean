import XXZ.PhaseThreeGolden

/-! Entrywise majorization before taking the trace. This permits working
directly on the retained words of step 61, §3, without a separate spectral
perturbation estimate for the two cuts. -/
noncomputable section
open Matrix NormedSpace Finset
open scoped Matrix.Norms.Operator
namespace XXZ.Step61

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq ι] [DecidableEq κ] in
theorem dominated_mul (e : ι ↪ κ)
    {A B : Matrix ι ι ℝ} {P Q : Matrix κ κ ℝ}
    (ha : ∀ i j, |A i j| ≤ P (e i) (e j)) (hb : ∀ i j, |B i j| ≤ Q (e i) (e j))
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j) (i j : ι) :
    |(A*B) i j| ≤ (P*Q) (e i) (e j) := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply (abs_sum_le_sum_abs ..).trans
  let f (x : κ) := P (e i) x * Q x (e j)
  have h : ∑ x ∈ univ.map e, f x ≤ ∑ x, f x :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => mul_nonneg (hp _ _) (hq _ _))
  rw [sum_map] at h
  apply le_trans _ h
  apply sum_le_sum
  intro x _
  rw [abs_mul]
  exact mul_le_mul (ha i x) (hb x j) (abs_nonneg _) (hp _ _)

theorem exp_entry (A : Matrix ι ι ℝ) (i j : ι) :
    HasSum (fun k : ℕ => ((k.factorial : ℝ)⁻¹) * (A^k) i j) (exp A i j) := by
  let p : Matrix ι ι ℝ →+ ℝ := ⟨⟨fun M => M i j,rfl⟩,fun _ _ => rfl⟩
  have hp : Continuous p := continuous_apply_apply i j
  exact (exp_series_hasSum_exp' (𝕂 := ℝ) A).map p hp

theorem dominated_exp (e : ι ↪ κ) {A : Matrix ι ι ℝ} {P : Matrix κ κ ℝ}
    (ha : ∀ i j, |A i j| ≤ P (e i) (e j)) (hp : ∀ i j, 0 ≤ P i j) (i j : ι) :
    |exp A i j| ≤ exp P (e i) (e j) := by
  have pos (k : ℕ) (i j : κ) : 0 ≤ (P^k) i j := by
    induction k generalizing i j with
    | zero => simp [Matrix.one_apply]; split <;> simp
    | succ k ih =>
      rw [pow_succ,Matrix.mul_apply]
      exact sum_nonneg fun _ _ => mul_nonneg (ih _ _) (hp _ _)
  have h (k : ℕ) (i j : ι) : |(A^k) i j| ≤ (P^k) (e i) (e j) := by
    induction k generalizing i j with
    | zero => by_cases hij : i = j <;> simp [hij]
    | succ k ih =>
      rw [pow_succ,pow_succ]
      exact dominated_mul e ih ha (pos k) hp i j
  have h' (k : ℕ) : |(k.factorial : ℝ)⁻¹ * (A^k) i j| ≤
      (k.factorial : ℝ)⁻¹ * (P^k) (e i) (e j) := by
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (k.factorial:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (h k i j) (by positivity)
  apply abs_le'.mpr
  exact ⟨hasSum_le (fun k => (le_abs_self _).trans (h' k)) (exp_entry A i j) (exp_entry P _ _),
    hasSum_le (fun k => (neg_le_abs _).trans (h' k)) (exp_entry A i j).neg (exp_entry P _ _)⟩

theorem exp_trace_majorant (e : ι ↪ κ)
    {A B : Matrix ι ι ℝ} {P Q : Matrix κ κ ℝ}
    (sa : A.IsSymm) (sb : B.IsSymm)
    (ha : ∀ i j, |A i j| ≤ P (e i) (e j)) (hb : ∀ i j, |B i j| ≤ Q (e i) (e j))
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j) :
    (exp (A+B)).trace ≤ ∑ i, (exp P * exp Q) (e i) (e i) := by
  have pos {U : Matrix κ κ ℝ} (hu : ∀ i j, 0 ≤ U i j) (i j : κ) : 0 ≤ exp U i j :=
    (abs_nonneg _).trans (dominated_exp (Function.Embedding.refl κ) (A:=U)
      (fun _ _ => (abs_of_nonneg (hu _ _)).le) hu i j)
  apply (golden_thompson_real A B sa sb).trans
  exact sum_le_sum fun i _ => (le_abs_self _).trans (dominated_mul e
    (dominated_exp e ha hp) (dominated_exp e hb hq) (pos hp) (pos hq) i i)

end XXZ.Step61
