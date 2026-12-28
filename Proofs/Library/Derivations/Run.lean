import AnnalsGibbs.ClaudeTBAGapB14

/-! Finite positive iteration in an entire run, §4.7 Step 2. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α b z : ℝ} {r ℓ i j : ℕ}


def excess (x y : BInt) : ℝ := ‖(x - y) ⊔ 0‖

theorem excess_zero {x y : BInt} : excess x y = 0 ↔ x ≤ y := by
  unfold excess
  rw [norm_eq_zero]
  exact ⟨fun h => sub_nonpos.mp (le_sup_left.trans h.le),
    fun h => sup_eq_right.mpr (sub_nonpos.mpr h)⟩

theorem excess_le {x y z : BInt} (h : x - y ≤ z) (hz : 0 ≤ z) :
    excess x y ≤ ‖z‖ := by
  apply norm_le_norm_of_abs_le_abs
  rw [abs_of_nonneg le_sup_right, abs_of_nonneg hz]
  exact sup_le h hz

theorem excess_mono {x y z : BInt} (h : x ≤ y) : excess x z ≤ excess y z :=
  excess_le ((sub_le_sub h (le_refl z)).trans le_sup_left) le_sup_right

theorem excess_add (a b c d : BInt) :
    excess (a + b) (c + d) ≤ excess a c + excess b d := by
  refine (excess_le (z := ((a-c) ⊔ 0) + ((b-d) ⊔ 0)) ?_
    (add_nonneg le_sup_right le_sup_right)).trans (norm_add_le _ _)
  rw [add_sub_add_comm]
  exact add_le_add le_sup_left le_sup_left

theorem excess_mul {m : ℝ} (hm : 0 ≤ m) (x y : BInt) :
    excess (m • x) (m • y) ≤ m * excess x y := by
  have h := excess_le (x := m • x) (y := m • y) (z := m • ((x-y) ⊔ 0))
    (by
      rw [← smul_sub]
      exact BInt.le_iff.2 fun t =>
        mul_le_mul_of_nonneg_left (BInt.le_iff.1 (show x-y ≤ (x-y) ⊔ 0 from le_sup_left) t) hm)
    (BInt.nonneg_iff.2 fun t => mul_nonneg hm (BInt.nonneg_iff.1 (show 0 ≤ (x-y) ⊔ 0 from le_sup_right) t))
  rwa [norm_smul, Real.norm_of_nonneg hm] at h

theorem excess_cv {ν : Measure ℝ} [IsFiniteMeasure ν] (h : ν.real univ ≤ 1/2)
    (x y : BInt) : excess (cvE ν x) (cvE ν y) ≤ 1/2 * excess x y := by
  refine (excess_le (z := cvE ν ((x-y) ⊔ 0))
    (by rw [← map_sub]; exact (cvE_pos ν).mono le_sup_left)
    (cvE_pos ν _ le_sup_right)).trans ?_
  exact ((cvE ν).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((cvE_norm ν).trans h) (norm_nonneg _))

/-- A subsolution is dominated by the exact solution. We use each row
of the Neumann series, without successively eliminating individual rows. -/
theorem vanish_run (hp : 0 < α) (ha : α ≤ 1/2) (hr1 : 1 ≤ r)
    (h2 : ((r + ℓ - 1 : ℕ):ℕ∞) ≤ len α)
    (hr : ∀ j, r ≤ j → j + 1 < r + ℓ → ¬ (row α j).sw)
    (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (h : ∀ i : Fin ℓ, w i ≤ mr α (r+i) * ((if 1 ≤ (i:ℕ) then 1/2 * w (i-1) else 0) +
      (if (i:ℕ) + 1 < ℓ then 1/2 * w (i+1) else 0) +
      if (row α (r+i)).sw then 1/2 * w i else 0)) (i : Fin ℓ) : w i = 0 := by
  have hL := isLen_len hp ha
  let A := runR α r ℓ
  let M := ∑ k : Fin ℓ, w k
  have major : ∀ n : ℕ, ∀ j : Fin ℓ, w j ≤ (∑ k, (A^n) j k) * M := by
    intro n
    induction n with
    | zero =>
      intro j
      rw [row_pow_zero,one_mul]
      exact Finset.single_le_sum (f := fun k : Fin ℓ => w k)
        (fun k _ => hw _) (Finset.mem_univ j)
    | succ n ih =>
      intro j
      rw [row_pow_succ, Finset.sum_mul]
      have hh := h j
      rw [← runR_apply hL hr1 h2 hr w j] at hh
      refine hh.trans (Finset.sum_le_sum fun k _ => ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih k) (runR_nonneg hL hr1 h2 hr j k)
  have tend := (run_neumann hL hr1 h2 hr i).1.tendsto_atTop_zero.mul_const M
  rw [zero_mul] at tend
  exact le_antisymm (ge_of_tendsto tend (Eventually.of_forall fun n => major n i)) (hw _)
end XXZ.AnnalsGibbs.TBA.Plane.Direct
