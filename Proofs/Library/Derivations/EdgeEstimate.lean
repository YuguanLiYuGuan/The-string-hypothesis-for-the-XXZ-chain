import AFOEdgeMoment

/-! Extract the pointwise majorant in the proof of Smooth.XD_decay
(ClaudeTBACauchyPl.lean, 404–523), keeping the weight |κ|^n outside
the estimate. The majorant and the inequalities below are adapted
from that project proof. -/
set_option linter.unusedSectionVars false
noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real ContDiff
namespace XXZ.AnnalsGibbs.TBA.Smooth.Edge
open Plane


open InnerProductSpace
open scoped Classical
variable {α : ℝ} {N : ℕ∞}

def upper (α : ℝ) (H : ℕ → ℝ → ℝ) (k : ℕ) (κ : ℝ) : ℝ :=
  2 * sech (π * (1 - (row α k).A)) κ + ‖ft (H k) κ‖ +
    ∑ i ∈ Finset.range k, if 1 ≤ i ∧ (row α i).sw then
      2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0

set_option maxHeartbeats 900000 in
theorem pointwise (hL : IsLen α N) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ N) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j, 1 ≤ j → j ≤ k → CI (H j)) (κ : ℝ) :
    Real.cosh (π * (row α k).c * κ) * ‖XD α κ (fun i => ft (H i) κ) k‖ ≤ upper α H k κ := by
  have hA : Adm α k := hL.adm h1 h2
  have hI := hA.inv k le_rfl
  have hc := hI.c_pos
  have hd := hI.d_nonneg
  have hAk : (row α k).c + (row α k).d = (row α k).A := by unfold Step.d; ring
  have hA1 : (row α k).A < 1 := by
    have h4 := A_anti hA h1 le_rfl
    have h5 : (row α 1).A = 1 - α := rfl
    linarith [hA.pos]
  have hα := hA.pos
  have hα2 := hA.le_half
  have pC := Ch_pos (row α k).c κ
  have pD := Ch_pos (row α k).d κ
  have hcd : Ch (row α k).c κ * Ch (row α k).d κ ≤ Ch (row α k).A κ := by
    have := Ch_prod_le hc.le hd κ; rwa [hAk] at this
  have hedge : Ch (row α k).A κ / Ch 1 κ ≤ sech (π * (1 - (row α k).A)) κ :=
    Ch_ratio (by linarith) hA1.le κ
  have p1 := Ch_pos 1 κ
  -- the three kinds of terms
  have t1 : Ch (row α k).c κ * Ch (row α k).d κ * |Sh α κ / Ch α κ| ≤ sech (π * (1 - (row α k).A)) κ := by
    refine le_trans ?_ hedge
    have h3 := Sh_ratio (x := α) (by rw [abs_of_pos hα]; linarith) κ
    have h4 := Ch_pos α κ
    have h5 : |Sh α κ / Ch α κ| ≤ 1 / Ch 1 κ := by
      rw [abs_div, abs_of_pos h4, div_le_div_iff₀ h4 p1]
      rw [le_div_iff₀ p1] at h3
      linarith
    calc _ ≤ Ch (row α k).A κ * (1 / Ch 1 κ) := mul_le_mul hcd h5 (abs_nonneg _) (Ch_pos _ _).le
      _ = _ := by ring
  have t2 : Ch (row α k).c κ * |Sh (row α k).d κ| ≤ sech (π * (1 - (row α k).A)) κ := by
    refine le_trans ?_ hedge
    have h3 := Sh_ratio (x := (row α k).d) (by rw [abs_of_nonneg hd]; linarith) κ
    calc _ ≤ Ch (row α k).c κ * (Ch (row α k).d κ / Ch 1 κ) := mul_le_mul_of_nonneg_left h3 pC.le
      _ = Ch (row α k).c κ * Ch (row α k).d κ / Ch 1 κ := by ring
      _ ≤ _ := by gcongr
  have t3 : ∀ i ∈ Finset.range k, 1 ≤ i ∧ (row α i).sw →
      Ch (row α k).c κ * Ch (row α k).d κ * (‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ)) ≤
        2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ := by
    intro i hi hs
    have h3 := A_lt_of_sw hA (Finset.mem_range.1 hi) le_rfl hs.2
    have h4 := ft_norm (hH i hs.1 (Finset.mem_range.1 hi).le).int κ
    have h5 : Ch (row α i).A κ ≤ 2 * (Ch (row α i).c κ * Ch (row α i).d κ) := by
      have := Ch_prod_ge (row α i).c (row α i).d κ
      rwa [show (row α i).c + (row α i).d = (row α i).A by unfold Step.d; ring] at this
    have h6 := Ch_ratio (x := (row α k).A) (by linarith) h3.le κ
    have p2 := Ch_pos (row α i).A κ
    have p3 := mul_pos (Ch_pos (row α i).c κ) (Ch_pos (row α i).d κ)
    have h7 : 0 ≤ ∫ x, |H i x| := integral_nonneg fun x => abs_nonneg _
    have h8 : ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) ≤ 2 * (∫ x, |H i x|) / Ch (row α i).A κ := by
      rw [div_le_div_iff₀ p3 p2]
      calc ‖ft (H i) κ‖ * Ch (row α i).A κ ≤ (∫ x, |H i x|) * (2 * (Ch (row α i).c κ * Ch (row α i).d κ)) :=
            mul_le_mul h4 h5 p2.le h7
        _ = _ := by ring
    calc _ ≤ Ch (row α k).A κ * (2 * (∫ x, |H i x|) / Ch (row α i).A κ) :=
          mul_le_mul hcd h8 (by positivity) (Ch_pos _ _).le
      _ = 2 * (∫ x, |H i x|) * (Ch (row α k).A κ / Ch (row α i).A κ) := by ring
      _ ≤ _ := by gcongr
  -- the sum
  have hσ : ∀ i, ‖((row α i).σ : ℂ)‖ = 1 := fun i => by
    rcases sg_cases α i with h | h <;> rw [h] <;> simp
  have nC : ∀ x : ℝ, ‖((Ch x κ : ℝ) : ℂ)‖ = Ch x κ := fun x => by
    rw [norm_real, Real.norm_of_nonneg (Ch_pos x κ).le]
  have r1 : ‖Rb α κ (fun j => ft (H j) κ) k‖ ≤ |Sh α κ / Ch α κ| + ∑ i ∈ Finset.range k,
      if 1 ≤ i ∧ (row α i).sw then ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0 := by
    unfold Rb
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    · rw [← ofReal_div, norm_real, Real.norm_eq_abs]
    · split_ifs with hs
      · rw [norm_div, norm_mul, norm_mul, hσ, one_mul, nC, nC]
      · rw [norm_zero]
  have r2 : ‖XD α κ (fun j => ft (H j) κ) k‖ ≤ Ch (row α k).d κ * ‖Rb α κ (fun j => ft (H j) κ) k‖ +
      ‖ft (H k) κ‖ / Ch (row α k).c κ + |Sh (row α k).d κ| := by
    unfold XD fD
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, nC]
    · rw [norm_div, norm_mul, hσ, one_mul, nC]
    · rw [norm_mul, hσ, one_mul, norm_real, Real.norm_eq_abs]
  have e0 : Real.cosh (π * (row α k).c * κ) = Ch (row α k).c κ := rfl
  rw [e0]
  have r3 := mul_le_mul_of_nonneg_left r2 pC.le
  refine r3.trans ?_
  have r4 := mul_le_mul_of_nonneg_left r1 (mul_pos pC pD).le
  have r5 : ∑ i ∈ Finset.range k, (Ch (row α k).c κ * Ch (row α k).d κ * if 1 ≤ i ∧ (row α i).sw then
      ‖ft (H i) κ‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0) ≤
      ∑ i ∈ Finset.range k, if 1 ≤ i ∧ (row α i).sw then
        2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0 := by
    refine Finset.sum_le_sum fun i hi => ?_
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hs, ite_eq_left hs]; exact t3 i hi hs
    · rw [ite_eq_right hs, ite_eq_right hs, mul_zero]
  rw [mul_add, Finset.mul_sum] at r4
  have r6 : Ch (row α k).c κ * (‖ft (H k) κ‖ / Ch (row α k).c κ) = ‖ft (H k) κ‖ := by field_simp
  rw [mul_add, mul_add, r6, ← mul_assoc]
  unfold upper
  linarith

set_option maxHeartbeats 460000 in
theorem upper_int (hL : IsLen α N) {k : ℕ} (h1 : 1 ≤ k) (h2 : (k:ℕ∞) ≤ N) {H : ℕ → ℝ → ℝ}
    (hk : SI (H k)) (n : ℕ) : Integrable fun κ : ℝ => |κ| ^ n * upper α H k κ := by
  have ht := hL.adm h1 h2
  have hA := hL.A_lt h1 h2
  have i₀ := (moment_sech (mul_pos Real.pi_pos (sub_pos.mpr hA)) n).const_mul 2
  have i₁ := moment_ft hk n
  have i₂ : Integrable fun κ => ∑ i ∈ Finset.range k, |κ| ^ n *
      (if 1 ≤ i ∧ (row α i).sw then
        2 * (∫ x, |H i x|) * sech (π * ((row α i).A - (row α k).A)) κ else 0) := by
    refine integrable_finsetSum _ fun i hi => ?_
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · simp only [ite_eq_left hs]
      have he := A_lt_of_sw ht (Finset.mem_range.1 hi) le_rfl hs.2
      refine ((moment_sech (mul_pos Real.pi_pos (sub_pos.mpr he)) n).const_mul
        (2 * (∫ x, |H i x|))).congr (Eventually.of_forall fun κ => ?_)
      exact mul_left_comm _ _ _
    · simp [hs]
  refine ((i₀.add i₁).add i₂).congr (Eventually.of_forall fun κ => ?_)
  simp only [upper, Pi.add_apply, mul_add, Finset.mul_sum]
  rw [mul_left_comm (2 : ℝ) (|κ| ^ n)]

#print axioms pointwise
#print axioms upper_int
end XXZ.AnnalsGibbs.TBA.Smooth.Edge
end
