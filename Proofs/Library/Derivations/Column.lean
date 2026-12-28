import ProofDivisionXXZ
import ProofTraceXXZ
import ProofCutoff

/-! 05_column.tex, Step 4(II). Two cuts under the normalized trace,
with the Cauchy loss paid on the logarithmic window. -/
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Matrix Finset Product Gibbs Gibbs.Bond Gibbs.Centered Metric Filter
open Distinct.ColumnTrace.Charge.Grid
open StringsIX.Resonance StringsIX.Resonance.Model
open AxPass.Periodic Annals55.Truncation
open scoped Matrix.Norms.L2Operator Topology Real
variable {L : ℕ} {z Δ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {H : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ}

def observable (z Δ : ℝ) (X : Product.Physical L) (t : ℂ) :=
  amp (freeExponent 0 z Δ L) (gen Δ L) X t /
    amp (freeExponent 0 z Δ L) (gen Δ L) 1 t

set_option maxHeartbeats 950000 in
theorem cut_hol (hL : 2 ≤ L) (X Y : Product.Physical L) {ε : ℝ}
    (he : freeNorm (rootAt 0 z Δ) (X-Y) ≤ ε) :
    ImpZ.Hol (fun t => observable z Δ X t - observable z Δ Y t)
      0 (Real.log (5/4)/(Cumulant.scale Δ*L)) (4*ε) := by
  let A := amp (freeExponent 0 z Δ L) (gen Δ L)
  let U : Product.Physical L := 1
  have hk := free_self 0 z Δ L
  have h (t : ℂ) (ht : t ∈ ball (0:ℂ) (Real.log (5/4)/(Cumulant.scale Δ*L))) :
      1/2 ≤ ‖A U t‖ ∧ ‖A X t - A Y t‖ ≤ 2*ε := by
    obtain ⟨hx,hy⟩ := exp_small (Cumulant.scale_pos Δ) (by omega) (gen_bound Δ hL) ht
    have hu : ‖A U t - 1‖ ≤ 1/4 := by
      have hu' : mean (freeExponent 0 z Δ L) 1 = 1 := by rw [mean, mul_one, mean_one hk]
      unfold A U amp
      rw [mul_one, ← hu', ← Clu.mean_sub]
      exact (Clu.mean_norm hk _).trans hy
    refine ⟨(small (ε := 0) (v := A U t) (by norm_num) hu (by simp)).1,?_⟩
    unfold A
    rw [amp_sub]
    exact (mean_le_freeNorm hk _).trans ((StringsIX.TraceLimit.left_norm
      (freeExponent 0 z Δ) L _ _).trans (mul_le_mul hx he (Real.sqrt_nonneg _) (by norm_num)))
  constructor
  · intro t ht
    have hn : A U t ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (h t ht).1)
    have hd (Z : Product.Physical L) : DifferentiableAt ℂ (A Z) t := amp_diff _ _ _ t
    exact (((hd X).div (hd U) hn).sub ((hd Y).div (hd U) hn)).differentiableWithinAt
  · intro t ht
    obtain ⟨h1,h2⟩ := h t ht
    change ‖A X t / A U t - A Y t / A U t‖ ≤ _
    rw [← sub_div, norm_div, div_le_iff₀ (by linarith : 0 < ‖A U t‖)]
    have hε : 0 ≤ ε := (Real.sqrt_nonneg _).trans he
    nlinarith

#print axioms cut_hol
end XXZ.AnnalsGibbs.TBA.Bridge.Division
