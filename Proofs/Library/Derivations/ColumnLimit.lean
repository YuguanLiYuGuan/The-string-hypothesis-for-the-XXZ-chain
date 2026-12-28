import AFOColumn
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


def costCut (M : ℝ) (k : ℕ) :=
  (k.factorial:ℝ) * 4 * (2*M/Real.log (5/4))^k

theorem cut_coeff (hL : 2 ≤ L) (X Y : Product.Physical L) {ε : ℝ}
    (he : freeNorm (rootAt 0 z Δ) (X-Y) ≤ ε) (k : ℕ) :
    ‖iteratedDeriv k (fun t => observable z Δ X t - observable z Δ Y t) 0‖ ≤
      costCut (Cumulant.scale Δ) k * (L:ℝ)^k * ε := by
  have hM := Cumulant.scale_pos Δ
  have hl : 0 < L := by omega
  have hlog : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
  have hr : 0 < Real.log (5/4)/(Cumulant.scale Δ*L) := by positivity
  refine ((cut_hol hL X Y he).cauchy (by positivity) (half_lt_self hr) k).trans_eq ?_
  unfold costCut
  rw [div_eq_mul_inv, ← inv_pow, inv_div, div_div_eq_mul_div]
  simp only [div_eq_mul_inv, mul_pow]
  ring

/-- Work with L = 1 + l + n so both matrices have literally the same index set. -/
def loss (H : Letter → ℂ → Matrix ι ι ℂ) (e f : ι → ℂ)
    (z Δ : ℝ) (k l n : ℕ) :=
  ‖iteratedDeriv k (fun t => observable z Δ (term H l n) t -
    observable z Δ (retained H e f l n) t) 0‖

theorem log_truncation (hp : AxPass.Periodic.Estimate H e f z Δ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ,
      (∀ᶠ L : ℕ in atTop, width γ k L + 2*k + 2 < L) ∧
      Tendsto (fun L : ℕ => loss H e f z Δ k (width γ k L) (L - width γ k L - 1))
        atTop (𝓝 0) := by
  obtain ⟨C,γ,hC,hg,he⟩ := hp
  refine ⟨γ,hg,fun k => ⟨(cutoff hg k).mono (fun L h => h.1),?_⟩⟩
  let A := costCut (Cumulant.scale Δ) k
  have hA : 0 ≤ A := by
    have hM := Cumulant.scale_pos Δ
    have hv : 0 < Real.log (5/4) := Real.log_pos (by norm_num)
    unfold A costCut
    positivity
  refine squeeze_zero' (Eventually.of_forall fun L => norm_nonneg _) ?_
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun L : ℕ => A*C*2/(L:ℝ)) atTop (𝓝 0))
  filter_upwards [cutoff hg k] with L hlo
  dsimp only at hlo
  let l := width γ k L
  let n := L - l - 1
  have hlen : 1+l+n = L := by unfold n l; omega
  have hL : 2 ≤ 1+l+n := by omega
  refine (cut_coeff hL _ _ (he l n).fwd k).trans ?_
  rw [hlen]
  exact (show _ ≤ _ from by
    have ht := mul_le_mul_of_nonneg_left hlo.2 (mul_nonneg hA hC.le)
    unfold A at ht
    unfold n l
    convert ht using 1 <;> ring)

#print axioms log_truncation
end XXZ.AnnalsGibbs.TBA.Bridge.Division
