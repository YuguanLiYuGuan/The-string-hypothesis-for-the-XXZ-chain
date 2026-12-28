import StringsIX.CompactIXCited
import StringsIX.TrIXTrace

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}

structure Interval (b z Δ ε d C : ℝ) : Prop where
  pos : 0 < d
  coeff : 2 ≤ C
  small : 0 < ε
  unit : ε ≤ 1
  scale : |ε| * pairBound 1 Δ ≤ d
  bulk : ∀ u ∈ Set.Icc (b-ε) (b+ε), Deletion (freeExponent u z Δ) C (128*d)

theorem links (hc : BergamaschiChen (linkTemperature b z Δ)) :
    ∃ ε d C, Interval b z Δ ε d C := by
  obtain ⟨C,γ,κ,μ,τ,hC,hg,hk,hu,ht,_,hloc⟩ := hc
  let δ := min (μ * Real.log 2) (γ * τ)
  let D := max 2 (κ * (1+C))
  have hd : 0 < δ := lt_min (mul_pos hu (Real.log_pos (by norm_num))) (mul_pos hg ht)
  have hD : 2 ≤ D := le_max_left ..
  have h1 : ∀ᶠ v in 𝓝 (0:ℝ), |v| * pairBound 1 Δ < δ / 128 := by
    have h : Continuous (fun v : ℝ => |v| * pairBound 1 Δ) := by fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds (by simpa using (show 0 < δ/128 by positivity)))
  have h2 : ∀ᶠ v in 𝓝 (0:ℝ), pairBound (b+v) Δ + 2*|z| < linkTemperature b z Δ := by
    have h : Continuous (fun v : ℝ => pairBound (b+v) Δ + 2*|z|) := by
      unfold pairBound
      fun_prop
    exact h.continuousAt.eventually (gt_mem_nhds
      (show pairBound (b+0) Δ + 2*|z| < linkTemperature b z Δ by
        unfold linkTemperature
        rw [add_zero]
        linarith))
  obtain ⟨η,hη,h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h1.and h2)
  let ε := min 1 η
  have he : 0 < ε := lt_min zero_lt_one hη
  refine ⟨ε,δ/128,D,by positivity,hD,he,min_le_left ..,
    (h (show ε ∈ closedBall (0:ℝ) η by simpa [Real.dist_eq,abs_of_pos he] using
      (show ε ≤ η from min_le_right ..))).1.le,?_⟩
  intro u hu'
  have hu' : u-b ∈ closedBall (0:ℝ) η := by
    rw [mem_closedBall,Real.dist_eq,sub_zero,abs_le]
    have : ε ≤ η := min_le_right ..
    constructor <;> linarith [hu'.1,hu'.2]
  have h0 := (h hu').2
  change pairBound (b+(u-b)) Δ + 2*|z| < linkTemperature b z Δ at h0
  rw [show b+(u-b)=u by ring] at h0
  rw [show 128*(δ/128) = δ by ring]
  exact prefix_deletion (hloc _ (free_links (linkTemperature_pos b z Δ) h0.le)) hD
    (marginal_decay hC hg hk hu ht)

#print axioms links
end XXZ.StringsIX.TraceLimit
end
