import StringsIX.BandIXDisk
import StringsIX.BandIXPerturb

noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

open Metric
namespace SeriesEnd
variable {W : Q.Weights} {b z Δ ρ C K x y : ℝ} {a : ℂ} {d n m k l : ℕ}
variable {r : Bool} {P Q : ChainOp} {D F : Square (Fin d) ℂ} {X Y H : JointOp d}
variable {U V : ℝ → ℕ → ℂ} {v : Fin d → ℂ}

theorem variation_bound (d : ℕ) (x : ℝ) :
    ∃ c : ℝ, ∀ A : Square (Edge d) ℂ, ‖A‖ ≤ x → variation A ≤ c := by
  let L (i j : Edge d) : Square (Edge d) ℂ →ₗ[ℂ] ℂ :=
    { toFun := fun X => X i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨∑ i, ∑ j, ‖(L i j).toContinuousLinearMap‖*x,fun A ha =>
    sum_le_sum fun i _ => sum_le_sum fun j _ => ?_⟩
  exact ((L i j).toContinuousLinearMap.le_opNorm A).trans
    (mul_le_mul_of_nonneg_left ha (norm_nonneg _))

theorem Disk.shrink (h : Disk b ρ V C) (hρ : 0 < ρ)
    (hl : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, c ≤ ‖V b n‖) :
    ∃ r c : ℝ, 0 < r ∧ r ≤ ρ ∧ 0 < c ∧
      ∀ {U : ℝ → ℕ → ℂ} {x : ℝ}, Disk b ρ U x →
        Disk b r (fun t n => U t n / V t n) (x/c) := by
  obtain ⟨f,hf,_,ht⟩ := h
  obtain ⟨a,ha,he⟩ := hl
  have hg : a ≤ ‖f b‖ := ge_of_tendsto (ht b (mem_ball_self hρ)).norm he
  have h₁ : ContinuousAt f (b:ℂ) :=
    (hf.differentiableAt (ball_mem_nhds _ hρ)).continuousAt
  obtain ⟨r,hp,hr⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (ball_mem_nhds (b:ℂ) hρ)
      (h₁.norm.eventually (lt_mem_nhds (show a/2 < ‖f b‖ by linarith))))
  let δ := min r ρ
  have hs : ball (b:ℂ) δ ⊆ ball (b:ℂ) ρ := ball_subset_ball (min_le_right _ _)
  have h₂ (u) (hu : u ∈ ball (b:ℂ) δ) : a/2 < ‖f u‖ :=
    (hr (ball_subset_ball (min_le_left _ _) hu)).2
  have hc : 0 < a/2 := by positivity
  have hn (u) (hu : u ∈ ball (b:ℂ) δ) := norm_pos_iff.mp (hc.trans (h₂ u hu))
  refine ⟨δ,a/2,lt_min hp hρ,min_le_right ..,hc,?_⟩
  intro U x hx
  obtain ⟨g,hg,hb,ht'⟩ := hx
  refine ⟨fun u => g u / f u,(hg.mono hs).div (hf.mono hs) hn,?_,?_⟩
  · intro u hu
    rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hb u (hs hu))) (hb u (hs hu)) hc (h₂ u hu).le
  · intro t h
    exact (ht' t (hs h)).div (ht t (hs h)) (hn t h)

#print axioms variation_bound
#print axioms Disk.shrink
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
