import StringsIX.SeamIXFree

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

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

open Metric

namespace Seam
variable {α : Fin d → ℂ} {A B U V : JointOp d} {P Q : ChainOp} {r s : ℝ}

theorem free_tail (b z : ℝ)
    (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (α : Fin (m+1) → ℂ) :
    Tendsto (fun R => weighted b z Δ (base (m+1) Δ + edgeOp (twisted α Δ))
      (columnWeight z m) R b / relativeTrace W b z Δ R)
      atTop (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  have hr : Related α
      ((base (m+1) Δ + edgeOp (twisted α Δ)) - base (m+1) Δ)
      (ordinary W (m+1) - base (m+1) Δ) := by
    rw [add_sub_cancel_left]
    refine (edge_pair α Δ).congr (Eventually.of_forall fun _ => rfl) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Pi.sub_apply,ordinary_base hW hw hΔ _ hn]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact plain Δ _ _
  have ht := equal_charged b z (insertion Δ _) (ordinary_insertion hW hw hΔ) hr
    (columnWeight z m) b
  let F := fun R => weighted b z Δ (base (m+1) Δ + edgeOp (twisted α Δ))
    (columnWeight z m) R b
  let G := fun R => weighted b z Δ (ordinary W (m+1)) (columnWeight z m) R b
  have hh : Tendsto (fun n => (F n-G n) / relativeTrace W b z Δ n) atTop (𝓝 0) := by
    have h' := ht.norm.div_const (lower b z Δ)
    rw [norm_zero,zero_div] at h'
    refine squeeze_zero_norm' ?_ h'
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (lower_pos ..)
      (relativeTrace_lower hW hw hΔ b z hn)
  have hu := hh.add
    (tendsto_const_nhds (x:=(XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)))
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' := norm_pos_iff.mp ((lower_pos b z Δ).trans_le (relativeTrace_lower hW hw hΔ b z hn))
  unfold F G
  rw [ratio_free,sum_field,sub_div,mul_div_cancel_right₀ _ hn',sub_add_cancel]

theorem free_limit {ι : Type} {l : Filter ι} {y : ι → ℂ} (α : Fin (m+1) → ℂ) 
    (hW : Physical W)
    (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ) (hc : ∀ j y, Good W (j+1) y →
      Tendsto (fun R => Chain.ratio (model W) z R (j+1) y b) atTop (𝓝 (Z W z b (j+1) y)))
    (hy : ∀ᶠ r in l, Good W (m+1) (y r))
    (hs : Tendsto (fun r => perturbation (d:=m+1) W (y r)) l (𝓝 (twisted α Δ - untwisted (m+1) Δ))) :
    Tendsto (fun r => Z W z b (m+1) (y r)) l
      (𝓝 (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ)) := by
  let v := columnWeight z m
  let T := twisted α Δ
  let C := cost Δ (‖T‖+1) ‖(b:ℂ)‖ v
  let C₀ := 2*C/lower b z Δ
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hp,hδ,hc'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ C₀ * δ < ε := by
    have hh : Tendsto (fun x : ℝ => C₀ * x) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul (C₀)
    have hp : ∀ᶠ d : ℝ in 𝓝[>] 0, 0 < d := eventually_mem_nhdsWithin
    have hq : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 :=
      (show ∀ᶠ d : ℝ in 𝓝 0, d < 1 from gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
    exact (hp.and (hq.and (hh.eventually (gt_mem_nhds hε)))).exists
  filter_upwards [hy,hs.eventually (ball_mem_nhds _ hp)] with a hg hV
  have ht := (hc m _ hg).dist (free_tail b z hW hw hΔ α)
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) hc'
  filter_upwards [eventually_ge_atTop 2] with R hR
  let Y := perturbation W (y a) + untwisted (m+1) Δ
  have hY : ‖Y-T‖ ≤ δ := by
    rw [dist_eq_norm] at hV
    unfold Y T
    rw [show perturbation W (y a) + untwisted (m+1) Δ - twisted α Δ =
        perturbation W (y a) - (twisted α Δ - untwisted (m+1) Δ) by abel]
    exact hV.le
  have hit := compare Δ b z v hR hp hδ hY
  have hlow := relativeTrace_lower hW hw hΔ b z hR
  have he : weighted b z Δ (extra W (m+1) (y a)) v R b =
      weighted b z Δ (base (m+1) Δ+edgeOp Y) v R b := by
    unfold weighted
    rw [extra_split hW hw hΔ hg hR]
  change dist (Chain.ratio (model W) z R (m+1) (y a) b)
    (weighted b z Δ (base (m+1) Δ+edgeOp T) v R b / relativeTrace W b z Δ R) ≤ _
  rw [physical_ratio W b z Δ, show columnWeight z m = v from rfl, he,dist_eq_norm,
    ← sub_div,norm_div]
  rw [dist_eq_norm] at hit
  have hcn := cost_nonneg Δ (‖T‖+1) ‖(b:ℂ)‖ v
  refine (div_le_div₀ (by positivity) hit (lower_pos b z Δ) hlow).trans_eq ?_
  unfold C₀ C
  ring

#print axioms free_tail
#print axioms free_limit
end Seam
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
