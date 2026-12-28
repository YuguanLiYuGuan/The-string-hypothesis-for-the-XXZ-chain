import StringsIX.BandIXRatio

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

theorem FreeAnalytic.spectral (h : FreeAnalytic z Δ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (b : ℝ) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a b)
      (Z W z b (m+1)) atTop {a | Good W (m+1) a} ∧
    AnalyticOnNhd ℂ (Z W z b (m+1)) {a | Good W (m+1) a} := by
  let U := {a | Good W (m+1) a}
  have ho : IsOpen U := regular_open _ _
  let F := fun R a => if 2 ≤ R then Chain.ratio (model W) z R (m+1) a b else 0
  have ha (R : ℕ) : DifferentiableOn ℂ (F R) U := by
    by_cases h : 2 ≤ R
    · simp only [F,ite_eq_left h]
      obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' h
      exact fun a ha => (finite_value hW hw ha L z b).differentiableAt.differentiableWithinAt
    simp only [F,ite_eq_right h]
    exact differentiableOn_const _
  have hb (a : ℂ) (ha : a ∈ U) : ∃ B : ℝ, ∀ᶠ y in 𝓝 a, ∀ R, ‖F R y‖ ≤ B := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
    obtain ⟨B,hB,h⟩ := bounded_ratio (m:=m) hW hw hΔ b z (isCompact_closedBall a r)
      (fun _ ht => hs ht)
    refine ⟨B,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds a hr] with y hy R
    unfold F
    split
    · exact h R (by assumption) y hy
    rwa [norm_zero]
  have ht (a : ℂ) (ha : a ∈ U) : Tendsto (fun R => F R a) atTop (𝓝 (Z W z b (m+1) a)) := by
    refine (h.regular hW hw hΔ ha b).2.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact (ite_eq_left hR).symm
  obtain ⟨hl,hd⟩ := XXZ.StringsIX.locally_of_pointwise ho ha hb ht
  refine ⟨hl.congr_inseparable ?_,fun _ h => hd.analyticAt (ho.mem_nhds h)⟩
  filter_upwards [eventually_ge_atTop 2] with R hR a _
  exact Inseparable.of_eq (ite_eq_left hR)

theorem Disk.slope_bound (h : Disk b ρ U C) (hr : 0 < ρ)
    {F : ℝ → ℂ} (hf : ∀ t : ℝ, Tendsto (U t) atTop (𝓝 (F t)))
    {t : ℝ} (ht : (t:ℂ) ∈ ball (b:ℂ) ρ) :
    ‖slope F b t‖ ≤ (C+C)/ρ := by
  obtain ⟨f,hf',hc,he⟩ := h
  have h₀ := mem_ball_self (x:=(b:ℂ)) hr
  have hp := (norm_nonneg _).trans (hc b h₀)
  have hl : dist (f t) (f b) ≤ (C+C)/ρ * dist (t:ℂ) (b:ℂ) := by
    apply Complex.dist_le_div_mul_dist_of_mapsTo_ball hf' _ ht
    intro u hu
    exact (dist_le_norm_add_norm _ _).trans (add_le_add (hc u hu) (hc b h₀))
  rw [dist_eq_norm,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real] at hl
  rw [slope_def_module,norm_smul,norm_inv,
    tendsto_nhds_unique (hf t) (he t ht),tendsto_nhds_unique (hf b) (he b h₀)]
  by_cases htb : t = b
  · simp [htb]; positivity
  rw [inv_mul_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr htb)),mul_comm]
  exact hl

#print axioms FreeAnalytic.spectral
#print axioms Disk.slope_bound
end SeriesEnd
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
