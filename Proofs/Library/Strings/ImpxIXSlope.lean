import StringsIX.ImpxIXWindow

/-! In the common thermal interval the rapidity convergence includes
the thermal derivative. For a fixed rapidity the analytic continuation
comes from the locally uniform limit in the disk. The uniform estimate
as rapidity varies uses one interior Cauchy circle. -/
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
variable {W : Q.Weights} {m : ℕ} {z b ρ : ℝ} {y : ℂ} {K : Set ℂ}

theorem slope_eq {R : ℕ} (h : DifferentiableAt ℂ (ratioC W z R m y) (b:ℂ)) :
    deriv (Chain.ratio (model W) z R (m+1) y) b = deriv (ratioC W z R m y) (b:ℂ) := by
  rw [show Chain.ratio (model W) z R (m+1) y = _ from funext (ratio_real W z R m y)]
  exact h.hasDerivAt.comp_ofReal.deriv

theorem Window.point (h : Window W z ρ) (hy : Good W (m+1) y) (hb : (b:ℂ) ∈ ball 0 ρ) :
    AnalyticAt ℝ (fun t => Z W z t (m+1) y) b ∧
    Tendsto (fun R => Chain.ratio (model W) z R (m+1) y b) atTop (𝓝 (Z W z b (m+1) y)) ∧
    Tendsto (fun R => deriv (Chain.ratio (model W) z R (m+1) y) b)
      atTop (𝓝 (deriv (fun t => Z W z t (m+1) y) b)) := by
  have hd : ∀ᶠ R in atTop, ∀ u ∈ ball (0:ℂ) ρ,
      ‖ratioC W z (R+1) m y u - ratioC W z R m y u‖ ≤ 2 * (1/2:ℝ)^R :=
    (h.2 m {y} isCompact_singleton (by simpa using hy)).mono fun _ he => he y rfl
  obtain ⟨g,hg⟩ := telescope (F:=fun R => ratioC W z R m y)
    (hasSum_geometric_two.summable.mul_left 2) hd
  have hl := hg.tendstoLocallyUniformlyOn
  have ha : ∀ᶠ R in atTop, DifferentiableOn ℂ (ratioC W z R m y) (ball 0 ρ) :=
    (eventually_ge_atTop 2).mono fun R hR => h.1 R hR _ _
  have he (t : ℝ) (ht : (t:ℂ) ∈ ball 0 ρ) :
      Tendsto (fun R => Chain.ratio (model W) z R (m+1) y t) atTop (𝓝 (g t)) :=
    (hl.tendsto_at ht).congr fun R => (ratio_real W z R m y t).symm
  have hv (t : ℝ) (ht : (t:ℂ) ∈ ball 0 ρ) : Z W z t (m+1) y = g t := by
    rw [Z,ite_eq_right (Nat.succ_ne_zero _),(he t ht).limUnder_eq]
  have hh : (fun t => Z W z t (m+1) y) =ᶠ[𝓝 b] fun t : ℝ => g t :=
    ((Complex.continuous_ofReal.tendsto b).eventually (isOpen_ball.mem_nhds hb)).mono
      fun t ht => hv t ht
  have hg' := (hl.differentiableOn ha isOpen_ball).analyticAt (isOpen_ball.mem_nhds hb)
  refine ⟨((hg'.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt b)).congr hh.symm,
    by rw [hv b hb]; exact he b hb,?_⟩
  rw [hh.deriv_eq,hg'.differentiableAt.hasDerivAt.comp_ofReal.deriv]
  refine ((hl.deriv ha isOpen_ball).tendsto_at hb).congr' ?_
  filter_upwards [ha] with R hR
  exact (slope_eq (hR.differentiableAt (isOpen_ball.mem_nhds hb))).symm

theorem Window.uniform_values (h : Window W z ρ)
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y) (hb : (b:ℂ) ∈ ball 0 ρ) :
    TendstoUniformlyOn (fun R y => Chain.ratio (model W) z R (m+1) y b)
      (Z W z b (m+1)) atTop K := by
  have hd : ∀ᶠ R in atTop, ∀ y ∈ K, ‖Chain.ratio (model W) z (R+1) (m+1) y b -
      Chain.ratio (model W) z R (m+1) y b‖ ≤ 2 * (1/2:ℝ)^R := by
    filter_upwards [h.2 m K hk hg] with R hR y hy
    rw [ratio_real,ratio_real]
    exact hR y hy _ hb
  obtain ⟨g,ht⟩ := telescope (F:=fun R y => Chain.ratio (model W) z R (m+1) y b)
    (hasSum_geometric_two.summable.mul_left 2) hd
  exact ht.congr_right fun y hy =>
    tendsto_nhds_unique (ht.tendsto_at hy) (h.point (hg y hy) hb).2.1

theorem Window.uniform_slopes (h : Window W z ρ)
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y) (hb : (b:ℂ) ∈ ball 0 ρ) :
    TendstoUniformlyOn (fun R y => deriv (Chain.ratio (model W) z R (m+1) y) b)
      (fun y => deriv (fun t => Z W z t (m+1) y) b) atTop K := by
  obtain ⟨r,hr,hr'⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hb)
  let F := fun R y => deriv (Chain.ratio (model W) z R (m+1) y) b
  have hd : ∀ᶠ R in atTop, ∀ y ∈ K, ‖F (R+1) y - F R y‖ ≤ 2 * (1/2:ℝ)^R / r := by
    filter_upwards [h.2 m K hk hg,eventually_ge_atTop 2] with R hR hrR y hy
    have hf := h.1 (R+1) (by omega) m y
    have hg' := h.1 R hrR m y
    have hu := hf.differentiableAt (isOpen_ball.mem_nhds hb)
    have hv := hg'.differentiableAt (isOpen_ball.mem_nhds hb)
    unfold F
    rw [slope_eq hu,slope_eq hv,←deriv_sub hu hv]
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
    · exact ((hf.sub hg').mono (closure_ball_subset_closedBall.trans hr')).diffContOnCl
    exact fun u hu => hR y hy u (hr' (sphere_subset_closedBall hu))
  obtain ⟨g,ht⟩ := telescope (F:=F) ((hasSum_geometric_two.summable.mul_left 2).div_const r) hd
  exact ht.congr_right fun y hy =>
    tendsto_nhds_unique (ht.tendsto_at hy) (h.point (hg y hy) hb).2.2

theorem Window.spectral (h : Window W z ρ) (hy : Good W (m+1) y) (hb : (b:ℂ) ∈ ball 0 ρ) :
    SpectralLimit W b z m y (Z W z) := by
  obtain ⟨r,hr,hg⟩ := nhds_basis_closedBall.mem_iff.mp ((regular_open W (m+1)).mem_nhds hy)
  have hk := isCompact_closedBall y r
  have hg' : ∀ x ∈ closedBall y r, Good W (m+1) x := fun _ hx => hg hx
  exact ⟨ball y r,isOpen_ball,mem_ball_self hr,fun _ hx => hg' _ (ball_subset_closedBall hx),
    ((h.uniform_values hk hg' hb).mono ball_subset_closedBall).tendstoLocallyUniformlyOn,
    ((h.uniform_slopes hk hg' hb).mono ball_subset_closedBall).tendstoLocallyUniformlyOn⟩

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.point
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.uniform_values
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.uniform_slopes
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.spectral
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
