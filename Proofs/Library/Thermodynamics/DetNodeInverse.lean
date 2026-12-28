import XXZ.PhaseFourDetOrbitDiff
import XXZ.PhaseFourDetShiftDerivative

/-! Step 63 resonance §4. The argument of PhaseFourDetOrbitInverse
with domain and codomain of equal dimension, equipped with their
own norms. No norm comparison for the evaluation map is used. -/
noncomputable section
open Metric Filter Set
open scoped Topology NNReal
namespace XXZ.Step65.Orbits.Nodes
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    {f : E → F} {x : E} {K : ℝ}

def linearEquiv (dim : Module.finrank ℂ E = Module.finrank ℂ F) (A : E →L[ℂ] F) (h : Function.Injective A) : E ≃L[ℂ] F :=
  (LinearEquiv.ofBijective A.toLinearMap
    ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank dim).mp h⟩).toContinuousLinearEquiv

theorem derivative_variation (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) {p : E} (hp : p ∈ ball x (1/(2*K^2))) :
    ‖fderiv ℂ f p - fderiv ℂ f x‖ ≤ 1/(2*K) := by
  have hK : 0 < K := by linarith
  have hc (q) (hq : q ∈ closedBall x (1+1)) : ‖fderiv ℂ f q‖ ≤ K := by
    apply derivative_bound hf hK.le _ hq
    rwa [show (1:ℝ)+1+1=3 by norm_num]
  have hd (q) (hq : q ∈ closedBall x 1) : ‖fderiv ℂ (fderiv ℂ f) q‖ ≤ K :=
    derivative_bound (fun u => (hf u).fderiv) hK.le hc hq
  have hi : 1/(2*K^2) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr;nlinarith
  have hp' := (mem_ball.mp hp).le
  have ht : p ∈ closedBall x 1 := mem_closedBall.mpr (hp'.trans hi)
  apply ((convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hf y).fderiv.differentiableAt) hd
    (mem_closedBall_self zero_le_one) ht).trans
  rw [←dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left hp' hK.le).trans
  exact le_of_eq (by field_simp)

theorem injective_near (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) (hl : ∀ v, ‖v‖ ≤ K * ‖fderiv ℂ f x v‖)
    {p : E} (hp : p ∈ ball x (1/(2*K^2))) :
    Function.Injective (fderiv ℂ f p) := by
  have hK : 0 < K := by linarith
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ha := (fderiv ℂ f p - fderiv ℂ f x).le_of_opNorm_le (derivative_variation hf hk h hp) v
  rw [sub_apply,hv,zero_sub,norm_neg] at ha
  have hb := (hl v).trans (mul_le_mul_of_nonneg_left ha hK.le)
  rw [show K*(1/(2*K)*‖v‖) = ‖v‖/2 by field_simp] at hb
  exact norm_le_zero_iff.mp (by linarith)

theorem inverse_disk [Nontrivial F] (dim : Module.finrank ℂ E = Module.finrank ℂ F)
    (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) (hl : ∀ v, ‖v‖ ≤ K * ‖fderiv ℂ f x v‖) :
    ∃ g : F → E, (∀ᶠ p in 𝓝 x, g (f p) = p) ∧
      ∀ y ∈ ball (f x) (1/(8*K^3)), AnalyticAt ℂ g y ∧ f (g y) = y ∧
        Function.Injective (fderiv ℂ f (g y)) := by
  have hK : 0 < K := by linarith
  let r := 1/(2*K^2)
  have hr : 0 < r := by unfold r;positivity
  let c : ℝ≥0 := ⟨1/(2*K),by positivity⟩
  have h0 : x ∈ ball x r := mem_ball_self hr
  let e := linearEquiv dim _ (injective_near hf hk h hl h0)
  have he : ‖e.symm.toContinuousLinearMap‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK.le
    intro v
    have hv := hl (e.symm v)
    change ‖e.symm v‖ ≤ K * ‖e (e.symm v)‖ at hv
    rwa [e.apply_symm_apply] at hv
  have he' : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    apply norm_pos_iff.mpr
    obtain ⟨v,hv⟩ := exists_ne (0:F)
    intro ha
    apply hv
    apply e.symm.injective
    rw [map_zero]
    exact DFunLike.congr_fun ha v
  have hc : c < ‖e.symm.toContinuousLinearMap‖₊⁻¹ := by
    rw [←NNReal.coe_lt_coe,NNReal.coe_inv]
    change 1/(2*K) < ‖e.symm.toContinuousLinearMap‖⁻¹
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity) he').mpr (by linarith)
  have ha : ApproximatesLinearOn f e.toContinuousLinearMap (ball x r) c := by
    intro p hp q hq
    exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun u _ => (hf u).differentiableAt)
      (fun u hu => derivative_variation hf hk h hu) hq hp
  let u := ha.toOpenPartialHomeomorph f (ball x r) (Or.inr hc) isOpen_ball
  refine ⟨u.symm,?_,?_⟩
  · filter_upwards [ball_mem_nhds x hr] with p hp
    exact u.left_inv hp
  intro y hy
  have ht : y ∈ u.target := by
    have hsub : closedBall x (r/2) ⊆ ball x r :=
      closedBall_subset_ball (by linarith)
    apply Set.image_mono hsub
    apply ha.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
      (by positivity) hsub
    apply (mem_closedBall.mpr ((mem_ball.mp hy).le.trans _))
    change 1/(8*K^3) ≤ (‖e.symm.toContinuousLinearMap‖⁻¹-1/(2*K))*(r/2)
    calc
      _ = (K⁻¹-1/(2*K))*(r/2) := by unfold r;field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub_right ((inv_le_inv₀ hK he').mpr he) _) (by positivity)
  have hi := injective_near hf hk h hl (show u.symm y ∈ ball x r from u.map_target ht)
  exact ⟨u.analyticAt_symm (i:=linearEquiv dim _ hi) ht (hf _) rfl,u.right_inv ht,hi⟩

end XXZ.Step65.Orbits.Nodes
