import StringsIX.GridIXSegment
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.MetricSpace.Thickening

/-! Cauchy's derivative estimate converts a bound on P' into local
control of P'. Hence pointwise positivity in the limit on a compact
interval suffices for a common positive lower bound in an open
convex neighborhood of that interval. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {F : ℕ → ℂ → ℂ} {a d : ℝ}

theorem derivative_control (hp : AnalyticOnNhd ℂ P U)
    (hb : ∀ v ∈ U, ‖deriv P v‖ ≤ M) (hr : 0 < R)
    (hd : ball z (2*R) ⊆ U) (hw : w ∈ ball z R) :
    |(deriv P w).re - (deriv P z).re| ≤ (M/R) * dist w z := by
  have hc (x : ℂ) (hx : x ∈ ball z R) : closedBall x R ⊆ U := by
    intro y hy
    apply hd
    rw [mem_ball]
    apply (dist_triangle _ x _).trans_lt
    linarith only [mem_ball.mp hx,mem_closedBall.mp hy]
  have hs (x : ℂ) (hx : x ∈ ball z R) : ‖deriv (deriv P) x‖ ≤ M / R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hp.deriv.differentiableOn.diffContOnCl_ball (hc x hx))
      (fun y hy => hb _ (hc x hx (sphere_subset_closedBall hy)))
  have hh := (convex_ball z R).norm_image_sub_le_of_norm_deriv_le
    (f:=deriv P) (fun x hx =>
      (hp.deriv x (hc x hx (mem_closedBall_self hr.le))).differentiableAt)
    hs (mem_ball_self hr) hw
  rw [dist_eq_norm,← sub_re]
  exact (Complex.abs_re_le_norm _).trans hh

theorem eventual_lower_at (hu : IsOpen U) (hz : z ∈ U)
    (hh : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (F i) U ∧ ∀ v ∈ U, ‖deriv (F i) v‖ ≤ M)
    {t : ℝ} (ht : 0 < t)
    (hl : Tendsto (fun i => (deriv (F i) z).re) atTop (𝓝 t)) :
    {p : (ℕ × ℝ) × ℂ | p.2 ∈ U ∧ p.1.2 ≤ (deriv (F p.1.1) p.2).re} ∈
      ((atTop : Filter ℕ) ×ˢ 𝓝[>] (0:ℝ)) ×ˢ 𝓝 z := by
  obtain ⟨r,hr,hd⟩ := Metric.isOpen_iff.mp hu z hz
  let R := r/2
  have hr' : 0 < R := half_pos hr
  have hd' : ball z (2*R) ⊆ U := by rwa [show 2*R = r from mul_div_cancel₀ r two_ne_zero]
  have hd₀ : Tendsto (fun w => (M/R) * dist w z) (𝓝 z) (𝓝 0) := by
    simpa only [id_eq,dist_self,mul_zero] using
      ((continuous_id.dist (continuous_const (y:=z))).continuousAt (x:=z)).tendsto.const_mul (M/R)
  have hi := hh.and (hl.eventually (lt_mem_nhds (show t/2 < t from half_lt_self ht)))
  have he : Iio (t/4) ∈ 𝓝[>] (0:ℝ) := mem_nhdsWithin_of_mem_nhds
    (Iio_mem_nhds (by linarith))
  have hw := (eventually_mem_set.mpr (ball_mem_nhds z hr')).and
    (hd₀.eventually (gt_mem_nhds (show 0 < t/4 by linarith)))
  refine mem_prod_iff.mpr ⟨_,prod_mem_prod hi he,_,hw,?_⟩
  rintro ⟨⟨i,b⟩,w⟩ ⟨⟨⟨⟨ha,hb⟩,hl'⟩,h₁⟩,⟨h₂,h₃⟩⟩
  change b < t/4 at h₁
  have h₄ := (abs_le.mp (derivative_control ha hb hr' hd' h₂)).1
  exact ⟨hd' (ball_subset_ball (by linarith only [hr']) h₂),
    by linarith only [h₁,h₃,h₄,hl']⟩

theorem compact_lower {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ U) (hu : IsOpen U)
    (hh : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (F i) U ∧ ∀ v ∈ U, ‖deriv (F i) v‖ ≤ M)
    (hl : ∀ v ∈ K, ∃ t : ℝ, 0 < t ∧ Tendsto (fun i => (deriv (F i) v).re) atTop (𝓝 t)) :
    ∃ b r : ℝ, 0 < b ∧ 0 < r ∧ thickening r K ⊆ U ∧
      ∀ᶠ i in atTop, ∀ v ∈ thickening r K, b ≤ (deriv (F i) v).re := by
  let A := {p : (ℕ × ℝ) × ℂ | p.2 ∈ U ∧ p.1.2 ≤ (deriv (F p.1.1) p.2).re}
  have ht : A ∈ ((atTop : Filter ℕ) ×ˢ 𝓝[>] (0:ℝ)) ×ˢ 𝓝ˢ K := by
    apply hk.mem_prod_nhdsSet_of_forall
    intro v hv
    obtain ⟨t,hp,ht⟩ := hl v hv
    exact eventual_lower_at hu (hs hv) hh hp ht
  obtain ⟨S,hS,V,hV,hSV⟩ := mem_prod_iff.mp ht
  obtain ⟨B,hB,C,hC,hBC⟩ := mem_prod_iff.mp hS
  obtain ⟨b,hb,hp⟩ := ((eventually_mem_set.mpr hC).and self_mem_nhdsWithin).exists
  obtain ⟨r,hr,hsub⟩ := (hasBasis_nhdsSet_thickening hk).mem_iff.mp hV
  obtain ⟨i,hi⟩ := (eventually_mem_set.mpr hB).exists
  have h (j : ℕ) (hj : j ∈ B) (w : ℂ) (hw : w ∈ thickening r K) :
      w ∈ U ∧ b ≤ (deriv (F j) w).re :=
    hSV (show ((j,b),w) ∈ S ×ˢ V from ⟨hBC ⟨hj,hb⟩,hsub hw⟩)
  exact ⟨b,r,hp,hr,fun _ hw => (h i hi _ hw).1,
    (eventually_mem_set.mpr hB).mono fun j hj w hw => (h j hj w hw).2⟩

theorem derivative_neighborhood (hu : IsOpen U)
    (hi : ∀ x ∈ Icc a d, (x:ℂ) ∈ U)
    (hh : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (F i) U ∧ ∀ v ∈ U, ‖deriv (F i) v‖ ≤ M)
    (hl : ∀ x ∈ Icc a d, ∃ t : ℝ, 0 < t ∧
      Tendsto (fun i => (deriv (F i) x).re) atTop (𝓝 t)) :
    ∃ (V : Set ℂ) (b : ℝ), IsOpen V ∧ V ⊆ U ∧ (∀ x ∈ Icc a d, (x:ℂ) ∈ V) ∧
      ∀ᶠ i in atTop, Bounds (F i) V b M := by
  let K := Complex.ofReal '' Icc a d
  have hk : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hc : Convex ℝ K := (convex_Icc a d).linear_image Complex.ofRealCLM.toLinearMap
  obtain ⟨b,r,hb,hr,hs,hl'⟩ := compact_lower hk (image_subset_iff.mpr hi) hu hh
    (by rintro _ ⟨x,hx,rfl⟩; exact hl x hx)
  refine ⟨thickening r K,b,isOpen_thickening,hs,
    fun x hx => self_subset_thickening hr K (mem_image_of_mem _ hx),?_⟩
  filter_upwards [hh,hl'] with i hi hlow
  exact ⟨hb,hc.thickening r,hi.1.mono hs,hlow,fun _ hw => hi.2 _ (hs hw)⟩

#print axioms XXZ.StringsIX.GridIX.derivative_control
#print axioms XXZ.StringsIX.GridIX.eventual_lower_at
#print axioms XXZ.StringsIX.GridIX.compact_lower
#print axioms XXZ.StringsIX.GridIX.derivative_neighborhood
end XXZ.StringsIX.GridIX
end
