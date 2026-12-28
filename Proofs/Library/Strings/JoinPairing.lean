import StringsIX.SelectDerivativeLimit

/-! Integrate against a compactly supported continuous test function in the
observation variable. The argument works for every finite measure on the
sphere. It uses the continuity of the translated kernels in local Lᵖ. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

open Set Metric
variable {K : ℂ → Point → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem kernel_mem (h : ContinuousKernel p K) (a : ℂ) (z : OnePoint ℂ) (R : ℝ) :
    MemLp (fun w => K (w+a) (chart z)) p (window R) := by
  obtain ⟨F,hF,_⟩ := h R
  exact MemLp.ae_eq (hF a z) (Lp.memLp (F a z))

theorem potential_mem (h : ContinuousKernel p K) (hk : JointlyMeasurable K)
    (ν : FiniteMeasure (OnePoint ℂ)) (a : ℂ) (R : ℝ) :
    MemLp (fun w => limitPotential ν K (w+a)) p (window R) := by
  have : IsFiniteMeasure (window R) := window_finite R
  obtain ⟨F,hF,hc⟩ := h R
  have ht : Continuous (F a) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (F a) (ν : Measure (OnePoint ℂ)) :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact MemLp.ae_eq (integral_representative hi (hk.translated a).aestronglyMeasurable
    (hF a)) (Lp.memLp _)

theorem locally_integrable_of_windows {f : ℂ → ℝ} (h : ∀ R, MemLp f p (window R)) :
    LocallyIntegrable f := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  obtain ⟨R,hR⟩ := hs.isBounded.subset_closedBall 0
  have : IsFiniteMeasure (window R) := window_finite R
  have hi : IntegrableOn f (closedBall 0 R) volume :=
    (h R).integrable (Fact.out : 1 ≤ p)
  exact hi.mono_set hR

theorem product_local (h : ContinuousKernel p K) (hk : JointlyMeasurable K)
    (ν : FiniteMeasure (OnePoint ℂ)) (a : ℂ) :
    LocallyIntegrable (fun x : OnePoint ℂ × ℂ => K (x.2+a) (chart x.1))
      ((ν : Measure (OnePoint ℂ)).prod volume) := by
  apply locallyIntegrable_iff.mpr
  intro s hs
  obtain ⟨R,hR⟩ := (hs.image continuous_snd).isBounded.subset_closedBall 0
  have hh : s ⊆ univ ×ˢ closedBall 0 R := fun x hx => ⟨mem_univ _,hR ⟨x,hx,rfl⟩⟩
  apply IntegrableOn.mono_set _ hh
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ]
  have : IsFiniteMeasure (window R) := window_finite R
  obtain ⟨F,hF,hc⟩ := h R
  have ht : Continuous (F a) := hc.comp (continuous_const.prodMk continuous_id)
  have hi : Integrable (F a) (ν : Measure (OnePoint ℂ)) :=
    ht.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact kernel_integrable_prod hi (hk.translated a).aestronglyMeasurable (hF a)

theorem support_snd {ψ : ℂ → ℝ} (hc : HasCompactSupport ψ) :
    HasCompactSupport (fun x : OnePoint ℂ × ℂ => ψ x.2) := by
  have hu : IsCompact (univ : Set (OnePoint ℂ)) := isCompact_univ
  have hs : IsCompact (tsupport ψ) := hc
  refine (hu.prod hs).of_isClosed_subset (isClosed_tsupport _) ?_
  intro x hx
  exact ⟨mem_univ _,tsupport_comp_subset_preimage ψ continuous_snd hx⟩

theorem pairing (h : ContinuousKernel p K) (hk : JointlyMeasurable K)
    (ν : FiniteMeasure (OnePoint ℂ)) (a : ℂ) {ψ : ℂ → ℝ}
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    (∫ w, limitPotential ν K (w+a) * ψ w) =
      ∫ z, (∫ w, K (w+a) (chart z) * ψ w) ∂(ν : Measure (OnePoint ℂ)) := by
  have hi : Integrable (fun x : OnePoint ℂ × ℂ => K (x.2+a) (chart x.1) * ψ x.2)
      ((ν : Measure (OnePoint ℂ)).prod volume) :=
    (product_local h hk ν a).integrable_smul_right_of_hasCompactSupport
      (hψ.comp continuous_snd) (support_snd hc)
  let G := fun z : OnePoint ℂ => fun w : ℂ => K (w+a) (chart z) * ψ w
  have hj : Integrable (Function.uncurry G) ((ν : Measure (OnePoint ℂ)).prod volume) := hi
  rw [integral_integral_swap (f:=G) hj]
  simp_rw [G,integral_mul_const]
  rfl

/-- The weak directional derivative is specified on compactly supported
C¹ tests. This includes all smooth compactly supported test functions. -/
def WeakDerivative (v : ℂ) (u g : ℂ → ℝ) : Prop :=
  LocallyIntegrable u ∧ LocallyIntegrable g ∧
  ∀ ψ : ℂ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ →
    (∫ w, u w * (fderiv ℝ ψ w) v) = -(∫ w, g w * ψ w)

theorem weak_average {H : ℂ → Point → ℝ} {v : ℂ}
    (hk : ContinuousKernel 1 K) (hm : JointlyMeasurable K)
    (hh : ContinuousKernel 1 H) (hj : JointlyMeasurable H)
    (ν : FiniteMeasure (OnePoint ℂ)) (a : ℂ)
    (hd : ∀ z, WeakDerivative v (fun w => K (w+a) (chart z))
      (fun w => H (w+a) (chart z))) :
    WeakDerivative v (fun w => limitPotential ν K (w+a))
      (fun w => limitPotential ν H (w+a)) := by
  refine ⟨locally_integrable_of_windows (potential_mem hk hm ν a),
    locally_integrable_of_windows (potential_mem hh hj ν a),?_⟩
  intro ψ hψ hc
  have ht : Continuous (fun w => (fderiv ℝ ψ w) v) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hs : HasCompactSupport (fun w => (fderiv ℝ ψ w) v) := hc.fderiv_apply ℝ v
  rw [pairing hk hm ν a ht hs,pairing hh hj ν a hψ.continuous hc,← integral_neg]
  exact integral_congr_ae (ae_of_all _ fun z => (hd z).2.2 ψ hψ hc)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.kernel_mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.potential_mem
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.locally_integrable_of_windows
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.product_local
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.support_snd
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.pairing
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.weak_average
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
