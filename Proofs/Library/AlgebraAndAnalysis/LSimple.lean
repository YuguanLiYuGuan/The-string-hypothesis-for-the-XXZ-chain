import XXZ.Paper93BLExhaust
import XXZ.Paper93BKGerm

/-! A right inverse on an open set of targets gives a simple solution by
differentiation in all 2n directions. This does not require the target to
lie outside a further algebraic exceptional set. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational


theorem site_simple {η : ℂ} (hs : Complex.sinh η ≠ 0)
    {u : Values n 0 → Values n 0} {c : Values n 0}
    (hu : DifferentiableAt ℂ u c)
    (he : ∀ᶠ b in 𝓝 c, original n η (u b) = b) :
    Function.Bijective (fderiv ℂ (original n η) (u c)) := by
  have hd : DifferentiableAt ℂ (original n η) (u c) := by
    rw [original_eq _ hs]
    exact differentiable_mapCoeff n _ _
  have he' : original n η ∘ u =ᶠ[𝓝 c] id := he
  have hh := (hd.hasFDerivAt.comp c hu.hasFDerivAt).congr_of_eventuallyEq he'.symm
  have heq := hh.unique (hasFDerivAt_id (𝕜:=ℂ) c)
  have hsur : Function.Surjective (fderiv ℂ (original n η) (u c)) := by
    intro y
    exact ⟨fderiv ℂ u c y, DFunLike.congr_fun heq y⟩
  exact ⟨(LinearMap.injective_iff_surjective
    (f:=(fderiv ℂ (original n η) (u c)).toLinearMap)).mpr hsur,hsur⟩

theorem simple_near {e : ℂ → ℂ} {v : SiteVariables n → Values n 0}
    {a b : ℂ → ℂ[X]} (hv : JointLine n a b e v) :
    ∀ᶠ z in 𝓝 (0 : SiteVariables n), z.1 ≠ 0 → Complex.sinh (e z.1) ≠ 0 →
      Function.Bijective (fderiv ℂ (original n (e z.1)) (unscaled n z.1⁻¹ (v z))) := by
  filter_upwards [hv.1.eventually_analyticAt,hv.2.2.eventually_nhds]
    with z ha he ht hs
  let l : Values n 0 → SiteVariables n := fun c => (z.1,c)
  have hl : AnalyticAt ℂ l z.2 := analyticAt_const.prod analyticAt_id
  have ha' : AnalyticAt ℂ v (l z.2) := ha
  let u := (unscaled n z.1⁻¹).toContinuousLinearMap
  refine site_simple (u:=fun b => u (v (l b))) (c:=z.2) hs ?_ ?_
  · exact (u.differentiableAt.comp z.2 (ha'.comp hl).differentiableAt)
  · exact (hl.continuousAt.tendsto.eventually he).mono fun _ hh => hh ht

end XXZ.Paper93B.Centre
