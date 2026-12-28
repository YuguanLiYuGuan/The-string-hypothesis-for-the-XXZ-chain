import XXZ.Paper93BIRegular
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
/-! Qualitative stability of simple coprime centre solutions.
The neighbourhood in this lemma may depend on all the coefficients. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1300000

open Step65.Det.Isotropic (res res_dim)

theorem near_coprime (x : Values k 0)
    (h : IsCoprime (first x) (second ordinary x)) :
    ∀ᶠ y in 𝓝 x, IsCoprime (first y) (second ordinary y) := by
  let M (y : Values k 0) := sylvester (first y) (second ordinary y) k k
  have he (y : Values k 0) : (M y).det = res (first y) (second ordinary y) := by
    have ht : (second ordinary y).natDegree ≤ k :=
      natDegree_le_iff_coeff_eq_zero.mpr (second_high _ _)
    exact res_dim (auxiliary_first y).2 (auxiliary_first y).1 ht
  have hd : ContinuousAt M x := by
    refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      simp only [M,sylvester,Matrix.of_apply,Fin.addCases_left]
      split
      · exact ((Family.second_at (x:=fun z : Values k 0 => z) (z:=x) analyticAt_id).coeff _).continuousAt
      · exact continuousAt_const
    | right j =>
      simp only [M,sylvester,Matrix.of_apply,Fin.addCases_right]
      split
      · exact ((Family.first_at (x:=fun z : Values k 0 => z) (z:=x) analyticAt_id).coeff _).continuousAt
      · exact continuousAt_const
  have ht : (M x).det ≠ 0 := by rw [he]; exact resultant_ne_zero _ _ h
  have hc := (continuous_id.matrix_det :
    Continuous (Matrix.det : Matrix (Fin (k+k)) (Fin (k+k)) ℂ → ℂ)).continuousAt.comp hd
  filter_upwards [hc.tendsto.eventually_ne ht] with y hy
  by_contra hn
  apply hy
  change (M y).det = 0
  rw [he]
  exact resultant_eq_zero_iff.mpr ⟨Or.inl (auxiliary_first y).monic.ne_zero,hn⟩

theorem local_section {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E → E} {x : E}
    (ha : ∀ y, AnalyticAt ℂ F y) (hb : Function.Bijective (fderiv ℂ F x)) :
    ∃ g : E → E, g (F x) = x ∧ ContinuousAt g (F x) ∧
      ∀ᶠ y in 𝓝 (F x), F (g y) = y ∧ Function.Bijective (fderiv ℂ F (g y)) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ F x)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have h : HasFDerivAt F (e : E →L[ℂ] E) x := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact (ha x).differentiableAt.hasFDerivAt
  have hc : ContDiffAt ℂ 1 F x := (ha x).contDiffAt
  let g := hc.localInverse h one_ne_zero
  have hg : ContDiffAt ℂ 1 g (F x) := hc.to_localInverse h one_ne_zero
  have hu : F ∘ g =ᶠ[𝓝 (F x)] id := (hc.hasStrictFDerivAt h one_ne_zero).eventually_right_inverse
  refine ⟨g,hc.localInverse_apply_image h one_ne_zero,hg.continuousAt,?_⟩
  filter_upwards [hu.eventuallyEq_nhds, hg.eventually (by simp)] with y hy hs
  refine ⟨hy.self_of_nhds,?_⟩
  have hd := ((ha (g y)).differentiableAt.hasFDerivAt.comp y
    (hs.differentiableAt one_ne_zero).hasFDerivAt).unique
    ((hasFDerivAt_id (𝕜:=ℂ) y).congr_of_eventuallyEq hy)
  have hv : Function.Surjective (fderiv ℂ F (g y)) := fun v =>
    ⟨fderiv ℂ g y v,DFunLike.congr_fun hd v⟩
  exact ⟨(LinearMap.injective_iff_surjective (f:=(fderiv ℂ F (g y)).toLinearMap)).mpr hv,hv⟩

end XXZ.Paper93B.Centre
