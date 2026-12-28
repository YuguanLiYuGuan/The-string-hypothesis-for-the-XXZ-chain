import XXZ.PhaseThreeJacShift
import XXZ.PhaseThreeChartPunctured
import XXZ.PhaseThreeChartIFT

/-! Step 61, count §6. Original Jacobian in coefficient coordinates.
It is evaluated on the actual, unscaled solution, in a punctured complex
neighbourhood. No reality condition is imposed on the perturbation. -/
noncomputable section
open Polynomial Complex Module Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k : ℕ} {η : ℂ} {w : Normal n m k 0}

/-- Determinant with respect to the 2n polynomial coefficients, holding η fixed. -/
def origJ (n : ℕ) (z : ℂ) (x : Values n 0) : ℂ :=
  LinearMap.det (fderiv ℂ (original n z) x).toLinearMap

theorem origJ_eq (n : ℕ) (z : ℂ) (x : Values n 0) :
    origJ n z x =
      jac (LinearEquiv.refl ℂ _) (fun p : ℂ × Values n 0 => original n p.1 p.2) (z,x) := by
  have he : fderiv ℂ (original n z) x =
      partialMap (fun p : ℂ × Values n 0 => original n p.1 p.2) (z,x) :=
    (partial_has (analytic_original n z x)).fderiv
  unfold origJ
  rw [he]
  rfl

theorem isolate {D P G δ : ℂ} {h n : ℕ} (hδ : δ ≠ 0) (hg : G ≠ 0)
    (he : D = P * (δ⁻¹)^n * G * δ^h) :
    P = δ ^ ((n:ℤ) - (h:ℤ)) * (D/G) := by
  rw [he,zpow_sub₀ hδ,zpow_natCast,zpow_natCast,inv_pow]
  field_simp

theorem ratio_point (hm : 0 < m) (hs : sinh η ≠ 0) (hp : δ m η ≠ 0) (hk : k*m ≤ n)
    (e : Values n 0 ≃ₗ[ℂ] Param n m k 0) (d : ℕ) (x : Param n m k 0)
    (ho : AnalyticAt ℂ (output w d) (η,x))
    (hr : AnalyticAt ℂ (baseRaw w d) (η,scaleParam (δ m η) x))
    (hg : jac e (baseRaw w d) (η,scaleParam (δ m η) x) ≠ 0) :
    origJ n η (unscaled n (δ m η)⁻¹ (baseRaw w d (η,scaleParam (δ m η) x))) =
      δ m η ^ ((n:ℤ) - ((2*n-(n-k*m)-2*k:ℕ):ℤ)) *
      (jac ((baseEquiv n).symm.trans e) (output w d) (η,x) /
        jac e (baseRaw w d) (η,scaleParam (δ m η) x)) := by
  rw [origJ_eq]
  apply isolate hp hg
  have hx := transform e (baseEquiv n) (baseOffset n)
    (scaling n m k 0 (δ m η)) (unscaled n (δ m η)⁻¹) (baseRaw w d)
    (fun p => original n p.1 p.2) ho hr (analytic_original n _ _)
    (output_regular hm hs hp hk w d)
  rw [det_unscaled,det_scaling hm hk] at hx
  exact hx

theorem scaled_analytic {a : ℂ → Param n m k 0} (hm : 2 ≤ m) (hd : d.Coprime m)
    (ha : AnalyticAt ℂ a (angle d m)) :
    AnalyticAt ℂ (fun z => (z,scaleParam (δ m z) (a z))) (angle d m) := by
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hδ : AnalyticAt ℂ (δ m) (angle d m) := Family.delta (η:=id) analyticAt_id hs m
  exact analyticAt_id.prod ((analyticAt_fst.comp ha).prod
    ((analyticAt_fst.comp (analyticAt_snd.comp ha)).prod
      (hδ.smul (analyticAt_snd.comp (analyticAt_snd.comp ha)))))

theorem order_of_branch (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (a : ℂ → Param n m k 0) (ha : AnalyticAt ℂ a (angle d m))
    {x : Param n m k 0} (hx : scaleParam 0 (a (angle d m)) = x)
    (hi : Function.Injective (partialMap (output w d) (angle d m,a (angle d m))))
    (hj : Function.Injective (partialMap (baseRaw w d) (angle d m,x))) :
    let J := fun z => origJ n z (unscaled n (δ m z)⁻¹
      (baseRaw w d (z,scaleParam (δ m z) (a z))))
    MeromorphicAt J (angle d m) ∧
      meromorphicOrderAt J (angle d m) = (((-((m:ℤ)-2)*k : ℤ)) : WithTop ℤ) := by
  have hm' : 0 < m := by omega
  let α := angle d m
  have hs := scaled_analytic hm hd ha
  let l := fun z => (z,scaleParam (δ m z) (a z))
  have hl : l α = (α,x) := by simp only [l,α,delta_zero hm',hx]
  have he : finrank ℂ (Values n 0) = finrank ℂ (Param n m k 0) := by
    rw [param_dim hm' hk (Nat.zero_le k)]
    simp [Values,Var,Idx,finrank_pi,two_mul]
  let e := (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq he).some
  have hr : AnalyticAt ℂ (baseRaw w d) (l α) := by rw [hl];exact baseRaw_at _ hm' _ _
  have hg := (analytic_jac e hr).comp (f:=l) (x:=α) hs
  have hn : jac e (baseRaw w d) (l α) ≠ 0 := by rw [hl];exact jac_ne e hj
  let v := (baseEquiv n).symm.trans e
  have ho := output_at w hm hd (a α)
  have hl' : AnalyticAt ℂ (fun z => (z,a z)) α := analyticAt_id.prod ha
  have ht := (analytic_jac v ho).comp (f:=fun z => (z,a z)) (x:=α) hl'
  have hn' := jac_ne v hi
  have hu := ht.div hg hn
  rw [← PhaseThreeCount.coordinate_exponent hm ((Nat.le_div_iff_mul_le hm').mpr hk)]
  refine PhaseThreeCount.order_local _ (delta_simple hm hd) hu (div_ne_zero hn' hn) ?_
  filter_upwards [delta_event hm hd,
    (hl'.continuousAt.tendsto.eventually ho.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hs.continuousAt.tendsto.eventually hr.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.tendsto.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with z hz hz₁ hz₂ hz₃
  exact ratio_point hm' hz.1 hz.2 hk e d (a z) hz₁ hz₂ hz₃

end XXZ.Step61.Chart.Jac

