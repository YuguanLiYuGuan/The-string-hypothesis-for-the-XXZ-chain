import XXZ.Paper93BHLimit
/-! A.3. Recover a directional derivative from the actual eigencharacters.
The inverse function theorem is applied to the nonlinear site equations. -/
noncomputable section
open Complex Matrix Filter
open scoped Topology
namespace XXZ.Paper93B.H
open Step33 Step34 Step37 Step37.FcWronskian Step61.Site Step61.Chart Step61.Orbit Step65.Det
  Step65.Station
variable {n : ℕ} {P : Formula n} {α c : ℂ}
set_option maxHeartbeats 1800000

theorem inverse_line {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {F : E → E} {w a y : E}
    (ha : AnalyticAt ℂ F w) (hb : Function.Bijective (fderiv ℂ F w)) (hw : F w = 0)
    (hy : fderiv ℂ F w y = a) {f : ℂ → E} (hf : Tendsto f (𝓝 0) (𝓝 w))
    {d : ℕ} (hd : 0 < d) (he : ∀ᶠ t in 𝓝 (0:ℂ), F (f t) = (-(t^d)) • a) :
    Tendsto (fun t : ℂ => (-(t^d))⁻¹ • (f t - w)) (𝓝[≠] 0) (𝓝 y) := by
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ F w)
    (LinearMap.ker_eq_bot.mpr hb.1) (LinearMap.range_eq_top.mpr hb.2)
  have hs : HasStrictFDerivAt F (e : E →L[ℂ] E) w := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ha.hasStrictFDerivAt
  let G := hs.localInverse F e w
  have h0 : G 0 = w := hw ▸ (show G (F w) = w from hs.eventually_left_inverse.self_of_nhds)
  have hv : HasFDerivAt G (e.symm : E →L[ℂ] E) 0 := by
    rw [←hw];exact hs.to_localInverse.hasFDerivAt
  have heq : e.symm a = y := e.symm_apply_eq.mpr (by
    change a = (e : E →L[ℂ] E) y
    unfold e;rw [ContinuousLinearEquiv.coe_ofBijective];exact hy.symm)
  have hu : HasDerivAt (fun t : ℂ => G (t • a)) y 0 := by
    rw [←heq]
    exact hv.comp_hasDerivAt_of_eq _ (line_has_deriv (0:E) a |>.congr_of_eventuallyEq
      (Eventually.of_forall fun t => (zero_add (t • a)).symm)) (by simp)
  have ht : Tendsto (fun t : ℂ => -(t^d)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hu' := (show ContinuousAt (fun t : ℂ => -(t^d)) 0 by fun_prop).tendsto
      simp only [zero_pow hd.ne',neg_zero] at hu'
      exact hu'.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with t ht using neg_ne_zero.mpr (pow_ne_zero d ht)
  refine ((hasDerivAt_iff_tendsto_slope.mp hu).comp ht).congr' ?_
  filter_upwards [he.filter_mono nhdsWithin_le_nhds,
    (hf.eventually hs.eventually_left_inverse).filter_mono nhdsWithin_le_nhds] with t h₁ h₂
  change _root_.slope _ 0 (-(t^d)) = _
  rw [slope_def_module,sub_zero,zero_smul,h0,←h₁]
  rw [show G (F (f t)) = f t from h₂]

theorem scalar_site (hr : UnscaledRead P) {θ : FcSite n} (he : Eligible P α θ)
    {w : Index n → ℂ} {v : Word n → ℂ} (hv : v ≠ 0)
    (ha : ∀ j, recovered P (α,θ) j *ᵥ v = w j • v) :
    mapCoeff n (cosh α) w = fcSiteCoordinates n θ := by
  rw [Universal.fixed_eval]
  funext j
  have h := ((Universal.fixed n (cosh α) j).eigen (l:=0) (by intro; simp) ha).2
  rw [hr.site_equation he j,smul_mulVec,one_mulVec] at h
  exact sub_eq_zero.mp ((smul_eq_zero.mp
    (show ((Universal.fixed n (cosh α) j).eval w - fcSiteCoordinates n θ j) • v = 0 by
      rw [sub_smul,h,sub_self])).resolve_right hv)

def IsLine (Z : Index n → FcMat n) (w : Index n → ℂ) :=
  ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ j, Z j *ᵥ v = w j • v

theorem along_curve (hr : UnscaledRead P) (hel : Defined P) (hp : Pivots n α)
    (hi : α.re = 0) {w : Index n → ℂ} {v : Word n → ℂ} (hv : v ≠ 0)
    (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v)
    (k : Index n) {y : Index n → ℂ} (hy : fderiv ℂ (mapCoeff n (cosh α)) w y = Pi.single k 1)
    {f : ℂ → Index n → ℂ} (hf : ContinuousAt f 0) (hf₀ : f 0 = w)
    {θ : ℂ → FcSite n} (hθ : ∀ t, fcSiteCoordinates n (θ t) = Pi.single k (-(t^fcDirectionDegree k)))
    (he : ∀ᶠ t in 𝓝 (0:ℂ), IsLine (recovered P (α,θ t)) (f t)) :
    Tendsto (fun t : ℂ => (-(t^fcDirectionDegree k))⁻¹ • (f t - w)) (𝓝[≠] 0) (𝓝 y) := by
  have ht := hel _ hp
  obtain ⟨b,hb,_,hc⟩ := Step61.Site.Station.curves
  obtain ⟨B,hB⟩ := finite_bound hr ht hp hi
  have hu := component hr ht hp hi (mul_pos hb (norm_pos_iff.mpr hp.sinh_ne))
    (hc hr ht hp hi) hv ha k k (fun θ hs => hB θ hs k)
  have hA : AnalyticAt ℂ (mapCoeff n (cosh α)) w := by
    rw [←Step61.Site.original_eq n hp.sinh_ne]
    exact (analytic_original n α w).comp (show AnalyticAt ℂ (fun x => (α,x)) w by fun_prop)
  have hw : mapCoeff n (cosh α) w = 0 := by
    rw [scalar_site hr (ht 0) hv ha]
    exact fcSiteCoordinates_zero n
  refine inverse_line hA hu.1 hw hy (hf₀ ▸ hf.tendsto) (fcDirectionDegree_pos k) ?_
  filter_upwards [he] with t ht'
  obtain ⟨v',hv',ha'⟩ := ht'
  rw [scalar_site hr (ht _) hv' ha',hθ]
  ext l; by_cases h : l=k <;> simp [h]

end XXZ.Paper93B.H

