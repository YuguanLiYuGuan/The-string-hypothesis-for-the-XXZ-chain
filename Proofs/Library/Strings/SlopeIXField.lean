import StringsIX.SlopeIXRange

/-! Select the pressure field at a density. Only interior densities
are used. For sector sequences converging to the interior, the
finite-volume equation is required only eventually. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 210000

variable {p : ℝ → ℝ} {z a b x y : ℝ}

variable {C D ν : ℝ}

/-- A total function for taking limits. The minimization statement
below is used only on the open interval (0,1). -/
def fieldAtDensity (p : ℝ → ℝ) (ν : ℝ) : ℝ :=
  Classical.epsilon (fun z => IsSubgradient p z (ν-1/2))

theorem field_minimizes (hp : ConvexOn ℝ univ p)
    (hlo : ∀ x, |x|/2 - C ≤ p x) (hν : ν ∈ Ioo (0:ℝ) 1) :
    IsSubgradient p (fieldAtDensity p ν) (ν-1/2) :=
  Classical.epsilon_spec (minimizer_density hp hlo hν)

theorem field_hasDerivAt (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hlo : ∀ x, |x|/2 - C ≤ p x) (hν : ν ∈ Ioo (0:ℝ) 1) :
    HasDerivAt p (ν-1/2) (fieldAtDensity p ν) :=
  hasDerivAt_of_subgradient hp hu (field_minimizes hp hlo hν)

theorem field_eq_iff (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x) (hν : ν ∈ Ioo (0:ℝ) 1) :
    fieldAtDensity p ν = z ↔ HasDerivAt p (ν-1/2) z := by
  constructor
  · rintro rfl
    exact field_hasDerivAt hp hu hlo hν
  intro h
  exact minimizer_unique hs (field_minimizes hp hlo hν) (subgradient_of_hasDerivAt hp h)

theorem field_strictMonoOn (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x) :
    StrictMonoOn (fieldAtDensity p) (Ioo 0 1) := by
  intro u hu' v hv huv
  exact field_lt hu hs (field_minimizes hp hlo hu') (field_minimizes hp hlo hv)
    (by linarith only [huv])

theorem field_continuousOn (hp : ConvexOn ℝ univ p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x) :
    ContinuousOn (fieldAtDensity p) (Ioo 0 1) := by
  intro x hx
  have ht := (tendsto_id (x:=𝓝 x)).mono_left
    (nhdsWithin_le_nhds (s:=Ioo 0 1))
  exact inverse_tendsto hp hs (field_minimizes hp hlo hx)
    (ht.sub tendsto_const_nhds)
    (eventually_mem_nhdsWithin.mono fun _ h => field_minimizes hp hlo h)

theorem half_filling (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (he : Function.Even p) (hlo : ∀ x, |x|/2 - C ≤ p x) : fieldAtDensity p (1/2) = 0 := by
  have h := field_minimizes hp hlo (show (1/2:ℝ) ∈ Ioo 0 1 by constructor <;> norm_num)
  rw [sub_self] at h
  exact field_zero hs he h

theorem field_reflection (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (he : Function.Even p) (hlo : ∀ x, |x|/2 - C ≤ p x) (hν : ν ∈ Ioo (0:ℝ) 1) :
    fieldAtDensity p (1-ν) = -fieldAtDensity p ν := by
  have hν' : 1 - ν ∈ Ioo (0:ℝ) 1 := by
    constructor <;> linarith only [hν.1,hν.2]
  have h := subgradient_neg he (field_minimizes hp hlo hν)
  rw [show -(ν - 1/2) = 1 - ν - 1/2 by ring] at h
  exact minimizer_unique hs (field_minimizes hp hlo hν') h

theorem sector_tilt (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x)
    {L M : ℕ → ℕ} (hν : ν ∈ Ioo (0:ℝ) 1)
    (hM : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 ν)) :
    (∀ᶠ n in atTop, HasDerivAt p ((M n:ℝ)/L n - 1/2) (fieldAtDensity p ((M n:ℝ)/L n))) ∧
    Tendsto (fun n => fieldAtDensity p ((M n:ℝ)/L n)) atTop (𝓝 (fieldAtDensity p ν)) := by
  have hi := hM.eventually (isOpen_Ioo.mem_nhds hν)
  have hd := hi.mono (fun _ h => field_hasDerivAt hp hu hlo h)
  exact ⟨hd,tilt_tendsto hp hs (field_hasDerivAt hp hu hlo hν) hM hd⟩

theorem reference_field (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (he : Function.Even p)
    (h : ∀ x, |p x - Real.log (2*Real.cosh (x/2))| ≤ C)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt p (ν-1/2) z ∧
      (∀ y, HasDerivAt p (ν-1/2) y → y = z) ∧
      ∀ L M : ℕ → ℕ, Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 ν) →
        ∃ Z : ℕ → ℝ, (∀ᶠ n in atTop, HasDerivAt p ((M n:ℝ)/L n - 1/2) (Z n)) ∧
          Tendsto Z atTop (𝓝 z) := by
  have hi : ν ∈ Ioo (0:ℝ) 1 := ⟨hν,by linarith only [hν']⟩
  have hlo := (linear_bounds h).1
  refine ⟨fieldAtDensity p ν,field_nonpos hs he (field_minimizes hp hlo hi) (sub_nonpos.mpr hν'),
    field_hasDerivAt hp hu hlo hi,?_,?_⟩
  · exact fun _ hy => ((field_eq_iff hp hu hs hlo hi).mpr hy).symm
  intro L M hM
  exact ⟨_,sector_tilt hp hu hs hlo hi hM⟩

/-- At the endpoints the inverse leaves every bounded interval. -/
theorem field_at_zero (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x)
    (hhi : ∀ x, p x ≤ |x|/2 + D) : Tendsto (fieldAtDensity p) (𝓝[>] 0) atBot := by
  apply tendsto_atBot.mpr
  intro x
  have h := left_subgradient hp x
  have ht := (abs_lt.mp (interior_slope hp hs hhi h)).1
  have h₀ : 0 < derivWithin p (Iio x) x + 1/2 := by linarith only [ht]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h₀)] with ν hν hν' hv
  exact (field_lt hu hs (field_minimizes hp hlo ⟨hν,hν'⟩) h
    (sub_lt_iff_lt_add.mpr hv)).le

theorem field_at_one (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (hlo : ∀ x, |x|/2 - C ≤ p x)
    (hhi : ∀ x, p x ≤ |x|/2 + D) : Tendsto (fieldAtDensity p) (𝓝[<] 1) atTop := by
  apply tendsto_atTop.mpr
  intro x
  have h := right_subgradient hp x
  have ht := (abs_lt.mp (interior_slope hp hs hhi h)).2
  have h₁ : derivWithin p (Ioi x) x + 1/2 < 1 := by linarith only [ht]
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one),
    mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h₁)] with ν hν hν' hv
  exact (field_lt hu hs h (field_minimizes hp hlo ⟨hν',hν⟩)
    (lt_sub_iff_add_lt.mpr hv)).le

#print axioms XXZ.StringsIX.SlopeIX.field_minimizes
#print axioms XXZ.StringsIX.SlopeIX.field_hasDerivAt
#print axioms XXZ.StringsIX.SlopeIX.field_eq_iff
#print axioms XXZ.StringsIX.SlopeIX.field_strictMonoOn
#print axioms XXZ.StringsIX.SlopeIX.field_continuousOn
#print axioms XXZ.StringsIX.SlopeIX.half_filling
#print axioms XXZ.StringsIX.SlopeIX.field_reflection
#print axioms XXZ.StringsIX.SlopeIX.sector_tilt
#print axioms XXZ.StringsIX.SlopeIX.reference_field
#print axioms XXZ.StringsIX.SlopeIX.field_at_zero
#print axioms XXZ.StringsIX.SlopeIX.field_at_one
end XXZ.StringsIX.SlopeIX
end
