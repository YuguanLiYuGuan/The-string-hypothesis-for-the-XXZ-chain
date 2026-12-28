import StringsIX.SlopeIXBasic
import Mathlib.Algebra.Group.EvenFunction
import Mathlib.Tactic.Ring

/-! Strict midpoint convexity makes the minimizer of each tilted
function unique. Evenness determines the sign. The minimum principles
used here do not require a positive second derivative. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 210000

variable {p : ℝ → ℝ} {z a b x y : ℝ}

abbrev StrictMidpoint (p : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≠ y → p ((x+y)/2) < (p x + p y)/2

theorem strictMidpoint_iff : StrictMidpoint p ↔
    ∀ x y : ℝ, x ≠ y → 2*p ((x+y)/2) < p x + p y := by
  constructor <;> intro h x y hxy <;> linarith only [h x y hxy]

theorem strictMidpoint_of_strictConvexOn (hp : StrictConvexOn ℝ univ p) :
    StrictMidpoint p := by
  intro x y hxy
  have h := hp.2 (mem_univ x) (mem_univ y) hxy
    (show 0 < (1:ℝ)/2 by norm_num) (show 0 < (1:ℝ)/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h
  rw [show 1/2*x + 1/2*y = (x+y)/2 by ring] at h
  linarith only [h]

theorem strict_minimum (hs : StrictMidpoint p) (hx : IsSubgradient p x a) (hxy : x ≠ y) :
    p x - x*a < p y - y*a := by
  linarith only [hs x y hxy,hx ((x+y)/2)]

theorem minimizer_unique (hs : StrictMidpoint p) (hx : IsSubgradient p x a)
    (hy : IsSubgradient p y a) : x = y := by
  by_contra hn
  exact (strict_minimum hs hx hn).not_ge (hy x)

theorem slope_lt (hs : StrictMidpoint p) (hx : IsSubgradient p x a)
    (hy : IsSubgradient p y b) (hxy : x < y) : a < b := by
  by_contra! h
  have h' := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr hxy).le (sub_nonpos.mpr h)
  linarith only [strict_minimum hs hx hxy.ne,hy x,h']

theorem field_lt (hu : UniqueSlope p) (hs : StrictMidpoint p)
    (hx : IsSubgradient p x a) (hy : IsSubgradient p y b) (hab : a < b) : x < y := by
  rcases lt_trichotomy x y with h|rfl|h
  · exact h
  · exact (hu _ _ _ hab hx hy).elim
  exact (hab.asymm (slope_lt hs hy hx h)).elim

theorem deriv_strictMono (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) : StrictMono (deriv p) :=
  fun x y hxy => slope_lt hs
    (subgradient_of_hasDerivAt hp ((differentiable hp hu) x).hasDerivAt)
    (subgradient_of_hasDerivAt hp ((differentiable hp hu) y).hasDerivAt) hxy

theorem subgradient_neg (he : Function.Even p) (hz : IsSubgradient p z a) :
    IsSubgradient p (-z) (-a) := by
  intro x
  simpa only [he z,he x,neg_mul,mul_neg,neg_neg] using hz (-x)

theorem field_nonpos (hs : StrictMidpoint p) (he : Function.Even p)
    (hz : IsSubgradient p z a) (ha : a ≤ 0) : z ≤ 0 := by
  by_contra! h
  have hn := slope_lt hs (subgradient_neg he hz) hz (by linarith only [h])
  linarith only [ha,hn]

theorem field_neg (hu : UniqueSlope p) (hs : StrictMidpoint p) (he : Function.Even p)
    (hz : IsSubgradient p z a) (ha : a < 0) : z < 0 := by
  have hn := field_lt hu hs hz (subgradient_neg he hz) (by linarith only [ha])
  linarith only [hn]

theorem field_zero (hs : StrictMidpoint p) (he : Function.Even p)
    (hz : IsSubgradient p z 0) : z = 0 := by
  have hn : IsSubgradient p (-z) 0 := by simpa only [neg_zero] using subgradient_neg he hz
  linarith only [minimizer_unique hs hz hn]

theorem tilt (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p) (hs : StrictMidpoint p)
    (hm : ∃ z, IsSubgradient p z a) : ∃! z, HasDerivAt p a z := by
  obtain ⟨z,hz⟩ := hm
  refine ⟨z,hasDerivAt_of_subgradient hp hu hz,?_⟩
  exact fun _ hy => minimizer_unique hs (subgradient_of_hasDerivAt hp hy) hz

theorem unique_tilt (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p)
    (hs : StrictMidpoint p) (he : Function.Even p)
    {ν : ℝ} (hν : ν-1/2 ≤ 0)
    (hm : ∃ z, ∀ x, p z - z*(ν-1/2) ≤ p x - x*(ν-1/2)) :
    ∃! z, z ≤ 0 ∧ HasDerivAt p (ν-1/2) z := by
  obtain ⟨z,hz,huniq⟩ := tilt hp hu hs hm
  exact ⟨z,⟨field_nonpos hs he (subgradient_of_hasDerivAt hp hz) hν,hz⟩,
    fun y hy => huniq y hy.2⟩

/-- Inverse continuity needs no differentiability away from the chosen
points. Compare with subgradients strictly between each bound and z. -/
theorem inverse_tendsto {ι : Type*} {l : Filter ι} {A Z : ι → ℝ}
    (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (hz : IsSubgradient p z a) (hA : Tendsto A l (𝓝 a))
    (hZ : ∀ᶠ i in l, IsSubgradient p (Z i) (A i)) : Tendsto Z l (𝓝 z) := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨y,hxy,hyz⟩ := exists_between hx
    have hy := left_subgradient hp y
    have ha := slope_lt hs hy hz hyz
    filter_upwards [hA.eventually (lt_mem_nhds ha),hZ] with i hi hi'
    by_contra! hle
    exact hi.asymm (slope_lt hs hi' hy (hle.trans_lt hxy))
  intro x hx
  obtain ⟨y,hzy,hyx⟩ := exists_between hx
  have hy := right_subgradient hp y
  have ha := slope_lt hs hz hy hzy
  filter_upwards [hA.eventually (gt_mem_nhds ha),hZ] with i hi hi'
  by_contra! hle
  exact hi.asymm (slope_lt hs hy hi' (hyx.trans_le hle))

theorem tilt_tendsto {ι : Type*} {l : Filter ι} {V Z : ι → ℝ} {ν : ℝ}
    (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (hz : HasDerivAt p (ν-1/2) z) (hV : Tendsto V l (𝓝 ν))
    (hZ : ∀ᶠ i in l, HasDerivAt p (V i-1/2) (Z i)) : Tendsto Z l (𝓝 z) :=
  inverse_tendsto hp hs (subgradient_of_hasDerivAt hp hz)
    (hV.sub tendsto_const_nhds) (hZ.mono fun _ h => subgradient_of_hasDerivAt hp h)

theorem tilt_continuousOn {s : Set ℝ} {Z : ℝ → ℝ}
    (hp : ConvexOn ℝ univ p) (hs : StrictMidpoint p)
    (hZ : ∀ ν ∈ s, HasDerivAt p (ν-1/2) (Z ν)) : ContinuousOn Z s := by
  intro ν hν
  exact tilt_tendsto hp hs (hZ ν hν) (V:=id) (tendsto_id.mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun i hi => hZ i hi)

#print axioms XXZ.StringsIX.SlopeIX.strictMidpoint_iff
#print axioms XXZ.StringsIX.SlopeIX.strictMidpoint_of_strictConvexOn
#print axioms XXZ.StringsIX.SlopeIX.strict_minimum
#print axioms XXZ.StringsIX.SlopeIX.minimizer_unique
#print axioms XXZ.StringsIX.SlopeIX.slope_lt
#print axioms XXZ.StringsIX.SlopeIX.field_lt
#print axioms XXZ.StringsIX.SlopeIX.deriv_strictMono
#print axioms XXZ.StringsIX.SlopeIX.subgradient_neg
#print axioms XXZ.StringsIX.SlopeIX.field_nonpos
#print axioms XXZ.StringsIX.SlopeIX.field_neg
#print axioms XXZ.StringsIX.SlopeIX.field_zero
#print axioms XXZ.StringsIX.SlopeIX.tilt
#print axioms XXZ.StringsIX.SlopeIX.unique_tilt
#print axioms XXZ.StringsIX.SlopeIX.inverse_tendsto
#print axioms XXZ.StringsIX.SlopeIX.tilt_tendsto
#print axioms XXZ.StringsIX.SlopeIX.tilt_continuousOn
end XXZ.StringsIX.SlopeIX
end
