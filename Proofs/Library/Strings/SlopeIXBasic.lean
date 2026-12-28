import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith

/-! For real convex functions on the entire line, all subgradients
at z form the closed interval between the one-sided derivatives. -/
noncomputable section
namespace XXZ.StringsIX.SlopeIX
open Set Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 210000

variable {p : ℝ → ℝ} {z a b x y : ℝ}

/-- A subgradient a of p at z, expressed as minimality after tilting. -/
abbrev IsSubgradient (p : ℝ → ℝ) (z a : ℝ) : Prop :=
  ∀ x, p z - z*a ≤ p x - x*a

abbrev UniqueSlope (p : ℝ → ℝ) : Prop :=
  ∀ z a b, a < b → IsSubgradient p z a → IsSubgradient p z b → False

theorem left_limit (hp : ConvexOn ℝ univ p) (z : ℝ) :
    Tendsto (slope p z) (𝓝[<] z) (𝓝 (derivWithin p (Iio z) z)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hp.hasDerivWithinAt_leftDeriv_of_mem_interior (by simp))

theorem right_limit (hp : ConvexOn ℝ univ p) (z : ℝ) :
    Tendsto (slope p z) (𝓝[>] z) (𝓝 (derivWithin p (Ioi z) z)) :=
  (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hp.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp))

theorem left_le_right (hp : ConvexOn ℝ univ p) (z : ℝ) :
    derivWithin p (Iio z) z ≤ derivWithin p (Ioi z) z :=
  hp.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

theorem subgradient_bounds (hp : ConvexOn ℝ univ p) (ha : IsSubgradient p z a) :
    derivWithin p (Iio z) z ≤ a ∧ a ≤ derivWithin p (Ioi z) z := by
  constructor
  · apply le_of_tendsto (left_limit hp z)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [slope_comm,slope_def_field]
    apply (div_le_iff₀ (sub_pos.mpr (show x < z from hx))).mpr
    linarith only [ha x]
  apply ge_of_tendsto (right_limit hp z)
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [slope_def_field]
  apply (le_div_iff₀ (sub_pos.mpr (show z < x from hx))).mpr
  linarith only [ha x]

theorem subgradient_of_bounds (hp : ConvexOn ℝ univ p)
    (hl : derivWithin p (Iio z) z ≤ a) (hr : a ≤ derivWithin p (Ioi z) z) :
    IsSubgradient p z a := by
  intro x
  rcases lt_trichotomy z x with h|rfl|h
  · have hs := hr.trans (hp.rightDeriv_le_slope_of_mem_interior (by simp) (mem_univ x) h)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hs
    linarith only [hs]
  · exact le_rfl
  have hs := (hp.slope_le_leftDeriv_of_mem_interior (mem_univ x) (by simp) h).trans hl
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hs
  linarith only [hs]

theorem subgradient_iff (hp : ConvexOn ℝ univ p) :
    IsSubgradient p z a ↔ a ∈ Icc (derivWithin p (Iio z) z) (derivWithin p (Ioi z) z) :=
  ⟨subgradient_bounds hp,fun h => subgradient_of_bounds hp h.1 h.2⟩

theorem left_subgradient (hp : ConvexOn ℝ univ p) (z : ℝ) :
    IsSubgradient p z (derivWithin p (Iio z) z) :=
  subgradient_of_bounds hp le_rfl (left_le_right hp z)

theorem right_subgradient (hp : ConvexOn ℝ univ p) (z : ℝ) :
    IsSubgradient p z (derivWithin p (Ioi z) z) :=
  subgradient_of_bounds hp (left_le_right hp z) le_rfl

theorem hasDerivAt_iff (hp : ConvexOn ℝ univ p) :
    HasDerivAt p a z ↔ derivWithin p (Iio z) z = a ∧ derivWithin p (Ioi z) z = a := by
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · intro h
    exact ⟨tendsto_nhds_unique (left_limit hp z) h.1,
      tendsto_nhds_unique (right_limit hp z) h.2⟩
  rintro ⟨hl,hr⟩
  exact ⟨hl ▸ left_limit hp z,hr ▸ right_limit hp z⟩

theorem subgradient_of_hasDerivAt (hp : ConvexOn ℝ univ p) (h : HasDerivAt p a z) :
    IsSubgradient p z a := by
  obtain ⟨hl,hr⟩ := (hasDerivAt_iff hp).mp h
  exact subgradient_of_bounds hp hl.le hr.ge

theorem slope_eq (hp : ConvexOn ℝ univ p) (hu : UniqueSlope p) (z : ℝ) :
    derivWithin p (Iio z) z = derivWithin p (Ioi z) z := by
  apply (left_le_right hp z).eq_or_lt.resolve_right
  exact fun h => hu z _ _ h (left_subgradient hp z) (right_subgradient hp z)

theorem hasDerivAt_of_subgradient (hp : ConvexOn ℝ univ p)
    (hu : UniqueSlope p) (ha : IsSubgradient p z a) : HasDerivAt p a z := by
  have h := subgradient_bounds hp ha
  have he := le_antisymm h.1 (h.2.trans (slope_eq hp hu z).ge)
  exact (hasDerivAt_iff hp).mpr ⟨he,(slope_eq hp hu z).symm.trans he⟩

theorem differentiable (hp : ConvexOn ℝ univ p)
    (hu : ∀ z a b : ℝ, a < b → (∀ x, p z - z*a ≤ p x - x*a) →
      (∀ x, p z - z*b ≤ p x - x*b) → False) : Differentiable ℝ p :=
  fun z => (hasDerivAt_of_subgradient hp hu (left_subgradient hp z)).differentiableAt

theorem uniqueSlope_of_differentiable (hp : ConvexOn ℝ univ p) (hd : Differentiable ℝ p) :
    UniqueSlope p := by
  intro z a b hab ha hb
  obtain ⟨hl,hr⟩ := (hasDerivAt_iff hp).mp (hd z).hasDerivAt
  exact hab.not_ge ((subgradient_bounds hp hb).2.trans
    ((hr.trans hl.symm).le.trans (subgradient_bounds hp ha).1))

theorem uniqueSlope_iff (hp : ConvexOn ℝ univ p) :
    UniqueSlope p ↔ Differentiable ℝ p :=
  ⟨differentiable hp,uniqueSlope_of_differentiable hp⟩

#print axioms XXZ.StringsIX.SlopeIX.left_limit
#print axioms XXZ.StringsIX.SlopeIX.right_limit
#print axioms XXZ.StringsIX.SlopeIX.left_le_right
#print axioms XXZ.StringsIX.SlopeIX.subgradient_bounds
#print axioms XXZ.StringsIX.SlopeIX.subgradient_of_bounds
#print axioms XXZ.StringsIX.SlopeIX.subgradient_iff
#print axioms XXZ.StringsIX.SlopeIX.left_subgradient
#print axioms XXZ.StringsIX.SlopeIX.right_subgradient
#print axioms XXZ.StringsIX.SlopeIX.hasDerivAt_iff
#print axioms XXZ.StringsIX.SlopeIX.subgradient_of_hasDerivAt
#print axioms XXZ.StringsIX.SlopeIX.slope_eq
#print axioms XXZ.StringsIX.SlopeIX.hasDerivAt_of_subgradient
#print axioms XXZ.StringsIX.SlopeIX.differentiable
#print axioms XXZ.StringsIX.SlopeIX.uniqueSlope_of_differentiable
#print axioms XXZ.StringsIX.SlopeIX.uniqueSlope_iff
end XXZ.StringsIX.SlopeIX
end
