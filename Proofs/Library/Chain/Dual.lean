import Positive
import Mathlib

/-! Strict positivity of the dual eigenfunctional on admissible paths.

We use the Riesz representation theorem in the form InnerProductSpace.toDual,
and the equality criterion integral_eq_zero_iff_of_nonneg_ae. Both come from
leanprover-community/mathlib4, fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). The two reachability assertions are explicit hypotheses. -/

noncomputable section
open MeasureTheory Set
open scoped Classical

namespace XXZ.AnnalsGibbs.Original

def Supported (f : RSpace) : Prop :=
  ∀ᵐ s ∂siteLaw, ¬legal s → f s = 0

def Access (T : RSpace →L[ℝ] RSpace) : Prop :=
  (∀ f : RSpace, 0 ≤ f → f ≠ 0 → Supported f →
    ∃ n : ℕ, 0 < ((T ^ n) f) (base false)) ∧
  (∀ᵐ s ∂siteLaw, legal s → ∃ n : ℕ, 0 < ((T ^ n) (deltaPath false)) s)

theorem supported_step (b Δ z : ℝ) (f : RSpace) : Supported (realStep b Δ z f) := by
  unfold Supported
  filter_upwards [realStep_ae b Δ z f (Filter.EventuallyEq.refl _ _)] with s h
  intro hs
  simp [h, realRow, rate, hs]

theorem realStep_pow_nonneg (b Δ z : ℝ) (n : ℕ) {f : RSpace} (hf : 0 ≤ f) :
    0 ≤ (realStep b Δ z ^ n) f := by
  induction n with
  | zero => simpa using hf
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact step_pos _ _ _ _ ih

theorem dual_pow_apply {T : RSpace →L[ℝ] RSpace} {φ : StrongDual ℝ RSpace} {r : ℝ}
    (he : φ.comp T = r • φ) (n : ℕ) (f : RSpace) :
    φ ((T ^ n) f) = r ^ n * φ f := by
  have h (g : RSpace) : φ (T g) = r * φ g := DFunLike.congr_fun he g
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, h, ih, pow_succ', mul_assoc]

/-- The negative part is an admissible test function for a positive functional.
Its integral against the representing vector is nonpositive, so it vanishes. -/
theorem dual_nonneg_repr {φ : StrongDual ℝ RSpace} (hp : ∀ f, 0 ≤ f → 0 ≤ φ f) :
    ∃ v : RSpace, (∀ᵐ s ∂siteLaw, 0 ≤ v s) ∧
      ∀ g : RSpace, φ g = ∫ s, v s * g s ∂siteLaw := by
  let v := (InnerProductSpace.toDual ℝ RSpace).symm φ
  have hv (g : RSpace) : φ g = ∫ s, v s * g s ∂siteLaw := by
    rw [← InnerProductSpace.toDual_symm_apply (x := g) (y := φ), L2.inner_def]
    simp only [Real.inner_apply, v]
  refine ⟨v, ?_, hv⟩
  let u := Lp.negPart v
  have hu : 0 ≤ u := by
    apply (Lp.coeFn_nonneg _).mp
    filter_upwards [Lp.coeFn_negPart_eq_max v] with s hs
    exact (le_max_right _ _).trans_eq hs.symm
  have hle : (fun s => v s * u s) ≤ᵐ[siteLaw] 0 := by
    filter_upwards [Lp.coeFn_negPart_eq_max v] with s hs
    change v s * Lp.negPart v s ≤ 0
    rw [hs]
    rcases le_total (v s) 0 with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg h (le_max_right _ _)
    · rw [max_eq_right (neg_nonpos.mpr h), mul_zero]
  have hi := (Lp.memLp v).integrable_mul (Lp.memLp u)
  have hz : ∀ᵐ s ∂siteLaw, v s * u s = 0 := by
    apply (integral_eq_iff_of_ae_le hi (integrable_zero _ _ _) hle).mp
    apply le_antisymm (integral_mono_ae hi (integrable_zero _ _ _) hle)
    change (∫ _ : Triple, (0 : ℝ) ∂siteLaw) ≤ ∫ s, v s * u s ∂siteLaw
    rw [MeasureTheory.integral_zero, ← hv u]
    exact hp u hu
  filter_upwards [hz, Lp.coeFn_negPart_eq_max v] with s h hs
  by_contra! hn
  have hu' : 0 < u s := hs.symm ▸ (lt_max_of_lt_left (neg_pos.mpr hn))
  exact (mul_ne_zero hn.ne hu'.ne') h

/-- If the functional annihilates the empty path then it annihilates every
iterate of that path. Reachability forces its representing vector to vanish
almost everywhere on the legal sites. -/
theorem dual_atom_pos {b Δ z : ℝ} (ha : Access (realStep b Δ z))
    {φ : StrongDual ℝ RSpace} {r : ℝ} (hr : 0 < r) (hn : φ ≠ 0)
    (hp : ∀ f, 0 ≤ f → 0 ≤ φ f) (he : φ.comp (realStep b Δ z) = r • φ) :
    0 < φ (deltaPath false) := by
  by_contra! h
  have hδ := le_antisymm h (hp _ (deltaPath_pos false))
  obtain ⟨v, hv, hrepr⟩ := dual_nonneg_repr hp
  let g (n : ℕ) := (realStep b Δ z ^ n) (deltaPath false)
  have hz : ∀ᵐ s ∂siteLaw, ∀ n, v s * g n s = 0 := by
    apply ae_all_iff.mpr
    intro n
    have hg : 0 ≤ g n := realStep_pow_nonneg _ _ _ _ (deltaPath_pos false)
    have hm : 0 ≤ᵐ[siteLaw] (fun s => v s * g n s) := by
      filter_upwards [hv, (Lp.coeFn_nonneg _).mpr hg] with s hs hs'
      exact mul_nonneg hs hs'
    apply (integral_eq_zero_iff_of_nonneg_ae hm
      ((Lp.memLp v).integrable_mul (Lp.memLp (g n)))).mp
    rw [← hrepr, show g n = (realStep b Δ z ^ n) (deltaPath false) from rfl,
      dual_pow_apply he, hδ, mul_zero]
  have hv0 : ∀ᵐ s ∂siteLaw, legal s → v s = 0 := by
    filter_upwards [hz, ha.2] with s hs hs'
    intro hl
    obtain ⟨n, hpos⟩ := hs' hl
    exact (mul_eq_zero.mp (hs n)).resolve_right hpos.ne'
  apply hn
  apply ContinuousLinearMap.ext
  intro f
  have hm : (fun s => v s * (realStep b Δ z f) s) =ᵐ[siteLaw] 0 := by
    filter_upwards [hv0, supported_step b Δ z f] with s hv' hf
    by_cases hl : legal s
    · exact mul_eq_zero_of_left (hv' hl) _
    · exact mul_eq_zero_of_right _ (hf hl)
  have hφ : φ (realStep b Δ z f) = r * φ f := DFunLike.congr_fun he f
  rw [hrepr, integral_congr_ae hm] at hφ
  rw [MeasureTheory.integral_zero'] at hφ
  exact (mul_eq_zero.mp hφ.symm).resolve_left hr.ne'

theorem atom_lower_bound (f : RSpace) (hf : 0 ≤ f) (m : Bool) :
    f (base m) • deltaPath m ≤ f := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul (f (base m)) (deltaPath m), deltaPath_ae m,
    (Lp.coeFn_nonneg _).mpr hf] with s hs hδ hp
  rw [hs, Pi.smul_apply, smul_eq_mul, hδ]
  by_cases he : s = base m
  · subst s
    simp [unitPath]
  · simpa [unitPath, he] using hp

theorem dual_pos {b Δ z : ℝ} (ha : Access (realStep b Δ z))
    {φ : StrongDual ℝ RSpace} {r : ℝ} (hr : 0 < r) (hn : φ ≠ 0)
    (hp : ∀ f, 0 ≤ f → 0 ≤ φ f) (he : φ.comp (realStep b Δ z) = r • φ)
    {f : RSpace} (hf : 0 ≤ f) (hne : f ≠ 0) (hs : Supported f) : 0 < φ f := by
  obtain ⟨n, hpos⟩ := ha.1 f hf hne hs
  let g := (realStep b Δ z ^ n) f
  have hbound := atom_lower_bound g (realStep_pow_nonneg b Δ z n hf) false
  have hle := hp _ (sub_nonneg.mpr hbound)
  rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at hle
  have hφ : 0 < φ g := (mul_pos hpos (dual_atom_pos ha hr hn hp he)).trans_le hle
  rw [show g = (realStep b Δ z ^ n) f from rfl, dual_pow_apply he] at hφ
  exact pos_of_mul_pos_right hφ (pow_pos hr n).le

end XXZ.AnnalsGibbs.Original
