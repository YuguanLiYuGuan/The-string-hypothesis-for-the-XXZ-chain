import Weights
import One
import RealPart

/-! Positivity and the two unit atoms on the full product L², with zero
extension away from admissible sites. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

open RealPart
def realStep (b Δ z : ℝ) : RSpace →L[ℝ] RSpace := S (oneStep b Δ z)
def realRow (b Δ z : ℝ) (f : Triple → ℝ) (s : Triple) : ℝ :=
  ∫ q : Record × Bool, rate b Δ z s (s.2.1,q) * f (s.2.1,q) ∂tailLaw

theorem cast_row (b Δ z : ℝ) (f : RSpace) {g : Triple → ℝ}
    (h : ⇑f =ᵐ[siteLaw] g) :
    ⇑(oneStep b Δ z (I siteLaw f)) =ᵐ[siteLaw] fun s => (realRow b Δ z g s : ℂ) := by
  have h' : ⇑(I siteLaw f) =ᵐ[siteLaw] fun s => (g s : ℂ) :=
    (I_ae f).trans (h.fun_comp Complex.ofReal)
  filter_upwards [(oneStep_ae b Δ z _).trans (row_congr b Δ z h')] with s hs
  simp only [hs, row, realRow, link_rate, ← Complex.ofReal_mul, integral_complex_ofReal]

theorem step_real (b Δ z : ℝ) : PreservesReal (oneStep b Δ z) := by
  intro f
  apply I_R_of_ae_real
  filter_upwards [cast_row b Δ z f (Filter.EventuallyEq.refl _ _)] with s hs
  rw [hs,Complex.ofReal_im]

theorem realStep_ae (b Δ z : ℝ) (f : RSpace) {g : Triple → ℝ}
    (h : ⇑f =ᵐ[siteLaw] g) :
    ⇑(realStep b Δ z f) =ᵐ[siteLaw] realRow b Δ z g := by
  filter_upwards [R_ae (oneStep b Δ z (I siteLaw f)), cast_row b Δ z f h] with s hs hs'
  exact hs.trans (by rw [hs', Complex.ofReal_re])

theorem step_pos (b Δ z : ℝ) (f : RSpace) (hf : 0 ≤ f) : 0 ≤ realStep b Δ z f := by
  let g (s : Triple) := max (f s) 0
  have he : ⇑f =ᵐ[siteLaw] g := by
    filter_upwards [(Lp.coeFn_nonneg f).mpr hf] with s hs
    exact (max_eq_left hs).symm
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [realStep_ae b Δ z f he] with s hs
  rw [hs]
  exact integral_nonneg (fun q => mul_nonneg (rate_nonneg _ _ _ _ _) (le_max_right _ _))

theorem atom_step (b Δ z : ℝ) (n m : Bool) :
    (realStep b Δ z (deltaPath m)) (base n) = rate b Δ z (base n) (base m) := by
  have he := at_atom (mass_base n) (realStep_ae b Δ z _ (deltaPath_ae m))
  refine he.trans ?_
  have hi : (fun q : Record × Bool => rate b Δ z (base n) (empty,q) * unitPath m (empty,q)) =
      ({(empty,m)} : Set (Record × Bool)).indicator
        (fun q => rate b Δ z (base n) (empty,q)) := by
    funext q
    simp [unitPath,base,indicator]
  change (∫ q : Record × Bool, rate b Δ z (base n) (empty,q) * unitPath m (empty,q) ∂tailLaw) = _
  rw [hi, integral_indicator (measurableSet_singleton _), integral_singleton]
  simp [measureReal_def,mass_tail,base]

theorem loop_lower (b Δ z : ℝ) (n : Bool) :
    Real.exp (if n then z else 0) • deltaPath n ≤ realStep b Δ z (deltaPath n) := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_smul (Real.exp (if n then z else 0)) (deltaPath n),
    deltaPath_ae n, (Lp.coeFn_nonneg _).mpr (step_pos b Δ z _ (deltaPath_pos n))] with s hs he hp
  rw [hs,Pi.smul_apply,he,smul_eq_mul]
  by_cases h : s = base n
  · subst s
    rw [atom_step,base_link]
    simp [unitPath]
  · simpa [unitPath, h] using hp

end XXZ.AnnalsGibbs.Original
