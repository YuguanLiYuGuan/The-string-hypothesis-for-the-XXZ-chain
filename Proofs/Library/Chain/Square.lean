import Iterate
import One

/-! The square of the bounded operator in the paper is the two-step kernel. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original

theorem oneStep_square (b Δ w : ℂ) : oneStep b Δ w ^ 2 = twoStep b Δ w := by
  apply ContinuousLinearMap.ext
  intro F
  rw [pow_two, mul_apply_eq_comp]
  apply Lp.ext
  refine ((oneStep_ae _ _ _ _).trans (row_congr b Δ w (oneStep_ae b Δ w F))).trans ?_
  refine Filter.EventuallyEq.trans ?_ (twoStep_ae b Δ w F).symm
  exact Filter.Eventually.of_forall fun s => (twoStep_integral b Δ w F s).symm

theorem compact_oneStep_sq (b Δ w : ℂ) : IsCompactOperator (oneStep b Δ w ^ 2 : H →L[ℂ] H) := by
  rw [oneStep_square]
  exact compact_twoStep b Δ w

def tripleOf (s : Site) : Triple := (s.left,s.right,s.occ)
theorem atTime_path (s : Triple) (u : ℝ) :
    (atTime s u : ℝ) = path s.1 s.2.1 s.2.2 u := by
  simp only [atTime,path,Int.cast_sub,Int.cast_add]
  split <;> simp

theorem integrand_eq (b Δ w : ℂ) (F : Triple → ℂ) (s : Site) (l : Bool) (D : Record) :
    integrand b Δ w (F ∘ tripleOf) s l D =
      link b Δ w (tripleOf s) (s.right,D,l) * F (s.right,D,l) := by
  have hs : legal (tripleOf s) := s.ok
  simp only [integrand,link,hs, true_and, interaction, atTime_path]
  by_cases h : admissible s.right D l
  · simp [legal,h,tripleOf]
  · simp [legal,h]

theorem row_transfer (b Δ w : ℂ) (F : H) (s : Site)
    (hf : Integrable (fun q : Record × Bool =>
      link b Δ w (tripleOf s) (s.right,q) * F (s.right,q)) tailLaw) :
    row b Δ w F (tripleOf s) = transfer pathMeasure b Δ w (F ∘ tripleOf) s := by
  unfold row transfer
  simp_rw [integrand_eq]
  exact (integral_prod_symm _ hf).trans (by rw [integral_count, Fintype.sum_bool, add_comm])

end XXZ.AnnalsGibbs.Original

