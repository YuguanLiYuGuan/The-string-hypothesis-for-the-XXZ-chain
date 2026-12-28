import XXZ.PhaseThreeJacProduct
import XXZ.PhaseThreeJacSeparateCounts
import XXZ.PhaseThreeUnitProjection

/-! Step 61, count §6. Exact signed order for the product of the Jacobians
over the entire fibre. Both the site polynomial and the punctured neighbourhood
are allowed to depend on the primitive angle. The neighbourhood can depend
on the site. The homogeneous site is not asserted to lie in this open set. -/
noncomputable section
open Complex Filter Finset
open scoped Topology Classical
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m d : ℕ}

def coeffMap (n : ℕ) (X : ℂ) (x : Values n 0) : Values n 0 :=
  fun i => MvPolynomial.eval x (atSite (X/2) n 0 i)

def multiplyJ (y : Limit.Point n) (F : Values n 0 → Values n 0) : ℂ :=
  let A := {x // F x = Limit.segment n n 0 y}
  if h : Finite A then
    letI := Fintype.ofFinite A
    ∏ u : A, LinearMap.det (fderiv ℂ F u.val).toLinearMap
  else 0

def productX (y : Limit.Point n) (X : ℂ) := multiplyJ y (coeffMap n X)

theorem productX_comp (y : Limit.Point n) :
    productX y ∘ (fun z : ℂ => 2*cosh z) = product y := by
  funext z
  have he : coeffMap n (2*cosh z) = original n z := by
    unfold coeffMap original
    rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  change multiplyJ y _ = _
  rw [he]
  rfl

theorem exact_order (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, MvPolynomial.eval y p ≠ 0 →
      UnitCount.Counts m d y ∧
      MeromorphicAt (productX y) (2*cosh (angle d m)) ∧
      meromorphicOrderAt (productX y) (2*cosh (angle d m)) =
        (PhaseThreeCount.orderSum n m : WithTop ℤ) := by
  obtain ⟨p,hp,hc⟩ := UnitCount.general_count n hm hd
  obtain ⟨q,hq,hf⟩ := original_count_generic n hm hd
  refine ⟨p*q,mul_ne_zero hp hq,fun y hy => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hy
  have h := hc y hy.1
  have ho := product_order hm hd h (hf y hy.2)
    (fun hb hb' hn => separate_counts hm hd h hb hb' hn)
  have ht : AnalyticAt ℂ (fun z : ℂ => 2*cosh z) (angle d m) := by fun_prop
  have ht' : deriv (fun z : ℂ => 2*cosh z) (angle d m) ≠ 0 := by
    rw [((Complex.hasDerivAt_cosh (angle d m)).const_mul (2:ℂ)).deriv]
    exact mul_ne_zero (by norm_num) (by
      simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm)
  refine ⟨h,?_,?_⟩
  · rw [← meromorphicAt_comp_iff_of_deriv_ne_zero ht ht',productX_comp]
    exact ho.1
  · rw [← meromorphicOrderAt_comp_of_deriv_ne_zero ht ht',productX_comp]
    exact ho.2

end XXZ.Step61.Chart.Jac

