import XXZ.PhaseFourDifference
import XXZ.PhaseFourJumpSecond
import XXZ.PhaseFourPoissonFinite

/-! The second difference is controlled using the two Poisson averages
and the exact mass of the ball. The estimates here are for finite n. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Topology Classical
namespace XXZ.Step70.Poisson
open Arithmetic

def ks (s : Multiset ℂ) (x : ℝ) := (s.map fun z => kernel x (z/2)).sum

lemma sum_estimate (s : Multiset ℂ) (hne : ∀ z ∈ s, z.im ≠ 0)
    (x : ℝ) {h r t : ℝ} (ht : 0 < t) (hth : t ≤ h) (hr : 0 < r) :
    second (ks s) x h ≤ 2*mean (incSum x t s) + 4*(h/r)^2*mean (incSum x r s) +
      2*(log h-log t)*(s.map (fun z => if z/2 ∈ ball (x:ℂ) r then (1:ℝ) else 0)).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty =>
    simp [second,ks,incSum,mean]
  | cons z s ih =>
    have hz : (z/2).im ≠ 0 := by
      simpa using div_ne_zero (hne z (Multiset.mem_cons_self ..)) (by norm_num : (2:ℝ) ≠ 0)
    have hs : ∀ w ∈ s, w.im ≠ 0 := fun w hw => hne w (Multiset.mem_cons_of_mem hw)
    have eq (y : ℝ) (hy : 0 < y) : mean (incSum x y (z ::ₘ s)) =
        mean (inc x y (z/2)) + mean (incSum x y s) := by
      rw [show incSum x y (z ::ₘ s) = (fun t => inc x y (z/2) t + incSum x y s t) by
        funext t; simp only [incSum,Multiset.map_cons,Multiset.sum_cons],
        mean_add (inc_formula hz x y).1 (bound_sum s hs x hy).1]
    have hv := two_scales (x:=x) hz ht hth hr
    have hu := ih hs
    rw [eq t ht,eq r hr,Multiset.map_cons,Multiset.sum_cons]
    simp only [second,ks,Multiset.map_cons,Multiset.sum_cons,curvature] at hv hu ⊢
    linarith only [hu,hv]

theorem finite_estimate (k : ℕ) (x : ℝ) {h r t : ℝ}
    (ht : 0 < t) (hth : t ≤ h) (hr : 0 < r) :
    second (V (k+2)) x h ≤ 2*mean (diff (k+2) x t) + 4*(h/r)^2*mean (diff (k+2) x r) +
      2*(log h-log t)*(jointLaw k : Measure ℂ).real (ball (x:ℂ) r) := by
  let P := xxzPoly (k+2)
  let s := (polyC P).roots
  let m := (P.natDegree:ℝ)
  have hd : 0 < P.natDegree := xxzPoly_pos (by omega)
  have hm : 0 < m := by unfold m; exact_mod_cast hd
  have hP : P ≠ 0 := fun e => by simp [e] at hd
  have hv (x : ℝ) : V (k+2) x = ks s x / m :=
    potential_eq hP (xxzPoly_noReal _) x
  have hdiff (y : ℝ) : mean (diff (k+2) x y) = m⁻¹ * mean (incSum x y s) := by
    rw [show diff (k+2) x y = (fun u => m⁻¹ * incSum x y s u) by
      funext u
      rw [diff,hv,hv,ks,ks,←sub_div,←Multiset.sum_map_sub,div_eq_inv_mul]
      rfl,mean_smul]
  rw [hdiff,hdiff,Near.jointLaw_real k measurableSet_ball,second,hv,hv,hv]
  have hi := div_le_div_of_nonneg_right (sum_estimate s (xxzPoly_noReal _) x ht hth hr) hm.le
  unfold second at hi
  change ks s (x+h) / m + ks s (x-h) / m - 2 * (ks s x / m) ≤
    2*(m⁻¹ * mean (incSum x t s)) + 4*(h/r)^2*(m⁻¹ * mean (incSum x r s)) +
      2*(log h-log t)*((s.map (fun z => if z/2 ∈ ball (x:ℂ) r then (1:ℝ) else 0)).sum / m)
  simp only [div_eq_mul_inv] at hi ⊢
  linarith only [hi]

end XXZ.Step70.Poisson
