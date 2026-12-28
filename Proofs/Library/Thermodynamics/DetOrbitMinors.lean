import XXZ.PhaseFourDetOrbitInterpolation
import XXZ.PhaseFourDetOrbitWedge

/-! Step 65 orbit §2. Interpolate one variable at a time in the
alternating bilinear form. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {s m N : ℕ} {v : Fin s → ℂ} {P L R G : ℂ[X]}
    {r g : Rows s} {B : ℝ} {z : ℂ}

theorem local_cross (a b u : ℂ) (p q : Fin s → ℂ) :
    (localPoly fun i => a*q i-b*p i).eval u =
      a*(localPoly q).eval u - b*(localPoly p).eval u := by
  simp only [localPoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,
    Finset.mul_sum,←Finset.sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem sample_two (hr : Expanded L R r m) (hg : Expanded L G g N) (h : Samples v)
    (hv : ∀ i, L.eval (v i) = z) (hB : 0 ≤ B)
    (he : ∀ i j, ‖R.eval (v i)*G.eval (v j)-G.eval (v i)*R.eval (v j)‖ ≤ B)
    (i j : Fin s) : ‖(minor r g i j).eval z‖ ≤ interpolationCost s * (interpolationCost s * B) := by
  rw [minor,eval_sub,eval_mul,eval_mul]
  apply h.coeff (mul_nonneg (interpolationCost_nonneg _) hB)
    (u:=fun t => (r i).eval z*(g t).eval z - (g i).eval z*(r t).eval z) _ j
  intro k
  rw [local_cross,hg.local_eval (hv k),hr.local_eval (hv k),mul_comm ((r i).eval z),
    mul_comm ((g i).eval z)]
  apply h.coeff hB (u:=fun t => G.eval (v k)*(r t).eval z - R.eval (v k)*(g t).eval z) _ i
  intro l
  rw [local_cross,hr.local_eval (hv l),hg.local_eval (hv l),mul_comm (G.eval (v k)),
    mul_comm (R.eval (v k))]
  exact he l k

theorem samples_close (hr : Expanded L R r m) (hg : Expanded L G g N)
    (h : Samples v) (hv : ∀ i, L.eval (v i) = z)
    {U T : ℝ} (hU : 0 ≤ U) (hT : 0 ≤ T)
    (hc : ∀ i, ‖R.eval (v i)‖ ≤ U)
    (hd : ∀ i j, ‖G.eval (v j)/R.eval (v j) - G.eval (v i)/R.eval (v i)‖ ≤ T)
    (hn : ∀ i, R.eval (v i) ≠ 0) (i j : Fin s) :
    ‖(minor r g i j).eval z‖ ≤ interpolationCost s * (interpolationCost s * (U*U*T)) := by
  apply sample_two hr hg h hv (by positivity) _ i j
  intro k l
  have he : R.eval (v k)*G.eval (v l)-G.eval (v k)*R.eval (v l) =
      R.eval (v k)*R.eval (v l)*(G.eval (v l)/R.eval (v l)-G.eval (v k)/R.eval (v k)) := by
    field_simp [hn]
  rw [he,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul (hc _) (hc _) (norm_nonneg _) hU) (hd _ _)
    (norm_nonneg _) (mul_nonneg hU hU)

end XXZ.Step65.Orbits.Annulus
