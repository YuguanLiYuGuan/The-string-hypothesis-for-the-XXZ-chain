import XXZ.PhaseFourDetSeries
import XXZ.PhaseFourDetFormula
import XXZ.PhaseFourDetColumns

/-! Step 65 (1) and (2). The two congruences on an actual line follow
from the scalar Baxter equation and the homogeneous polynomial identity.
We cancel Q(x₊) only in the integral domain of series. -/
noncomputable section
open Complex PowerSeries
namespace XXZ.Step65.Det.Ray
open Step37 Step37.FcWronskian
variable {η : ℝ} {n : ℕ} {x : Index n → ℂ} {e : ℕ → ℂ}

theorem z_ne (hη : 0 < η) : cosh (η:ℂ)^2 ≠ 1 := by
  apply sub_ne_zero.mp
  change nu (cosh η) ≠ 0
  rw [cosh_nu]
  exact pow_ne_zero _ (sn hη)

theorem repr_p (hη : 0 < η) (x : Index n → ℂ) :
    Represents (w η) (fun u => p x η u.val) (P (cosh η) x) :=
  (repr_plus hη).polynomial (Q n x)

theorem repr_pm (hη : 0 < η) (x : Index n → ℂ) :
    Represents (w η) (fun u => pm x η u.val) (Odd.flip (P (cosh η) x)) := by
  rw [flip_P]
  exact (repr_minus hη).polynomial (Q n x)

theorem repr_r (hη : 0 < η) (x : Index n → ℂ) :
    Represents (w η) (fun u => r x η u.val) (R (cosh η) x) :=
  ((repr_plus hη).polynomial (T n x)).add ((repr_m hη).mul (repr_p hη x))

theorem repr_rm (hη : 0 < η) (x : Index n → ℂ) :
    Represents (w η) (fun u => rm x η u.val) (Odd.flip (R (cosh η) x)) := by
  rw [flip_R]
  exact ((repr_minus hη).polynomial (T n x)).sub
    ((repr_m hη).mul ((repr_minus hη).polynomial (Q n x)))

theorem t_divides (z : ℂ) (k : ℕ) : X^k ∣ tSeries z ^ k := by
  rw [tSeries,Series.t,map_mul,map_X]
  exact pow_dvd_pow_of_dvd (dvd_mul_right _ _) _

theorem exchange (hη : 0 < η) (hx : site n (cosh η) x = Polynomial.X^(2*n))
    (ht : TQ x η e) : Exchange (cosh η) x (Series.eigenRow n (2*cosh η) e) := by
  let k := 2*(2*n)+1
  have hp := repr_p hη x
  have hr := repr_r hη x
  have hA := repr_row hη n e
  have hkk := (repr_t hη).pow k
  have hu := (repr_far hη).polynomial (Q n x)
  have hi := infinite hη
  have hd := t_divides (cosh η) k
  constructor
  · have h := (hA.mul hp).eq
      ((repr_pm hη x).add ((hkk.mul (repr_E hη)).mul hu)) hi ht
    rw [h,sub_add_cancel_left]
    exact dvd_neg.mpr (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _)
  · have hb := (repr_E hη).mul (((repr_far hη).polynomial (T n x)).add
      ((repr_m hη).mul hu))
    have hc := ((Represents.const _ 2).mul (repr_Eμ hη)).mul hu
    have h := (hp.mul ((repr_rm hη x).sub (hA.mul hr))).eq
      ((((Represents.const _ (-1)).mul hkk).mul hp).mul (hb.add hc))
      hi (fun u => by simpa only [neg_one_mul,k,rr,pp] using second hη hx ht u)
    rw [mul_comm _ (P (cosh η) x),mul_assoc (P (cosh η) x)] at h
    rw [mul_left_cancel₀ (P_ne (z_ne hη) hx) h]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _

end XXZ.Step65.Det.Ray
