import XXZ.PhaseFourGAngleKernel

/-! Step 68 §5 and Step 70 (1), (12). Positivity is obtained directly
from strict concavity of sine, also for irrational angles. -/
noncomputable section
open Set Real MeasureTheory
namespace XXZ.Step70.Angles

def stringDensity (u v : ℕ) (A B x : ℝ) :=
  2 * (v:ℝ) / ((u:ℝ)+v) *
    (densityKernel A x / u - densityKernel (A-2*B) x / ((u:ℝ)+2*v))

def stringMass (u v : ℕ) : ℝ :=
  4 * (v:ℝ) / ((u:ℝ)*((u:ℝ)+v)*((u:ℝ)+2*v))

def remainingMass (u v : ℕ) : ℝ := 4 / ((u:ℝ)+v)

private theorem chord_lt {x y : ℝ} (hx : 0 < x) (hxy : x < y) (hy : y ≤ π) :
    x/y * sin y < sin x := by
  have hy' := hx.trans hxy
  have ht := div_pos hx hy'
  have ht' := (div_lt_one hy').mpr hxy
  have h := strictConcaveOn_sin_Icc.2 ⟨le_rfl,pi_pos.le⟩ ⟨hy'.le,hy⟩ hy'.ne
    (sub_pos.mpr ht') ht (sub_add_cancel 1 _)
  simpa only [smul_eq_mul,mul_zero,zero_add,sin_zero,div_mul_cancel₀ _ hy'.ne'] using h

variable {u v : ℕ} {A B : ℝ}

private theorem angle_bound (hA : A < 1) (hB : 0 < B) (h : B < A) :
    |A-2*B| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩

private theorem sine_weight_lt (hu : 0 < u) (hv : 0 < v)
    (hA : A < 1) (hB : 0 < B) (h : 0 < A-2*B) (hi : u*B+v*A = 1) :
    sin (π*(A-2*B))/((u:ℝ)+2*v) < sin (π*A)/(u:ℝ) := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 1 ≤ (v:ℝ) := by exact_mod_cast hv
  have h0 := mul_lt_of_lt_one_right pi_pos hA
  have h1 := mul_lt_mul_of_pos_left (show A-2*B < A by linarith) pi_pos
  have h2 := mul_pos pi_pos h
  have hC := chord_lt (show 0 < π-π*A by linarith)
    (show π-π*A < π-π*(A-2*B) by linarith) (by linarith)
  rw [sin_pi_sub,sin_pi_sub] at hC
  have he : (u:ℝ) / ((u:ℝ)+2*v) ≤ (π-π*A)/(π-π*(A-2*B)) := by
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    linear_combination 2*π * hi + 2*π * hv'
  have hs := sin_pos_of_pos_of_lt_pi h2 (h1.trans h0)
  have ht := (mul_le_mul_of_nonneg_right he hs.le).trans_lt hC
  rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)] at ht
  rw [div_lt_div_iff₀ (by positivity) hu']
  linarith

theorem stringDensity_pos (hu : 0 < u) (hv : 0 < v)
    (hA : A < 1) (hB : 0 < B) (h : B < A) (hi : u*B+v*A = 1) (x : ℝ) :
    0 < stringDensity u v A B x := by
  have ha := hB.trans h
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  unfold stringDensity
  refine mul_pos (by positivity) (sub_pos.mpr ?_)
  rcases lt_trichotomy (A-2*B) 0 with hc | hc | hc
  · have ht := densityKernel_pos (A := -(A-2*B)) ⟨neg_pos.mpr hc,by linarith⟩ x
    rw [densityKernel_neg,neg_pos] at ht
    exact (div_neg_of_neg_of_pos ht (by positivity)).trans
      (div_pos (densityKernel_pos ⟨ha,hA⟩ x) hu')
  · rw [hc,show densityKernel 0 x = 0 by simp [densityKernel],zero_div]
    exact div_pos (densityKernel_pos ⟨ha,hA⟩ x) hu'
  · have hd := densityKernel_denom (show |A| < 1 by rwa [abs_of_pos ha]) x
    have he := cos_lt_cos_of_nonneg_of_le_pi (mul_pos pi_pos hc).le
      (mul_lt_of_lt_one_right pi_pos hA).le (mul_lt_mul_of_pos_left (by linarith) pi_pos)
    have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos ha) (mul_lt_of_lt_one_right pi_pos hA)
    rw [densityKernel,densityKernel,div_right_comm,div_right_comm (sin (π*A))]
    exact div_lt_div₀ (sine_weight_lt hu hv hA hB hc hi)
      (mul_le_mul_of_nonneg_left (add_le_add_right he.le _) (by positivity)) (by positivity)
      (by positivity)

theorem stringDensity_integrable (u v : ℕ) (hA : A < 1) (hB : 0 < B) (h : B < A) :
    Integrable (stringDensity u v A B) := by
  have ha := densityKernel_integrable (show |A| < 1 by rwa [abs_of_pos (hB.trans h)])
  have hc := densityKernel_integrable (angle_bound hA hB h)
  exact ((ha.div_const _).sub (hc.div_const _)).const_mul _

theorem stringDensity_integral (hu : 0 < u) (hv : 0 < v)
    (hA : A < 1) (hB : 0 < B) (h : B < A) (hi : u*B+v*A = 1) :
    (∫ x, stringDensity u v A B x) = stringMass u v := by
  have ha : |A| < 1 := by rwa [abs_of_pos (hB.trans h)]
  have hc := angle_bound hA hB h
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  rw [stringMass]
  unfold stringDensity
  rw [integral_const_mul,integral_sub ((densityKernel_integrable ha).div_const _)
    ((densityKernel_integrable hc).div_const _),integral_div,integral_div,
    densityKernel_integral ha,densityKernel_integral hc]
  field_simp
  linear_combination 4 * hi

theorem stringMass_cancel (hu : 0 < u) (hv : 0 < v) :
    (u:ℝ)*stringMass u v = remainingMass u v - remainingMass (u+v) v := by
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  have hv' : 0 < (v:ℝ) := by exact_mod_cast hv
  rw [stringMass,remainingMass,remainingMass,Nat.cast_add,show (u:ℝ)+v+v = u+2*(v:ℝ) by ring]
  field_simp
  ring

theorem remainingMass_swap (u v : ℕ) : remainingMass u v = remainingMass v u := by
  unfold remainingMass
  rw [add_comm]

end XXZ.Step70.Angles
