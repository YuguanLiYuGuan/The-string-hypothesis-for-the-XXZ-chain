import XXZ.PhaseFourPoissonKernel
/-! An elementary two-scale bound for the second difference of a
logarithmic potential. No differentiation under a singular integral. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Topology Classical
namespace XXZ.Step70.Poisson

def curvature (x h : ℝ) (z : ℂ) := kernel (x+h) z + kernel (x-h) z - 2*kernel x z
def price (a y : ℝ) := log (a^2+y^2) - log (a^2)

lemma curvature_le {x h : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    curvature x h z ≤ price ‖(x:ℂ)-z‖ h := by
  have hn (x : ℝ) : 0 < ‖(x:ℂ)-z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hz (by rw [←e];simp))
  have hk (x : ℝ) : kernel x z = log 2 + log ‖(x:ℂ)-z‖ := by
    rw [kernel,←mul_sub,norm_mul,Complex.norm_ofNat,log_mul (by norm_num) (hn _).ne']
  have hb : ‖((↑(x+h):ℂ)-z)‖*‖((↑(x-h):ℂ)-z)‖ ≤ ‖(x:ℂ)-z‖^2+h^2 := by
    rw [←norm_mul,show ((↑(x+h):ℂ)-z)*((↑(x-h):ℂ)-z) = ((x:ℂ)-z)^2-(h:ℂ)^2 by
      push_cast; ring]
    exact (norm_sub_le _ _).trans_eq (by simp [norm_pow,Real.norm_eq_abs,sq_abs])
  have hv := log_le_log (mul_pos (hn _) (hn _)) hb
  rw [log_mul (hn _).ne' (hn _).ne'] at hv
  rw [curvature,hk,hk,hk,price,log_pow]
  push_cast at hv ⊢
  linarith

lemma pay {x y : ℝ} {z : ℂ} (hz : z.im ≠ 0) :
    price ‖(x:ℂ)-z‖ y ≤ 2*mean (inc x y z) := by
  have hn : 0 < ‖(x:ℂ)-z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hz (by rw [←e];simp))
  rw [(inc_formula hz x y).2,price,log_pow]
  have he := log_le_log (show 0 < ‖(x:ℂ)-z‖^2+y^2 by positivity) (high_sq ((x:ℂ)-z) y)
  rw [log_pow] at he
  push_cast at *
  linarith

lemma price_nonneg {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ price a y :=
  sub_nonneg.mpr (log_le_log (by positivity) (le_add_of_nonneg_right (sq_nonneg _)))

lemma near_price {a t h : ℝ} (ha : 0 < a) (ht : 0 < t) (hth : t ≤ h) :
    price a h ≤ price a t + 2*(log h-log t) := by
  have hh := ht.trans_le hth
  have hm : (a^2+h^2)*t^2 ≤ (a^2+t^2)*h^2 := by
    nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hth 2) (sq_nonneg a)]
  have hv := log_le_log (by positivity) hm
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow] at hv
  push_cast at hv
  unfold price
  linarith

lemma far_price {a r : ℝ} (ha : 0 < a) (hr : 0 < r) (hra : r ≤ a) (h : ℝ) :
    price a h ≤ 2*(h/r)^2*price a r := by
  have hr' : r^2 ≤ a^2 := pow_le_pow_left₀ hr.le hra 2
  have hu : price a h ≤ h^2/a^2 := by
    rw [price,←log_div (by positivity) (by positivity)]
    apply (log_le_sub_one_of_pos (by positivity)).trans
    field_simp
    linarith
  have hd : r^2/a^2 ≤ 2*price a r := by
    rw [price,←log_div (by positivity) (by positivity)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (one_sub_inv_le_log_of_pos (show 0 < (a^2+r^2)/a^2 by positivity)) (by norm_num))
    rw [inv_div]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg r)]
  refine hu.trans ?_
  calc h^2/a^2 = (h/r)^2*(r^2/a^2) := by field_simp
       _ ≤ (h/r)^2*(2*price a r) := by gcongr
       _ = _ := by ring

lemma two_scales {x h r t : ℝ} {z : ℂ} (hz : z.im ≠ 0)
    (ht : 0 < t) (hth : t ≤ h) (hr : 0 < r) :
    curvature x h z ≤ 2*mean (inc x t z) + 4*(h/r)^2*mean (inc x r z) +
      2*(log h-log t) * (if z ∈ ball (x:ℂ) r then 1 else 0) := by
  have hn : 0 < ‖(x:ℂ)-z‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr fun e => hz (by rw [←e];simp))
  have h1 := pay (x:=x) (y:=t) hz
  have h2 := pay (x:=x) (y:=r) hz
  refine (curvature_le hz).trans ?_
  rw [mem_ball,dist_eq_norm,norm_sub_rev z]
  split_ifs with he
  · have hm : 0 ≤ mean (inc x r z) := by linarith [price_nonneg hn r]
    linarith only [near_price hn ht hth,h1,mul_nonneg (sq_nonneg (h/r)) hm]
  · have hm := (far_price hn hr (le_of_not_gt he) h).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    linarith only [hm,h1,price_nonneg hn t]

end XXZ.Step70.Poisson
