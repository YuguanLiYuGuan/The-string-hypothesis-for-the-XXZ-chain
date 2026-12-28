import XXZ.PhaseFourPoissonLine
import XXZ.PhaseFourLoss

/-! Step 70, log potential on the real line. Apply the circle mean to
one quotient of linear functions before averaging over the finite spectrum. -/
noncomputable section
open MeasureTheory Filter Set Real
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Poisson

def shift (t : ℝ) := (Complex.I * (1-e t) / (1+e t)).re

lemma norm_e (t : ℝ) : ‖e t‖ = 1 := by simp [e]

lemma shift_coe (t : ℝ) (ht : e t ≠ -1) :
    (shift t : ℂ) = Complex.I * (1-e t) / (1+e t) := by
  have he : (1:ℂ)+e t ≠ 0 := by intro h; exact ht (by linear_combination h)
  have h' : (1:ℂ)+conj (e t) ≠ 0 := by intro h; apply he; simpa using congrArg (starRingEnd ℂ) h
  have hx : e t * conj (e t) = 1 := by rw [Complex.mul_conj',norm_e]; norm_num
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀,map_mul,map_sub,map_one,map_add,map_one,Complex.conj_I]
  field_simp
  linear_combination 2 * hx

def inc (x y : ℝ) (z : ℂ) (t : ℝ) :=
  kernel (x+y*shift t) z - kernel x z
def high (d : ℂ) (y : ℝ) :=
  max ‖d+(y:ℂ)*Complex.I‖ ‖d-(y:ℂ)*Complex.I‖

lemma high_sq (d : ℂ) (y : ℝ) : ‖d‖^2+y^2 ≤ high d y ^2 := by
  have hp := sq_le_sq₀ (norm_nonneg (d+(y:ℂ)*Complex.I))
    (show 0 ≤ high d y from le_max_of_le_left (norm_nonneg _))
  have hm := sq_le_sq₀ (norm_nonneg (d-(y:ℂ)*Complex.I))
    (show 0 ≤ high d y from le_max_of_le_left (norm_nonneg _))
  have ep : ‖d+(y:ℂ)*Complex.I‖^2 ≤ high d y ^2 := hp.mpr (le_max_left ..)
  have em : ‖d-(y:ℂ)*Complex.I‖^2 ≤ high d y ^2 := hm.mpr (le_max_right ..)
  have he : ‖d+(y:ℂ)*Complex.I‖^2+‖d-(y:ℂ)*Complex.I‖^2 = 2*(‖d‖^2+y^2) := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,
      Complex.I_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  linarith

lemma inc_formula {z : ℂ} (hz : z.im ≠ 0) (x y : ℝ) :
    Integrable (inc x y z) arc ∧
    mean (inc x y z) = log (high ((x:ℂ)-z) y) - log ‖(x:ℂ)-z‖ := by
  let d := (x:ℂ)-z
  let A := d+(y:ℂ)*Complex.I
  let B := d-(y:ℂ)*Complex.I
  have hd : ∀ a : ℝ, (a:ℂ)-z ≠ 0 := fun a => sub_ne_zero.mpr fun h =>
    hz (by rw [←h]; simp)
  have hn : A ≠ 0 ∨ B ≠ 0 := by
    by_contra! h
    apply hd x
    change d = 0
    unfold A B at h
    linear_combination (h.1+h.2)/2
  let F := fun t => log ‖A+B*e t‖
  let R := fun t => log ‖e t-(-1)‖
  have heq : inc x y z =ᵐ[arc] (fun t => F t-R t-log ‖d‖) := by
    filter_upwards [e_ae (-1)] with t ht
    have hp := sub_ne_zero.mpr ht
    have hm : A+B*e t = (((x+y*shift t:ℝ):ℂ)-z)*(e t-(-1)) := by
      unfold A B d
      rw [Complex.ofReal_add,Complex.ofReal_mul,shift_coe t ht]
      have : (1:ℂ)+e t ≠ 0 := by intro h;exact ht (by linear_combination h)
      field_simp
      ring
    unfold inc kernel F R d
    rw [hm,←mul_sub,←mul_sub (2:ℂ) (x:ℂ) z,norm_mul,norm_mul,norm_mul,
      log_mul (by norm_num) (norm_ne_zero_iff.mpr (hd _)),
      log_mul (by norm_num) (norm_ne_zero_iff.mpr (hd _)),
      log_mul (norm_ne_zero_iff.mpr (hd _)) (norm_ne_zero_iff.mpr hp)]
    ring
  obtain ⟨hf,hf'⟩ := line A B hn
  obtain ⟨hr,hr'⟩ := chord (-1)
  refine ⟨((hf.sub hr).sub (integrable_const _)).congr heq.symm,?_⟩
  have hm : mean (inc x y z) = mean (fun t => F t-R t-log ‖d‖) :=
    congrArg ((2*π)⁻¹ * ·) (integral_congr_ae heq)
  have hh : mean R = 0 := by simpa [R] using hr'
  rw [hm,mean_sub (f:=fun t => F t-R t) (g:=fun _ => log ‖d‖) (hf.sub hr)
    (integrable_const _),mean_const,mean_sub (f:=F) (g:=R) hf hr,hh,sub_zero]
  exact congrArg (· - log ‖d‖) hf'

lemma inc_disk {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hy : 0 < y) :
    (if ‖(x:ℂ)-z‖ < y then log 2 / 2 else 0) ≤ mean (inc x y z) := by
  rw [(inc_formula hz x y).2]
  have hd : 0 < ‖(x:ℂ)-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hz (by rw [←h]; simp))
  have hm := high_sq ((x:ℂ)-z) y
  have hu : 0 ≤ high ((x:ℂ)-z) y := le_max_of_le_left (norm_nonneg _)
  have hl : ‖(x:ℂ)-z‖ ≤ high ((x:ℂ)-z) y := by nlinarith
  split_ifs with h
  · have hlog := log_le_log (show 0 < 2*‖(x:ℂ)-z‖^2 by positivity)
      (show 2*‖(x:ℂ)-z‖^2 ≤ high ((x:ℂ)-z) y^2 by nlinarith)
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow] at hlog
    norm_num at hlog
    linarith
  · exact sub_nonneg.mpr (log_le_log hd hl)

end XXZ.Step70.Poisson

