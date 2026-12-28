import StringsIX.TieHopf
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! §6.1. Passing through max/min at equality introduces the absolute
derivative of the difference. The two summands need not be smooth. -/
noncomputable section
namespace XXZ.StringsIX.Tie
open Filter
open scoped Topology
variable {z : ℂ} {A B C D : ℂ → ℝ} {a b c d : ℝ}
set_option maxHeartbeats 650000

@[simp] theorem step_zero (z : ℂ) : step z 0 = z := by simp [step]

theorem Jump.add (h : Jump A z a) (k : Jump B z b) :
    Jump (fun w => A w + B w) z (a+b) := by
  apply (Tendsto.add h k).congr
  intro t
  ring

theorem Jump.sub (h : Jump A z a) (k : Jump B z b) :
    Jump (fun w => A w - B w) z (a-b) := by
  apply (Tendsto.sub h k).congr
  intro t
  ring

theorem Jump.half (h : Jump A z a) :
    Jump (fun w => A w/2) z (a/2) := by
  apply (Tendsto.div_const h (2:ℝ)).congr
  intro t
  ring

theorem abs_upper {f : ℝ → ℝ} (hf : HasDerivAt f d 0) (h : f 0 = 0) :
    Tendsto (fun t => |f t| / t) (𝓝[>] 0) (𝓝 |d|) := by
  apply hf.tendsto_slope_zero_right.abs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  simp only [smul_eq_mul,zero_add,h,sub_zero,abs_mul,abs_inv,abs_of_pos hp,div_eq_inv_mul]

theorem abs_jump (hd : HasDerivAt (fun t => C (step z t)) d 0) (h : C z = 0) :
    Jump (fun w => |C w|) z (2*|d|) := by
  have hh : HasDerivAt (fun t => C (step z (-t))) (-d) 0 := by
    have he : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id' _).neg
    simpa [Function.comp_def] using (show HasDerivAt (fun t => C (step z t)) d (-(0:ℝ))
      by simpa using hd).comp (0:ℝ) he
  have hu := abs_upper hd (by simpa using h)
  have hl := abs_upper hh (by simpa using h)
  rw [abs_neg] at hl
  rw [two_mul]
  apply (hu.add hl).congr
  intro t
  simp [h,add_div]

theorem min_formula (a b : ℝ) : min a b = (a+b-|a-b|)/2 := by
  rcases le_total a b with h|h
  · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem max_formula (a b : ℝ) : max a b = (a+b+|a-b|)/2 := by
  rcases le_total a b with h|h
  · rw [max_eq_right h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
  · rw [max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]; ring

theorem min_jump (hs : Jump (fun w => A w+B w) z a)
    (hd : HasDerivAt (fun t => A (step z t)-B (step z t)) d 0) (h : A z = B z) :
    Jump (fun w => min (A w) (B w)) z ((a-2*|d|)/2) := by
  simp_rw [min_formula]
  exact (hs.sub (abs_jump (C:=fun w => A w-B w) hd (sub_eq_zero.mpr h))).half

theorem max_jump (hs : Jump (fun w => A w+B w) z a)
    (hd : HasDerivAt (fun t => A (step z t)-B (step z t)) d 0) (h : A z = B z) :
    Jump (fun w => max (A w) (B w)) z ((a+2*|d|)/2) := by
  simp_rw [max_formula]
  exact (hs.add (abs_jump (C:=fun w => A w-B w) hd (sub_eq_zero.mpr h))).half

#print axioms abs_jump
#print axioms min_jump
#print axioms max_jump
end XXZ.StringsIX.Tie
end
