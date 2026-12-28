import XXZ.PhaseFourMinorBounds
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Steps 68 §4.2 and 70 §4.1. For a logarithmic derivative of a
scattering factor, a finite geometric sum replaces a Taylor expansion.
The coefficients are scaled before separating the two variables. -/
noncomputable section
open Finset Matrix
namespace XXZ.Step70.Volume.Series

lemma fraction (x y c : ℂ) {d : ℝ} (hd : 0 < d) (hx : ‖x-c‖ ≤ d)
    (hy : 2*d ≤ ‖y-c‖) :
    d ≤ ‖y-x‖ ∧ ‖(x-c)/d‖ ≤ 1 ∧ ‖(d:ℂ)/(y-c)‖ ≤ 1/2 ∧
    ‖(x-c)/(y-c)‖ ≤ 1/2 := by
  have hm : 0 < ‖y-c‖ := by linarith
  rw [norm_div,norm_div,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd,
    div_le_iff₀ hd,div_le_iff₀ hm,div_le_iff₀ hm]
  refine ⟨?_,by linarith,by linarith,by linarith⟩
  have hh := norm_add_le (y-x) (x-c)
  rw [sub_add_sub_cancel] at hh
  linarith

lemma exact_sum {x y c : ℂ} {d : ℝ} (hd : 0 < d) (hx : ‖x-c‖ ≤ d)
    (hy : 2*d ≤ ‖y-c‖) (k : ℕ) (a : ℂ) :
    a/(y-x) - (∑ i : Fin k, ((x-c)/d)^i.val * ((d/(y-c))^i.val * (a/(y-c)))) =
      ((x-c)/(y-c))^k * (a/(y-x)) := by
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hxy : y-x ≠ 0 := norm_pos_iff.mp (hd.trans_le (fraction x y c hd hx hy).1)
  have hyc : y-c ≠ 0 := norm_pos_iff.mp ((show 0 < 2*d by positivity).trans_le hy)
  have he : (∑ i : Fin k, ((x-c)/d)^i.val * ((d/(y-c))^i.val * (a/(y-c)))) =
      (∑ i ∈ range k, ((x-c)/(y-c))^i)*(a/(y-c)) := by
    rw [sum_mul,←Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro i _
    rw [←mul_assoc,←mul_pow,div_mul_div_cancel₀ hd']
  rw [he,← sub_add_cancel (((x-c)/(y-c))^k) 1,←geom_sum_mul]
  field_simp
  ring

lemma error {x y c : ℂ} {d : ℝ} (hd : 0 < d) (hx : ‖x-c‖ ≤ d)
    (hy : 2*d ≤ ‖y-c‖) (k : ℕ) (a : ℂ) :
    ‖a/(y-x) - (∑ i : Fin k, ((x-c)/d)^i.val * ((d/(y-c))^i.val * (a/(y-c))))‖ ≤
      (1/2:ℝ)^k * (‖a‖/d) := by
  rw [exact_sum hd hx hy,norm_mul,norm_pow,norm_div a]
  obtain ⟨h₁,_,_,h₂⟩ := fraction x y c hd hx hy
  gcongr

end XXZ.Step70.Volume.Series
end

