import StringsIX.ReturnIXSimilarity
import AnnalsGibbs.ShiftResult

/-! Sharp angular strip of the last nontrivial pass. Only the
sine exclusions strictly below the complete orbit are needed. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Inversion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Finset Product XXZ.StringsIX.Returns Reorder.Fusion
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 950000

variable {c : Model} {n m : ℕ}

open Product.PassNorm
namespace Gauge
variable {s p k : ℕ} {t y : ℝ}

theorem shifted_sine (hp : p.Coprime s) (ht : (s:ℝ)*t = p*Real.pi)
    (hk : 0 < k) (h : k < s) (hy : |y| < Real.pi / (s:ℝ)) :
    Real.sin (y+k*t) ≠ 0 := by
  intro he
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp he
  have hs : (0:ℝ) < s := by exact_mod_cast (hk.trans h)
  have e : ((j*(s:ℤ) - (k:ℤ)*p : ℤ):ℝ)*Real.pi = y*s := by
    push_cast
    linear_combination (s:ℝ)*hj + (k:ℝ)*ht
  have hlt := (lt_div_iff₀ hs).mp hy
  have hh : |((j*(s:ℤ) - (k:ℤ)*p : ℤ):ℝ)| < 1 := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    rw [one_mul,← abs_of_pos Real.pi_pos,← abs_mul,e,abs_mul,abs_of_pos hs,abs_of_pos Real.pi_pos]
    exact hlt
  have hz : |j*(s:ℤ) - (k:ℤ)*p| < 1 := by exact_mod_cast hh
  have hd : s ∣ k*p := by
    have hj' : (s:ℤ) ∣ (k:ℤ)*p := ⟨j,by rw [mul_comm (s:ℤ)]; have := abs_lt.mp hz; omega⟩
    exact_mod_cast hj'
  exact (Nat.not_dvd_of_pos_of_lt hk h) (hp.symm.dvd_of_dvd_mul_right hd)

def pick (p : ℕ) : Bool := if Even p then true else false

theorem pick_sign (p : ℕ) : parity (pick p) = -((-1:ℝ)^p) := by
  by_cases hp : Even p
  · simp [pick,parity,hp,hp.neg_one_pow]
  · simp [pick,parity,hp,(Nat.not_even_iff_odd.mp hp).neg_one_pow]

theorem admissible (hs : 2 ≤ s) (hp : p.Coprime s)
    (ht : (s:ℝ)*t = p*Real.pi) (hy : |y| < Real.pi / (s:ℝ)) :
    Admissible (s-2+1) (pick p) t y := by
  refine ⟨by omega,?_,fun k hk hk' _ h => shifted_sine hp ht hk (by omega) (h.trans_lt hy)⟩
  intro j hj
  have hn := shifted_sine hp ht (show 0 < j+1 by omega)
    (show j+1 < s by omega) ((show |(0:ℝ)| ≤ |y| by simp).trans_lt hy)
  rw [zero_add,Nat.cast_add,Nat.cast_one] at hn
  have e : (↑(s-2+1-j):ℝ) * t = p*Real.pi - (j+1:ℝ)*t := by
    rw [show s-2+1-j = s-(j+1) by omega,Nat.cast_sub (by omega),sub_mul,ht]
    push_cast; rfl
  rw [e,Real.sin_nat_mul_pi_sub,pick_sign]
  convert sq_pos_of_ne_zero (mul_ne_zero (show (-1:ℝ)^p ≠ 0 by simp) hn) using 1
  ring

#print axioms shifted_sine
#print axioms admissible
end Gauge
end XXZ.StringsIX.Resonance.Model
end
