import StringsIX.TrIXHalf
import StringsIX.TrIXDiv

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

/-- The functions Z and A are normalized on the real slice at the centre.
The determinant only has to be estimated there and in a crude bound on the
unit disc. -/
structure Fast (Z A : ℕ → ℂ → ℂ) (d B : ℝ) : Prop where
  pos : 0 < B
  smooth : ∀ n, Differentiable ℂ (delta Z A n)
  disk : ∀ n w, ‖w‖ ≤ 1 → ‖delta Z A n w‖ ≤ B * Real.exp (3*d*n)
  axis : ∀ n (x : ℝ), |x| ≤ 1 → ‖delta Z A n x‖ ≤ B * Real.exp (-9*d*n)

theorem Fast.spread (h : Fast Z A d B) (hd : 0 < d) (ht : ‖t‖ ≤ 1/16) (n : ℕ) :
    ‖delta Z A n t‖ ≤ B * (Real.exp (-4*d) * Real.exp (-d)^2)^n := by
  let f := fun z => delta Z A n z / B
  have scale (z : ℂ) (w : ℝ) : ‖f z‖ ≤ w ↔ ‖delta Z A n z‖ ≤ B*w := by
    unfold f
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos h.pos,
      div_le_iff₀ h.pos,mul_comm w]
  have hf (z : ℂ) (hz : ‖z‖ ≤ 1) : ‖f z‖ ≤ Real.exp (3*d*n) :=
    (scale _ _).mpr (h.disk n z hz)
  have hg (x : ℝ) (hx : |x| ≤ 1) : ‖f x‖ ≤ Real.exp (-3*(3*d*n)) := by
    rw [scale,show -3*(3*d*n) = -9*d*n by ring]
    exact h.axis n x hx
  rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul,
    show (n:ℝ)*(-4*d + (2:ℕ)*(-d)) = -2*(3*d*n) by push_cast;ring]
  exact (scale _ _).mp (half_estimate (by positivity) ((h.smooth n).div_const _) hf hg ht)

theorem fast_disk {B₁ B₂ : ℝ} (hd : 0 < d) (hb : B₁ ≤ B₂)
    (hz : ∀ n w, ‖w‖ ≤ 1 → ‖Z n w‖ ≤ Real.exp (d*n))
    (ha : ∀ n w, ‖w‖ ≤ 1 → ‖A n w‖ ≤ B₁ * Real.exp (d*n))
    (hc : 2*B₂*Real.exp d ≤ B) (n : ℕ) (w : ℂ) (hw : ‖w‖ ≤ 1) :
    ‖delta Z A n w‖ ≤ B*Real.exp (3*d*n) := by
  have hn (i j : ℕ) (h : i+j=n+(n+1)) :
      ‖A i w * Z j w‖ ≤ B₂ * (Real.exp d * Real.exp (3*d*n)) := by
    have hi := ha i w hw
    have hp := (norm_nonneg _).trans hi
    rw [norm_mul]
    refine (mul_le_mul hi (hz j w hw) (norm_nonneg _) hp).trans ?_
    rw [mul_assoc,←Real.exp_add,←Real.exp_add]
    have he : (i:ℝ)+j=n+((n:ℝ)+1) := by exact_mod_cast h
    have h0 : 0 ≤ B₁ := nonneg_of_mul_nonneg_left hp (Real.exp_pos _)
    exact mul_le_mul hb (Real.exp_le_exp.mpr
      (by nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) n)])) (Real.exp_pos _).le (h0.trans hb)
  refine (norm_sub_le _ _).trans ((add_le_add (hn (n+1) n (by omega))
    (hn n (n+1) rfl)).trans ?_)
  convert mul_le_mul_of_nonneg_right hc (Real.exp_pos (3*d*n)).le using 1
  ring

#print axioms Fast.spread
#print axioms fast_disk
end XXZ.StringsIX.TraceLimit
end
