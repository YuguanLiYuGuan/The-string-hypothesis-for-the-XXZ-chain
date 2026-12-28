import Mathlib
import XXZ.Step33Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Sine minors on the midpoint grid of the open chain. -/
noncomputable section
open Finset Real
namespace XXZ.Step34.Modes

def phase (h i : ℕ) := π * (i : ℝ) / h

def wave (h i r : ℕ) := √(2 / (h:ℝ)) * sin (r * phase h i)

def minor (h i j r : ℕ) := wave h i r * wave h j (r+1) - wave h i (r+1) * wave h j r

def grid (r : ℕ) (t : ℝ) := ((r : ℝ) + 1/2) * t

lemma phase_mem {h i : ℕ} (hi : 0 < i) (ih : i < h) :
    phase h i ∈ Set.Ioo 0 π := by
  have hh : 0 < (h:ℝ) := by exact_mod_cast (by omega : 0 < h)
  unfold phase
  exact ⟨by positivity, (div_lt_iff₀ hh).2 (mul_lt_mul_of_pos_left (by exact_mod_cast ih) pi_pos)⟩

lemma phase_inj {h i j : ℕ} (hh : 0 < h) (eq : phase h i = phase h j) : i = j := by
  have hp : (h:ℝ) ≠ 0 := by positivity
  unfold phase at eq
  have := mul_left_cancel₀ pi_pos.ne' ((div_left_inj' hp).mp eq)
  exact_mod_cast this

lemma cos_phase_inj {h i j : ℕ} (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h)
    (eq : cos (phase h i) = cos (phase h j)) : i = j :=
  phase_inj (by omega) (strictAntiOn_cos.injOn
    (Set.Ioo_subset_Icc_self (phase_mem hi ih)) (Set.Ioo_subset_Icc_self (phase_mem hj jh)) eq)

lemma phase_opp {h i : ℕ} (hi : i ≤ h) (hh : 0 < h) :
    phase h (h-i) = π - phase h i := by
  unfold phase
  rw [Nat.cast_sub hi]
  have hp : (h:ℝ) ≠ 0 := by positivity
  field_simp

lemma sum_opp {h i j : ℕ} (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h)
    (eq : cos (phase h i) + cos (phase h j) = 0) : i+j = h := by
  have e : h-i = j := by
    apply cos_phase_inj (by omega) (by omega) hj jh
    rw [phase_opp ih.le (by omega), cos_pi_sub]
    linarith
  omega

lemma phase_sin (h i : ℕ) (hh : 0 < h) : sin (h * phase h i) = 0 := by
  have hp : (h:ℝ) ≠ 0 := by positivity
  rw [show (h:ℝ)*phase h i = i*π by unfold phase; field_simp]
  exact sin_nat_mul_pi i

lemma grid_cos_sum (h : ℕ) (t : ℝ) (ht : sin (h*t) = 0) (hn : sin (t/2) ≠ 0) :
    (∑ r ∈ range h, cos (grid r t)) = 0 := by
  have diff (r : ℕ) :
      2*sin (t/2)*cos (grid r t) = sin (((r+1 : ℕ):ℝ)*t) - sin (r*t) := by
    rw [show ((↑(r+1 : ℕ)):ℝ)*t = grid r t + t/2 by simp [grid]; ring,
        show (r:ℝ)*t = grid r t - t/2 by unfold grid; ring, sin_add, sin_sub]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hn)
  rw [mul_zero, mul_sum]
  simp_rw [diff]
  rw [sum_range_sub (fun r : ℕ => sin (r*t))]
  simp [ht]

lemma cos_same {a b : ℝ} (he : sin ((a-b)/2) = 0) : cos a = cos b := by
  apply sub_eq_zero.mp
  rw [cos_sub_cos,he]
  ring

lemma energy_sq (a b : ℝ) :
    (cos a + cos b)^2 = (1+cos (a+b)) * (1 + 2*cos a*cos b - cos (a+b)) := by
  rw [cos_add]
  linear_combination (1-(cos b)^2) * sin_sq_add_cos_sq a +
    (sin a)^2 * sin_sq_add_cos_sq b

/-- Resonance identifies one of the modes unless the common energy is zero. -/
lemma nonresonant {a b c d : ℝ} (e : cos a + cos b = cos c + cos d)
    (ac : cos a ≠ cos c) (ad : cos a ≠ cos d) (ne : cos a + cos b ≠ 0) :
    sin ((a+b-(c+d))/2) ≠ 0 := by
  intro h
  have eq := cos_same h
  have nq : 1 + cos (a+b) ≠ 0 := by
    intro hq
    have hs := energy_sq a b
    rw [hq,zero_mul] at hs
    exact ne (sq_eq_zero_iff.mp hs)
  have hs := energy_sq a b
  rw [e,energy_sq c d, ← eq] at hs
  have hp := mul_left_cancel₀ nq hs.symm
  apply mul_ne_zero (sub_ne_zero.mpr ac) (sub_ne_zero.mpr ad)
  linear_combination cos a * e - hp/2

lemma minor_grid (h i j r : ℕ) :
    minor h i j r = (2/(h:ℝ)) *
      (sin ((phase h i + phase h j)/2) * sin (grid r (phase h i - phase h j)) -
       sin ((phase h i - phase h j)/2) * sin (grid r (phase h i + phase h j))) := by
  let a := phase h i
  let b := phase h j
  have prod (x y : ℝ) : sin x * sin y = (cos (x-y)-cos (x+y))/2 := by
    rw [cos_sub, cos_add]
    ring
  have trig : sin (r*a)*sin (((r:ℝ)+1)*b) - sin (((r:ℝ)+1)*a)*sin (r*b) =
      sin ((a+b)/2) * sin (grid r (a-b)) - sin ((a-b)/2) * sin (grid r (a+b)) := by
    rw [prod,prod,
      show (r:ℝ)*a-((r:ℝ)+1)*b = grid r (a-b) - (a+b)/2 by unfold grid; ring,
      show (r:ℝ)*a+((r:ℝ)+1)*b = grid r (a+b) - (a-b)/2 by unfold grid; ring,
      show ((r:ℝ)+1)*a-r*b = grid r (a-b) + (a+b)/2 by unfold grid; ring,
      show ((r:ℝ)+1)*a+r*b = grid r (a+b) + (a-b)/2 by unfold grid; ring,
      cos_sub,cos_sub,cos_add,cos_add]
    ring
  unfold minor wave
  rw [Nat.cast_add,Nat.cast_one, ← trig]
  have hs := Real.sq_sqrt (show 0 ≤ 2/(h:ℝ) by positivity)
  dsimp [a,b] at *
  linear_combination (sin (r * phase h i)*sin (((r:ℝ)+1)*phase h j) -
    sin (((r:ℝ)+1)*phase h i)*sin (r*phase h j)) * hs

end XXZ.Step34.Modes
