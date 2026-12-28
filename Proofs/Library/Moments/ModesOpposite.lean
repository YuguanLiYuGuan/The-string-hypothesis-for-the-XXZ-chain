import Mathlib
import XXZ.Step34ModesGrid

/-! Exact matrix element for disjoint opposite pairs, including both open endpoints. -/
noncomputable section
open Finset Real
namespace XXZ.Step34.Modes

lemma grid_cos_single (h i : ℕ) (hi : 0 < i) (ih : i < h) :
    (∑ r ∈ range h, cos (grid r (2 * phase h i))) = 0 := by
  have hp := phase_mem hi ih
  apply grid_cos_sum
  · rw [mul_left_comm, sin_two_mul, phase_sin h i (by omega)]
    ring
  · rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)]
    exact (sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'

lemma grid_cos_cross (h i j : ℕ) (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h)
    (ne : i ≠ j) (nop : i+j ≠ h) :
    (∑ r ∈ range h, cos (grid r (2 * phase h i)) * cos (grid r (2 * phase h j))) = 0 := by
  let a := 2 * phase h i
  let b := 2 * phase h j
  have hh : 0 < h := by omega
  have ha : sin (h*a) = 0 := by
    dsimp [a]
    rw [mul_left_comm, sin_two_mul, phase_sin h i hh]
    ring
  have hb : sin (h*b) = 0 := by
    dsimp [b]
    rw [mul_left_comm, sin_two_mul, phase_sin h j hh]
    ring
  have hn : cos a ≠ cos b := by
    intro he
    dsimp [a,b] at he
    rw [cos_two_mul,cos_two_mul] at he
    apply mul_ne_zero (sub_ne_zero.mpr (fun eq => ne (cos_phase_inj hi ih hj jh eq)))
      (show cos (phase h i) + cos (phase h j) ≠ 0 from
        fun eq => nop (sum_opp hi ih hj jh eq))
    linarith
  have hm := grid_cos_sum h (a-b) (by simp [mul_sub,sin_sub,ha,hb]) (fun he => hn (cos_same he))
  have hp := grid_cos_sum h (a+b) (by simp [mul_add,sin_add,ha,hb]) (by
    rw [← sub_neg_eq_add]
    exact fun he => hn ((cos_same he).trans (cos_neg _)))
  have prod (r : ℕ) : cos (grid r a) * cos (grid r b) =
      (cos (grid r (a-b)) + cos (grid r (a+b)))/2 := by
    unfold grid
    rw [mul_sub,mul_add,cos_sub,cos_add]
    ring
  change (∑ r ∈ range h, cos (grid r a) * cos (grid r b)) = 0
  simp_rw [prod]
  rw [← sum_div,sum_add_distrib,hm,hp]
  norm_num

lemma wave_opp (h i r : ℕ) (ih : i ≤ h) (hh : 0 < h) :
    wave h (h-i) r = -((-1:ℝ)^r) * wave h i r := by
  unfold wave
  rw [phase_opp ih hh,mul_sub,sin_nat_mul_pi_sub]
  ring

lemma wave_prod (h i r : ℕ) :
    wave h i r * wave h i (r+1) =
      (cos (phase h i) - cos (grid r (2*phase h i))) / h := by
  let a := phase h i
  have trig : 2 * sin (r*a) * sin (((r:ℝ)+1)*a) = cos a - cos (grid r (2*a)) := by
    have he : 2 * sin (r*a) * sin (((r:ℝ)+1)*a) =
        cos (((r:ℝ)+1)*a-r*a) - cos (((r:ℝ)+1)*a+r*a) := by
      rw [cos_sub,cos_add]
      ring
    rw [he,show ((r:ℝ)+1)*a-r*a = a by ring,
      show ((r:ℝ)+1)*a+r*a = grid r (2*a) by unfold grid; ring]
  unfold wave
  rw [Nat.cast_add,Nat.cast_one, ← trig, mul_mul_mul_comm, ← sq,
    sq_sqrt (show 0 ≤ 2/(h:ℝ) by positivity)]
  dsimp [a]
  ring

lemma minor_opp (h i r : ℕ) (ih : i ≤ h) (hh : 0 < h) :
    minor h i (h-i) r = 2 * (-1:ℝ)^r *
      ((cos (phase h i) - cos (grid r (2*phase h i))) / h) := by
  unfold minor
  rw [wave_opp _ _ _ ih hh, wave_opp _ _ _ ih hh, pow_succ, ← wave_prod]
  ring

lemma cross_const (h : ℕ) (a b : ℝ) (x y : ℕ → ℝ)
    (hx : (∑ r ∈ range h, x r) = 0) (hy : (∑ r ∈ range h, y r) = 0)
    (hxy : (∑ r ∈ range h, x r * y r) = 0) :
    (∑ r ∈ range h, (a-x r)*(b-y r)) = h*a*b := by
  simp_rw [sub_mul,mul_sub]
  rw [sum_sub_distrib,sum_sub_distrib,sum_sub_distrib, ← mul_sum, ← mul_sum, ← sum_mul,
    hx,hy,hxy,sum_const,card_range,nsmul_eq_mul]
  ring

theorem opposite (h i j : ℕ) (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h)
    (ne : i ≠ j) (nop : i+j ≠ h) :
    (∑ r ∈ range h, minor h i (h-i) r * minor h j (h-j) r) =
      4 * cos (phase h i) * cos (phase h j) / h := by
  have hh : 0 < h := by omega
  let x (k r : ℕ) := cos (grid r (2*phase h k))
  have hp (r : ℕ) : minor h i (h-i) r * minor h j (h-j) r =
      (4/(h:ℝ)^2) * ((cos (phase h i)-x i r)*(cos (phase h j)-x j r)) := by
    rw [minor_opp _ _ _ ih.le hh, minor_opp _ _ _ jh.le hh]
    have hsq : ((-1:ℝ)^r)^2 = 1 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; simp
    dsimp [x]
    linear_combination (4/(h:ℝ)^2 * ((cos (phase h i)-cos (grid r (2*phase h i)))*
      (cos (phase h j)-cos (grid r (2*phase h j))))) * hsq
  simp_rw [hp]
  rw [← mul_sum, cross_const h _ _ (x i) (x j) (grid_cos_single h i hi ih)
    (grid_cos_single h j hj jh) (grid_cos_cross h i j hi ih hj jh ne nop)]
  field_simp

/-- The midpoint calculation uses two additional sites, both giving zero. -/
theorem physical_range (h i j k l : ℕ) (hh : 0 < h) :
    (∑ r ∈ Ico 1 (h-1), minor h i j r * minor h k l r) =
      ∑ r ∈ range h, minor h i j r * minor h k l r := by
  apply sum_subset
  · intro r hr
    simp at hr ⊢
    omega
  · intro r hr hne
    simp at hr hne
    rcases (show r = 0 ∨ r+1 = h by omega) with he | he
    · simp [he,minor,wave]
    · simp [minor,wave,he,phase_sin _ _ hh]

end XXZ.Step34.Modes
