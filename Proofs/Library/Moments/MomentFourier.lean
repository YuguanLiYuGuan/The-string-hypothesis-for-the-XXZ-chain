import Mathlib
import XXZ.Step34MomentIndex

/-! Cosine orthogonality on the grid of length h with independent
phase shifts. This covers both sites and midpoints. -/
noncomputable section
namespace XXZ.Step34
open Finset Modes Real
variable {n : ℕ}

private lemma periodic {t : ℝ} (h : sin t = 0) (x : ℝ) :
    sin (2*t+x) = sin x := by
  rw [sin_add,sin_two_mul,cos_two_mul]
  have e := sin_sq_add_cos_sq t
  rw [h] at e ⊢
  linear_combination 2*sin x * e

private lemma shifted_zero (h : ℕ) (t d : ℝ) (hn : sin t ≠ 0)
    (he : sin (h*t) = 0) :
    (∑ r ∈ range h, cos (2*r*t+d)) = 0 := by
  let f (r : ℕ) := sin (2*r*t+(d-t))
  have step (r : ℕ) : 2*sin t*cos (2*r*t+d) = f (r+1)-f r := by
    unfold f
    rw [show 2*((r+1:ℕ):ℝ)*t+(d-t) = (2*r*t+d)+t by push_cast; ring,
      show 2*r*t+(d-t) = (2*r*t+d)-t by ring,sin_add,sin_sub]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) hn)
  rw [mul_sum,mul_zero]
  simp_rw [step]
  rw [sum_range_sub f]
  unfold f
  rw [mul_assoc,periodic he]
  simp

private lemma angle_mem (i : Fin n) : 0 < angle i ∧ angle i < π :=
  phase_mem (by omega) (by omega)

private lemma angle_end (i : Fin n) : sin (((2*n+1:ℕ):ℝ)*angle i) = 0 :=
  phase_sin _ _ (by omega)

def waveCos (d : Fin n → ℝ) (i : Fin n) (r : ℕ) : ℝ :=
  cos (2*r*angle i+d i)

lemma wave_zero (d : Fin n → ℝ) (i : Fin n) :
    (∑ r ∈ range (2*n+1), waveCos d i r) = 0 :=
  shifted_zero _ _ _ (sin_pos_of_pos_of_lt_pi (angle_mem i).1 (angle_mem i).2).ne' (angle_end i)

lemma wave_prod (d f : Fin n → ℝ) (i j : Fin n) :
    (∑ r ∈ range (2*n+1), waveCos d i r * waveCos f j r) =
      if i=j then (2*(n:ℝ)+1)/2 * cos (d i-f i) else 0 := by
  have hp : 0 < sin (angle i + angle j) := by
    apply sin_pos_of_pos_of_lt_pi
    · linarith [(angle_mem i).1,(angle_mem j).1]
    · have eq : angle i + angle j = phase (2*n+1) ((i.val+1)+(j.val+1)) := by
        unfold angle phase
        push_cast
        ring
      rw [eq]
      exact (phase_mem (by omega) (by omega)).2
  have hplus := shifted_zero (2*n+1) _ (d i+f j) hp.ne'
    (by rw [mul_add,sin_add,angle_end,angle_end]; ring)
  have scalar (r : ℕ) : 2*(waveCos d i r * waveCos f j r) =
      cos (2*r*(angle i+angle j)+(d i+f j)) +
      cos (2*r*(angle i-angle j)+(d i-f j)) := by
    unfold waveCos
    rw [show 2*(r:ℝ)*(angle i+angle j)+(d i+f j) =
        (2*r*angle i+d i)+(2*r*angle j+f j) by ring,
      show 2*(r:ℝ)*(angle i-angle j)+(d i-f j) =
        (2*r*angle i+d i)-(2*r*angle j+f j) by ring,
      cos_add (2*r*angle i+d i) (2*r*angle j+f j),cos_sub]
    ring
  apply mul_left_cancel₀ (two_ne_zero' ℝ)
  rw [mul_sum]
  simp_rw [scalar]
  rw [sum_add_distrib,hplus,zero_add]
  split
  · rename_i eq
    subst j
    simp
    ring
  · rename_i ne
    have hn : sin (angle i-angle j) ≠ 0 := by
      intro hz
      have he : angle i = angle j := by
        rcases lt_trichotomy (angle i) (angle j) with h|h|h
        · have pos := sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
            (by linarith [(angle_mem i).1,(angle_mem j).2] : angle j-angle i < π)
          rw [←neg_sub,sin_neg,hz] at pos
          linarith
        · exact h
        · exact False.elim ((sin_pos_of_pos_of_lt_pi (sub_pos.mpr h)
            (by linarith [(angle_mem j).1,(angle_mem i).2])).ne' hz)
      have := phase_inj (h := 2*n+1) (i := i.val+1) (j := j.val+1) (by omega) he
      omega
    rw [mul_zero]
    exact shifted_zero _ _ _ hn (by rw [mul_sub,sin_sub,angle_end,angle_end]; ring)

def waveSum (c d : Fin n → ℝ) (r : ℕ) := ∑ i, c i * waveCos d i r

lemma waveSum_zero (c d : Fin n → ℝ) :
    (∑ r ∈ range (2*n+1), waveSum c d r) = 0 := by
  unfold waveSum
  rw [sum_comm]
  simp_rw [←mul_sum,wave_zero]
  simp

lemma waveSum_prod (c d f : Fin n → ℝ) :
    (∑ r ∈ range (2*n+1), waveSum c d r * waveSum c f r) =
      ((2*(n:ℝ)+1)/2)*∑ i, c i ^ 2 * cos (d i-f i) := by
  unfold waveSum
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  have row (j : Fin n) : (∑ r ∈ range (2*n+1),
       c i * waveCos d i r * (c j * waveCos f j r)) =
       (c i*c j) * (if i=j then (2*(n:ℝ)+1)/2 * cos (d i-f i) else 0) := by
    rw [← wave_prod,mul_sum]
    apply sum_congr rfl
    intros
    ring
  simp_rw [row]
  simp
  ring

end XXZ.Step34
