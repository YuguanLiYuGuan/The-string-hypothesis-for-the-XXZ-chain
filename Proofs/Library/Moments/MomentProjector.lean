import Mathlib
import XXZ.Step34MomentDiagonal

/-! Recover the site and bond Fourier sums directly from the occupied
one-particle projector. Only the diagonal site identity needs 0 < r < h. -/
noncomputable section
namespace XXZ.Step34
open Modes Step33 Finset Real
variable {n : ℕ}

def occupied (p : Pairing n) (w : Word n) (r s : ℕ) : ℝ :=
  ∑ i, ∑ b : Bool, bit p w i b *
    (wave (2*n+1) (index n i b) r * wave (2*n+1) (index n i b) s)

lemma bit_sum (p : Pairing n) (w : Word n) :
    (∑ i, (bit p w i true + bit p w i false)) = n := by
  let f (j : Fin (2*n)) : ℝ := if j ∈ w.val then 1 else 0
  have h := Equiv.sum_comp p f
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  simpa [bit,f,w.property] using h

private lemma half_cos_sum (r : ℕ) (hr : 0 < r) (rh : r < 2*n+1) :
    (∑ i : Fin n, cos (2*r*angle i)) = -1/2 := by
  let t := phase (2*n+1) r
  have ht : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi
    (phase_mem hr rh).1 (phase_mem hr rh).2).ne'
  let f (j : ℕ) := sin ((2*j+1)*t)
  have diff (i : Fin n) :
      2*sin t * cos (2*r*angle i) = f (i.val+1) - f i.val := by
    have a : 2*r*angle i = 2*(i.val+1:ℝ)*t := by
      unfold angle t phase
      push_cast
      ring
    unfold f
    rw [a,show (2*((i.val+1:ℕ):ℝ)+1)*t = 2*(i.val+1:ℝ)*t+t by push_cast; ring,
      show (2*(i.val:ℝ)+1)*t = 2*(i.val+1:ℝ)*t-t by ring,sin_add,sin_sub]
    ring
  apply mul_left_cancel₀ (mul_ne_zero (two_ne_zero' ℝ) ht)
  rw [mul_sum]
  simp_rw [diff]
  rw [← Finset.sum_range (fun j => f (j+1)-f j),sum_range_sub]
  have h0 : f 0 = sin t := by simp [f]
  have hn : f n = 0 := by
    simpa [f,t] using phase_sin (2*n+1) r (by omega)
  rw [h0,hn]
  ring

private lemma mirror (i : Fin n) (r : ℕ) :
    wave (2*n+1) (index n i false) r =
      -((-1:ℝ)^r * wave (2*n+1) (index n i true) r) := by
  unfold wave
  rw [index_phase,index_phase]
  simp only [Bool.false_eq_true,↓reduceIte,mul_sub,sin_nat_mul_pi_sub]
  ring

private lemma wave_pair (i : Fin n) (r s : ℕ) :
    wave (2*n+1) (index n i true) r * wave (2*n+1) (index n i true) s =
    (cos (r*angle i-s*angle i)-cos (r*angle i+s*angle i))/(2*(n:ℝ)+1) := by
  unfold wave
  rw [index_phase]
  simp only [↓reduceIte,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,cos_sub,cos_add]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity)]
  ring

lemma site_eq (p : Pairing n) (w : Word n) (r : ℕ) (hr : 0 < r) (rh : r < 2*n+1) :
    site p w r = 1 - 2*occupied p w r r := by
  let m (i : Fin n) := bit p w i true + bit p w i false
  have each (i : Fin n) : (∑ b : Bool, bit p w i b *
      (wave (2*n+1) (index n i b) r * wave (2*n+1) (index n i b) r)) =
      (m i - doubleSign p w i * waveCos (fun _ => 0) i r -
        cos (2*r*angle i))/(2*(n:ℝ)+1) := by
    rw [Fintype.sum_bool,mirror,neg_mul_neg,mul_mul_mul_comm ((-1:ℝ)^r),
      ← mul_pow,neg_one_mul,neg_neg,one_pow,one_mul,wave_pair,sub_self,cos_zero,
      show r*angle i+r*angle i = 2*r*angle i by ring]
    unfold m doubleSign waveCos
    rw [add_zero]
    ring
  unfold occupied site waveSum
  simp_rw [each]
  rw [←sum_div,sum_sub_distrib,sum_sub_distrib,show (∑ i, m i) = n from bit_sum p w,
    half_cos_sum r hr rh]
  have hp : 0 < 2*(n:ℝ)+1 := by positivity
  field_simp
  ring

lemma bond_eq (p : Pairing n) (w : Word n) (r : ℕ) :
    bond p w r = occupied p w r (r+1) := by
  unfold occupied bond signedSum waveSum
  rw [←sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,mirror,mirror,neg_mul_neg,pow_succ,
    show (-1:ℝ)^r * wave (2*n+1) (index n i true) r *
        ((-1:ℝ)^r * -1 * wave (2*n+1) (index n i true) (r+1)) =
        -(wave (2*n+1) (index n i true) r * wave (2*n+1) (index n i true) (r+1)) by
      have eq : ((-1:ℝ)^r)^2 = 1 := by rw [←pow_mul,mul_comm r, pow_mul]; norm_num
      linear_combination -wave (2*n+1) (index n i true) r *
        wave (2*n+1) (index n i true) (r+1) * eq,
    wave_pair,show (r:ℝ)*angle i-((r+1:ℕ):ℝ)*angle i = -angle i by push_cast; ring,
    show (r:ℝ)*angle i+((r+1:ℕ):ℝ)*angle i = 2*r*angle i+angle i by push_cast; ring,
    cos_neg,cos_angle]
  unfold signTerm singleSign waveCos bit
  split_ifs <;> ring

end XXZ.Step34
