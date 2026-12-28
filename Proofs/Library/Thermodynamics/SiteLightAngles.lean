import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.LinearCombination

/-! Step 70 fusion (3). Compare the two inner angles
at k and d−k to the endpoints using the cosine difference formula.
This gives the strict sine inequalities of step 69 (3)–(4). -/
noncomputable section
open Real
namespace XXZ.Step70.Fusion.Band
variable {a θ t m : ℝ} {i j : ℤ} {d M : ℕ} {b : Bool}

def base (b : Bool) : ℝ := if b then π else 0
def sign (b : Bool) : ℝ := if b then -1 else 1

def azimuth (a θ : ℝ) (j : ℤ) := θ+j*(2*π*a)
def middle (d : ℕ) (i : ℤ) (a θ : ℝ) := azimuth a θ i + d*(π*a)

def Interior (a θ : ℝ) (i j : ℤ) : Prop :=
  ∀ k : ℤ, i < k → k < j →
    cos (azimuth a θ i) < cos (azimuth a θ k) ∧
    cos (azimuth a θ j) < cos (azimuth a θ k)

theorem paired {k : ℕ} (hk : 0<k) (hd : k<d)
    (h : Interior a θ i (i+d)) :
    sin (middle d i a θ - k*(π*a))*sin ((d-k:ℕ)*(π*a)) < 0 ∧
    0 < sin (middle d i a θ + k*(π*a))*sin ((d-k:ℕ)*(π*a)) := by
  have h₁ := sub_pos.mpr ((h (i+↑(d-k:ℕ)) (by omega) (by omega)).1)
  have h₂ := sub_pos.mpr ((h (i+k) (by omega) (by omega)).2)
  rw [cos_sub_cos] at h₁ h₂
  rw [show (azimuth a θ (i+↑(d-k:ℕ))+azimuth a θ i)/2 = middle d i a θ - k*(π*a) by
        unfold middle azimuth;push_cast [Nat.cast_sub hd.le];ring,
      show (azimuth a θ (i+↑(d-k:ℕ))-azimuth a θ i)/2 = (d-k:ℕ)*(π*a) by
        unfold azimuth;push_cast;ring] at h₁
  rw [show (azimuth a θ (i+k)+azimuth a θ (i+d))/2 = middle d i a θ + k*(π*a) by
        unfold middle azimuth;push_cast;ring,
      show (azimuth a θ (i+k)-azimuth a θ (i+d))/2 = -((d-k:ℕ)*(π*a)) by
        unfold azimuth;push_cast [Nat.cast_sub hd.le];ring,sin_neg] at h₂
  constructor <;> linarith

theorem paired_consequences {u v : ℝ} (h₁ : sin (m-u)*sin v < 0)
    (h₂ : 0 < sin (m+u)*sin v) :
    0 < cos m * sin u * sin v ∧ sin m^2 < sin u^2 := by
  constructor
  · rw [sin_sub] at h₁
    rw [sin_add] at h₂
    linarith
  have hv : sin v ≠ 0 := right_ne_zero_of_mul h₂.ne'
  have he : sin (m-u) * sin (m+u) < 0 := by
    apply neg_of_mul_neg_left _ (sq_pos_of_ne_zero hv).le
    exact (show sin (m-u) * sin (m+u) * sin v^2 =
      sin (m-u)*sin v * (sin (m+u)*sin v) by ring).trans_lt (mul_neg_of_neg_of_pos h₁ h₂)
  have hi : sin (m-u) * sin (m+u) = sin m^2 - sin u^2 := by
    rw [sin_sub,sin_add]
    linear_combination (sin m)^2 * sin_sq_add_cos_sq u - (sin u)^2 * sin_sq_add_cos_sq m
  exact sub_neg.mp (hi ▸ he)

theorem nearest (m : ℝ) :
    ∃ (b : Bool) (j : ℤ), |m-base b-j*(2*π)| ≤ π/2 := by
  let k : ℤ := round (m/π)
  have ht : |m - k*π| ≤ π/2 := by
    have h := mul_le_mul_of_nonneg_right (abs_sub_round (m/π)) pi_pos.le
    rw [←abs_of_pos pi_pos,←abs_mul] at h
    simpa only [abs_of_pos pi_pos,sub_mul,div_mul_cancel₀ _ pi_ne_zero,one_div,
      inv_mul_eq_div] using h
  let j := k/2
  rcases show k=2*j ∨ k=2*j+1 by unfold j;omega with h|h
  · exact ⟨false,j,by rw [show m-base false-j*(2*π)=m-k*π by rw [h];simp [base];ring];exact ht⟩
  exact ⟨true,j,by rw [show m-base true-j*(2*π)=m-k*π by rw [h];simp [base];ring];exact ht⟩

theorem sin_smaller {y u : ℝ} (hy : |y| ≤ |t|) (ht : |t| ≤ π/2) (hu : sin t^2 < sin u^2) :
    sin (y+u) ≠ 0 := by
  have hb : |sin y| ≤ |sin t| := by
    rw [abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]),
      abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos])]
    exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg y,pi_pos]) ht hy
  intro he
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp he
  have hu' : |sin u| = |sin y| := by
    rw [show u = -(y-k*π) by linarith,sin_neg,sin_sub_int_mul_pi,abs_neg,
      abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]
  have hq := pow_le_pow_left₀ (abs_nonneg (sin u)) (hu'.trans_le hb) 2
  rw [sq_abs,sq_abs] at hq
  exact hu.not_ge hq

def offset (M : ℕ) (b : Bool) (i j : ℤ) (a θ : ℝ) :=
  middle (M+2) i a θ - base b - j*(2*π)

theorem base_id (b : Bool) (j : ℤ) (m : ℝ) :
    sin (m-base b-j*(2*π))^2 = sin m^2 ∧
    cos m = sign b * cos (m-base b-j*(2*π)) := by
  rw [sin_sub_int_mul_two_pi,cos_sub_int_mul_two_pi]
  cases b <;> simp [base,sign,sin_sub_pi,cos_sub_pi]

theorem inequalities (h : Interior a θ i (i+↑(M+2:ℕ)))
    (b : Bool) (j : ℤ) {k : ℕ} (hk : 0<k) (hd : k≤M+1) :
    0 < sign b * cos (offset M b i j a θ) * sin (k*(π*a)) * sin ((M+2-k:ℕ)*(π*a)) ∧
    sin (offset M b i j a θ)^2 < sin (k*(π*a))^2 := by
  have hh := paired hk (show k<M+2 by omega) h
  obtain ⟨hs,hc⟩ := base_id b j (middle (M+2) i a θ)
  unfold offset
  rw [hs,←hc]
  exact paired_consequences hh.1 hh.2

theorem strict_offset (h : Interior a θ i (i+↑(M+2:ℕ)))
    (ht : |offset M b i j a θ| ≤ π/2) : |offset M b i j a θ| < π/2 := by
  have hh := (inequalities h b j (k:=1) (by omega) (by omega)).2.trans_le (sin_sq_le_one _)
  apply lt_of_le_of_ne ht
  intro he
  rw [←sq_abs,abs_sin_eq_sin_abs_of_abs_le_pi (by linarith [pi_pos]),he,sin_pi_div_two,
    one_pow] at hh
  exact lt_irrefl _ hh


theorem sine_conditions (h : Interior a θ i (i+↑(M+2:ℕ)))
    (ht : |offset M b i j a θ| < π/2) :
    (∀ k : ℕ, k<M+1 →
      0 < sign b * sin ((k+1:ℝ)*(π*a)) * sin ((M+1-k:ℕ)*(π*a))) ∧
    ∀ k : ℕ, 0<k → k≤M+1 → ∀ y, |y|≤|offset M b i j a θ| → sin (y+k*(π*a)) ≠ 0 := by
  constructor
  · intro k hk
    have he := (inequalities h b j (k:=k+1) (by omega) (by omega)).1
    have hc := cos_pos_of_mem_Ioo (abs_lt.mp ht)
    rw [show M+2-(k+1)=M+1-k by omega,Nat.cast_add,Nat.cast_one] at he
    exact pos_of_mul_pos_left (by convert he using 1; ring) hc.le
  exact fun k hk hd _ hy => sin_smaller hy ht.le (inequalities h b j hk hd).2

end XXZ.Step70.Fusion.Band
end
