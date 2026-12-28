import XXZ.PhaseThreeFreeHeight

/-! Uniform estimates for the individual terms in (5)–(8).
For fixed p = z the derivative of the vacuum is z⁻¹. The remaining
offset is 4/(1+z²) times D₀'/D₀ at the negative pair node. -/
noncomputable section
open Finset
namespace XXZ.Step60.Free
open Step33 Step34 Step37

variable {n m : ℕ} {p : Pairing n} {a : Fin (2*n)} {z : ℂ}

def slopeCoeff (z : ℂ) := 16*z / (1+z^2)^2

def slopeOffset (p : Pairing n) (b : Fin m → Fin (2*n)) (a : Fin (2*n)) (z : ℂ) :=
  z⁻¹ + 4/(1+z^2) * ∑ i, (-signedNode p a - signedNode p (b i))⁻¹

private theorem four_le (a : Fin (2*n)) : 4 ≤ height n ^ 2 := by
  nlinarith [height_ge_two a]

private theorem nine {k : ℕ} (hk : k ≤ 9) : height n ^ k ≤ height n ^ 9 :=
  pow_le_pow_right₀ (height_ge_one n) hk

namespace SpectralPoint

theorem vacuumSlope_le (h : SpectralPoint p a z) : ‖vacuumSlope n z‖ ≤ height n ^ 4 := by
  have he : (2*(n:ℂ)+1) = (height n:ℂ) := by unfold height;push_cast;rfl
  rw [vacuumSlope,he,norm_div,norm_mul,norm_mul,h.abs_one,one_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (height_ge_one n)),div_eq_mul_inv]
  have h4 : ‖(4:ℂ)‖ ≤ height n ^ 2 := by norm_num; exact four_le a
  have := zero_lt_one.trans_le (height_ge_one n)
  calc
    _ ≤ height n ^ 2 * height n * height n := by
      gcongr
      exact h.denom_inv_le
    _ = _ := by ring

theorem singleValue_le (h : SpectralPoint p a z) : ‖singleValue n z‖ ≤ height n ^ 9 := by
  have hN : ‖1+z^2‖ ≤ 2 := (norm_add_le _ _).trans (by rw [norm_one,norm_pow,h.abs_one];norm_num)
  have := zero_lt_one.trans_le (height_ge_one n)
  rw [singleValue,norm_div,norm_mul,norm_mul,norm_div,h.abs_one,div_one,div_eq_mul_inv,
    Complex.norm_ofNat]
  calc
    _ ≤ height n ^ 4 * height n ^ 2 * height n := by
      have h₂ : 2 * ‖1+z^2‖ ≤ height n ^ 2 := by linarith [four_le a]
      exact mul_le_mul (mul_le_mul h.vacuumSlope_le h₂ (by positivity) (by positivity))
        h.denom_inv_le (by positivity) (by positivity)
    _ = height n ^ 7 := by ring
    _ ≤ _ := nine (by decide)

theorem slopeCoeff_ne (h : SpectralPoint p a z) : slopeCoeff z ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) h.ne) (pow_ne_zero _ h.numerator_ne)

theorem slopeCoeff_le (h : SpectralPoint p a z) : ‖slopeCoeff z‖ ≤ height n ^ 9 := by
  rw [slopeCoeff,norm_div,norm_mul,h.abs_one,mul_one,norm_pow,div_eq_mul_inv,←inv_pow]
  have h₁ : ‖(16:ℂ)‖ ≤ height n ^ 4 := by
    norm_num
    nlinarith [four_le a,sq_nonneg (height n^2-4)]
  calc
    _ ≤ height n ^ 4 * height n ^ 2 :=
      mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h.num_inv_le _) (by positivity) (by positivity)
    _ = height n ^ 6 := by ring
    _ ≤ _ := nine (by decide)

set_option maxHeartbeats 400000 in
theorem slopeOffset_le (h : SpectralPoint p a z) (b : Fin m → Fin (2*n))
    (hm : m ≤ n) (hb : ∀ i, pairOf p a ≠ pairOf p (b i)) :
    ‖slopeOffset p b a z‖ ≤ height n ^ 9 := by
  have hH := zero_lt_one.trans_le (height_ge_one n)
  have hu : ‖∑ i, (-signedNode p a - signedNode p (b i))⁻¹‖ ≤ height n ^ 5 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum (s:=univ) (fun i _ => cross_bound (hb i))).trans ?_
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,pow_succ (height n) 4,mul_comm (height n ^ 4)]
    have hmn : (m:ℝ) ≤ n := by exact_mod_cast hm
    exact mul_le_mul_of_nonneg_right (by unfold height; linarith) (by positivity)
  have hv : ‖4/(1+z^2)‖ ≤ height n ^ 3 := by
    rw [norm_div,div_eq_mul_inv,pow_succ]
    have h4 : ‖(4:ℂ)‖ ≤ height n ^ 2 := by norm_num; exact four_le a
    exact mul_le_mul h4 h.num_inv_le (by positivity) (sq_nonneg _)
  unfold slopeOffset
  refine (norm_add_le _ _).trans ?_
  rw [norm_inv,h.abs_one,inv_one,norm_mul]
  calc
    _ ≤ height n ^ 8 + height n ^ 3 * height n ^ 5 :=
      add_le_add (one_le_pow₀ (height_ge_one n)) (mul_le_mul hv hu (by positivity) (by positivity))
    _ = height n ^ 8 * 2 := by ring
    _ ≤ _ := by rw [pow_succ (height n) 8];gcongr;exact height_ge_two a

end SpectralPoint
end XXZ.Step60.Free
