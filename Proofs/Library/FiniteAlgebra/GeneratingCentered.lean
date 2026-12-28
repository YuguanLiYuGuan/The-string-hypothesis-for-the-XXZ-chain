import XXZ.PhaseThreeGeneratingPower

/-! Step 61 arithmetic §2. The centered exponential transform for
the preliminary weights 4^k tₖ, at any fixed complex argument. -/

noncomputable section
open Finset Filter Complex
open scoped Topology
namespace XXZ.PhaseThreeCount
namespace Main

variable {s : ℕ}

def atom (n s : ℕ) (z : ℂ) (k : ℕ) := exp (z * ((k:ℂ) - n/(s:ℂ)^2) / ↑(Real.sqrt n))

theorem atom_eq (n s : ℕ) (z : ℂ) (k : ℕ) :
    atom n s z k = exp (scale z n)^k / exp (scale (z/(s:ℂ)^2) n)^n := by
  rw [atom,← exp_nat_mul, ← exp_nat_mul, ← exp_sub]
  unfold scale
  congr 1
  ring

theorem atom_norm (n s : ℕ) {z : ℂ} (hz : z.re = 0) (k : ℕ) :
    ‖atom n s z k‖ = 1 := by
  have h : z * ((k:ℂ) - n/(s:ℂ)^2) / ↑(Real.sqrt n) =
      z * ↑(((k:ℝ) - n/(s:ℝ)^2) / Real.sqrt n) := by push_cast; ring
  rw [atom,h,norm_exp]
  simp only [mul_re,hz,ofReal_im,mul_zero,zero_mul,sub_zero,Real.exp_zero]

theorem centered_limit (hs : 0 < s) (z : ℂ) (t : ℕ → ℕ → ℕ)
    (ht : ∀ᶠ n in atTop, Rows n s (t n)) :
    Tendsto (fun n => (∑ k ∈ range (n/s+1), (t n k:ℂ)*4^k*atom n s z k) /
      genC n s (t n) 4) atTop (𝓝 (exp (z^2 * ((s:ℂ)^2 - 1) / (6*(s:ℂ)^4)))) := by
  have h := (main_ratio hs (theta_limit z) t ht).mul (centered_power hs z)
  rw [one_mul] at h
  have hu : Tendsto (fun n => (2+2*cos (theta z n / s))/4) atTop (𝓝 1) := by
    have e := (shift_limit s z).const_add 1
    rw [add_zero] at e
    exact e.congr fun n => by unfold shift; ring
  refine h.congr' ?_
  filter_upwards [hu.eventually_ne one_ne_zero] with n hn
  rw [div_pow _ (exp _), ← mul_div_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hn),
    div_right_comm]
  have he : 2+2*cos (theta z n) = 4*exp (scale z n) := by
    rw [theta,cos_argCos]
    ring
  rw [he]
  unfold genC
  simp only [atom_eq,mul_pow,← mul_assoc,div_eq_mul_inv,sum_mul]

end Main
end XXZ.PhaseThreeCount
