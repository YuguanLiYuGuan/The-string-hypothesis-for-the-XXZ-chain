import XXZ.PhaseThreeGeneratingCentered
import XXZ.PhaseThreeGeneratingRatio

/-! The characteristic function in Step 61 arithmetic §2 (2).
Reweight the uniform branches by aₖ/aₘ, with aₖ = 4^k/dₖ, m = floor(n/s²).
The mean absolute deviation of the reweighting factors from 1 tends to
zero, so every observable of modulus one has the same limit. -/

noncomputable section
open Finset Filter Complex
open scoped Topology
namespace XXZ.PhaseThreeCount.Fibres
open Main

variable {n s : ℕ}

def average (D : Fibres n s) (f : ℕ → ℂ) :=
  (∑ b : D.branch 0, f (D.level b)) / (Fintype.card (D.branch 0):ℂ)

theorem average_const_one (D : Fibres n s) : D.average (fun _ => 1) = 1 := by
  have h : (Fintype.card (D.branch 0):ℂ) ≠ 0 := by exact_mod_cast D.positive_card.ne'
  rw [average,sum_const,card_univ,nsmul_eq_mul,mul_one,div_self h]

theorem average_relative (D : Fibres n s) (f : ℕ → ℂ) :
    D.average (fun k => relative n s k * f k) =
      (∑ k ∈ range (n/s+1), (D.count k:ℂ)*4^k*f k) /
        ratio (center n s) / Fintype.card (D.branch 0) := by
  unfold average
  congr 1
  rw [← Equiv.sum_comp (D.index 0 (Nat.zero_le _))
    (fun b => (relative n s (D.level b):ℂ) * f (D.level b)),
    Fintype.sum_sigma,← Fin.sum_univ_eq_sum_range, div_eq_mul_inv,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_sigma]
  simp only [level,Equiv.symm_apply_apply,sum_const,card_univ,nsmul_eq_mul,
    D.localDegree 0 (Nat.zero_le _) k.val (Nat.le_of_lt_succ k.isLt),Nat.add_zero,
    count,relative,ofReal_div,ratio,ofReal_pow,ofReal_natCast,ofReal_ofNat,
    ← Nat.centralBinom_eq_two_mul_choose]
  have hp : (k.val.centralBinom:ℂ) ≠ 0 := by exact_mod_cast (Nat.centralBinom_pos k.val).ne'
  rw [div_eq_mul_inv,div_eq_mul_inv]
  ring_nf
  field_simp

theorem average_difference (hs : 0 < s) (D : ∀ n, Fibres n s)
    (f : ℕ → ℕ → ℂ) (hf : ∀ n k, ‖f n k‖ = 1) :
    Tendsto (fun n => (D n).average (fun k => relative n s k * f n k) -
      (D n).average (f n)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (relative_limit hs D)
  refine Eventually.of_forall fun n => ?_
  dsimp only [average]
  rw [← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  refine sum_le_sum fun b _ => ?_
  rw [← sub_one_mul, norm_mul,hf,mul_one, ← ofReal_one,← ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs]

theorem average_factor_limit (hs : 0 < s) (D : ∀ n, Fibres n s) :
    Tendsto (fun n => (D n).average (fun k => ↑(relative n s k))) atTop (𝓝 1) := by
  have h := average_difference hs D (fun _ _ => 1) (fun _ _ => norm_one)
  simp only [mul_one, average_const_one] at h
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa using h.norm)

theorem char_limit (hs : 0 < s) (D : ∀ n, Fibres n s) (z : ℂ) (hz : z.re = 0) :
    Tendsto (fun n : ℕ =>
      (∑ b : (D n).branch 0, exp (z * (((D n).level b : ℂ) - n/(s:ℂ)^2) /
        ↑(Real.sqrt n))) / (Fintype.card ((D n).branch 0):ℂ)) atTop
      (𝓝 (exp (z^2 * ((s:ℂ)^2 - 1) / (6 * (s:ℂ)^4)))) := by
  let t := fun n => (D n).count
  have ht : ∀ᶠ n in atTop, Rows n s (t n) := Eventually.of_forall fun n => (D n).rows
  have h0 := (normalizer hs t ht).eventually_ne one_ne_zero
  have h1 := (centered_limit hs z t ht).mul (average_factor_limit hs D)
  rw [mul_one] at h1
  have h2 := average_difference hs D (fun n => atom n s z) (fun n k => atom_norm n s hz k)
  have h := h1.sub h2
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [h0] with n hn
  have hgn : genC n s (t n) 4 ≠ 0 := by
    intro e
    apply hn
    rw [e,mul_zero,zero_div]
  have hden := average_relative (D n) (fun _ => 1)
  simp only [mul_one] at hden
  change _ = genC n s (t n) 4 / _ / _ at hden
  rw [hden,average_relative,← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ hgn]
  rw [sub_sub_cancel]
  rfl

end XXZ.PhaseThreeCount.Fibres
