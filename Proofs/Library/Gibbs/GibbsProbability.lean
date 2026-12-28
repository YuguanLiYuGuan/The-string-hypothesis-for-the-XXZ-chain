import AnnalsGibbs.GibbsOrder
import AnnalsGibbs.GibbsSector

/-! The local central limit estimate is used for free ends only.
The field, sector and boundary exponent can all vary with length.
No common eigenbasis for the two boundary conditions is required. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

variable {C σ : ℝ} {K H : Product.State} {m : ℕ → ℕ} {v : ℕ → ℝ}

theorem compare_mass {X Y : Physical n} (m : ℕ) (h : X ≤ (C:ℂ) • Y) :
    (sector n m * X * (sector n m)ᴴ).trace.re ≤
      C * (sector n m * Y * (sector n m)ᴴ).trace.re := by
  have hp := (Complex.nonneg_iff.mp
    ((Matrix.le_iff.mp h).mul_mul_conjTranspose_same (sector n m)).trace_nonneg).1
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, trace_sub,
    trace_smul, smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, sub_nonneg] at hp
  exact hp

theorem mass_limit (hσ : 0 < σ) (hv : Tendsto v atTop (𝓝 σ))
    (hh : Tendsto (fun L => mass (m L) (H L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1)) :
    Tendsto (fun L => mass (m L) (H L) * Real.sqrt L) atTop
      (𝓝 (1 / Real.sqrt (2 * Real.pi * σ))) := by
  have ht := hh.div ((hv.const_mul (2 * Real.pi)).sqrt) (by positivity)
  refine ht.congr' ?_
  filter_upwards [hv.eventually (lt_mem_nhds hσ)] with L hL
  have hi : 0 < (v L) := hL
  simp only [Pi.div_apply]
  rw [mul_right_comm (2 * Real.pi), Real.sqrt_mul (by positivity), mul_comm
    (Real.sqrt (2 * Real.pi * v L)), ← mul_assoc, mul_div_cancel_right₀ _ (by positivity)]

theorem lower_mass (hσ : 0 < σ) (hv : Tendsto v atTop (𝓝 σ))
    (hh : Tendsto (fun L => mass (m L) (H L) *
      Real.sqrt (2 * Real.pi * (L:ℝ) * v L)) atTop (𝓝 1))
    (hC : 0 < C) (hb : ∀ᶠ L in atTop, state (H L) ≤ (C:ℂ) • state (K L)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in atTop,
      0 < mass (m L) (K L) ∧ δ ≤ mass (m L) (K L) * Real.sqrt L := by
  let a := 1 / Real.sqrt (2 * Real.pi * σ)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨(a/2)/C, by positivity, ?_⟩
  filter_upwards [hb, (mass_limit hσ hv hh).eventually (lt_mem_nhds (half_lt_self ha))] with L hL ht
  have hu : a/2 ≤ C * (mass (m L) (K L) * Real.sqrt L) := by
    rw [← mul_assoc]
    exact ht.le.trans (mul_le_mul_of_nonneg_right (compare_mass (m L) hL) (Real.sqrt_nonneg _))
  rw [div_le_iff₀ hC, mul_comm _ C]
  exact ⟨pos_of_mul_pos_left (pos_of_mul_pos_right ((half_pos ha).trans_le hu) hC.le)
    (Real.sqrt_nonneg _), hu⟩

#print axioms compare_mass
#print axioms mass_limit
#print axioms lower_mass
end XXZ.AnnalsGibbs.Gibbs
end
