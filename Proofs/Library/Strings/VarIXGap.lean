import StringsIX.VarIXLocal

/-! Explicit log cutoffs.  The extra 1 in 1+log n permits the ceiling
and the fixed endpoint factors to be absorbed for every n ≥ 1. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {r δ : ℝ}

def scale (n : ℕ) : ℝ := 1 + Real.log n

theorem scale_ge_one (hn : 1 ≤ n) : 1 ≤ scale n :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hn))

theorem scale_pos (hn : 1 ≤ n) : 0 < scale n :=
  zero_lt_one.trans_le (scale_ge_one hn)

def cutoff (a : ℝ) (n : ℕ) : ℕ := ⌈a * scale n⌉₊

theorem cutoff_upper (hn : 1 ≤ n) (hr : 0 ≤ r) :
    (cutoff r n : ℝ) ≤ (r+1) * scale n := by
  have ht := scale_pos hn
  refine (Nat.ceil_lt_add_one (show 0 ≤ r * scale n by positivity)).le.trans ?_
  linarith only [scale_ge_one hn]

theorem cutoff_lower (n : ℕ) (r : ℝ) : r * scale n ≤ cutoff r n :=
  Nat.le_ceil _

theorem cutoff_exp (hn : 1 ≤ n) (hδ : 0 < δ) (hr : 1 ≤ δ * r) :
    (n:ℝ) * Real.exp (-δ * cutoff r n) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := mul_le_mul_of_nonneg_right hr (scale_pos hn).le
  have hh := mul_le_mul_of_nonneg_left (cutoff_lower n r) hδ.le
  rw [← Real.exp_log hn', ← Real.exp_add, Real.exp_le_one_iff]
  unfold scale at hs hh
  linarith

def gapCoeff (C γ r : ℝ) : ℝ := ((2*r + 1) * Real.log C + 1) / γ

def gap (C γ r : ℝ) (n : ℕ) : ℕ := cutoff (gapCoeff C γ r) n

theorem gapCoeff_pos (hc : 1 ≤ C) (hg : 0 < γ) (hr : 0 ≤ r) :
    0 < gapCoeff C γ r := by
  have := Real.log_nonneg hc
  unfold gapCoeff
  positivity

theorem gap_exp (hn : 1 ≤ n) (hc : 1 ≤ C) (hg : 0 < γ)
    (hR : (R:ℝ) ≤ r * scale n) :
    (n:ℝ) * remainder C γ R (gap C γ r n) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hc' := zero_lt_one.trans_le hc
  have he : (2*(R:ℝ)+1) * Real.log C ≤ (2*r+1) * scale n * Real.log C :=
    mul_le_mul_of_nonneg_right (by linarith only [hR,scale_ge_one hn]) (Real.log_nonneg hc)
  have hg' : ((2*r+1) * Real.log C + 1) * scale n ≤ γ * gap C γ r n := by
    have hg'' := mul_le_mul_of_nonneg_left (cutoff_lower n (gapCoeff C γ r)) hg.le
    rw [← mul_assoc, gapCoeff, mul_div_cancel₀ _ hg.ne'] at hg''
    exact hg''
  have hpow : C^(2*R+1) = Real.exp (((2*R+1:ℕ):ℝ) * Real.log C) := by
    rw [Real.exp_nat_mul, Real.exp_log hc']
  rw [remainder, hpow, ← Real.exp_log hn', ← Real.exp_add, ← Real.exp_add,
    Real.exp_le_one_iff]
  push_cast
  unfold scale at he hg'
  linarith only [he,hg']

def logConstant (B C γ r : ℝ) := 42 * B^2 * (2+r+gapCoeff C γ r)^4

theorem gap_total (hn : 1 ≤ n) (hc : 1 ≤ C) (hg : 0 < γ) (hr : 0 ≤ r)
    (hR : (R:ℝ) ≤ r * scale n) :
    42 * B^2 * n * (1 + (R:ℝ) + gap C γ r n)^4 ≤
      logConstant B C γ r * n * (1 + Real.log n)^4 := by
  have ht : 1 + (R:ℝ) + gap C γ r n ≤ (2+r+gapCoeff C γ r) * scale n := by
    unfold gap
    linarith only [hR, scale_ge_one hn, cutoff_upper hn (gapCoeff_pos hc hg hr).le]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 4)
    (by positivity : 0 ≤ 42 * B^2 * n)).trans_eq ?_
  rw [logConstant, scale]
  ring

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.scale_ge_one
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.scale_pos
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.cutoff_upper
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.cutoff_lower
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.cutoff_exp
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.gapCoeff_pos
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.gap_exp
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.gap_total
end XXZ.AnnalsGibbs.Gibbs.Centered
end
