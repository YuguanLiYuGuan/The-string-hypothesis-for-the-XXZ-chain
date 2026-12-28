import StringsIX.OppIXVarDecay
import StringsIX.OppIXVarMean
import StringsIX.CoreNorm

/-! A bound on the weights of the Gibbs covariance, followed by
the common interpolation estimate for means and covariances.
The thermal Cauchy inequality is needed only in its real form. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open Centered Centered.Cluster
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 420000
variable {b w z Δ B C γ δ J D : ℝ} {H : Product.State} {n k : ℕ}
  {X : (k : ℕ) → Physical (k+1)} {r : Bool}

variable {A Y : Physical n} {d : ℕ} {x : ℝ}

theorem cross_real (hH : IsSelfAdjoint (H n)) (A Y : Physical n) :
    2 * (mean (H n) (Aᴴ * Y)).re ≤
      freeNorm (Gibbs.root H) A ^ 2 + freeNorm (Gibbs.root H) Y ^ 2 := by
  have hh : (mean (H n) (Yᴴ * A)).re = (mean (H n) (Aᴴ * Y)).re := by
    rw [← Complex.conj_re (mean (H n) (Aᴴ * Y)), ← Complex.star_def,
      ← mean_star hH, conjTranspose_mul, conjTranspose_conjTranspose]
  have h := weighted_nonneg (Gibbs.root H n) (A - Y)
  simp only [mean] at hh ⊢
  simp only [freeNorm,Real.sq_sqrt (weighted_nonneg _ _)]
  simp only [weighted_trace,root_eq _ hH,
    conjTranspose_sub,Matrix.sub_mul,Matrix.mul_sub,trace_sub,Complex.sub_re,hh] at h ⊢
  linarith only [h]

theorem connected_decay (hH : IsSelfAdjoint (H n)) (hb : 0 ≤ B)
    (ha : freeNorm (Gibbs.root H) A ≤ B) (hy : freeNorm (Gibbs.root H) Y ≤ B) :
    (connected (H n) A Y).re ≤ 2 * B^2 := by
  have hx : (mean (H n) (Aᴴ * Y)).re ≤ B^2 := by
    have hp : 0 ≤ freeNorm (Gibbs.root H) A := Real.sqrt_nonneg _
    have hq : 0 ≤ freeNorm (Gibbs.root H) Y := Real.sqrt_nonneg _
    linarith only [cross_real hH A Y,pow_le_pow_left₀ hp ha 2,pow_le_pow_left₀ hq hy 2]
  have hm : ‖mean (H n) Aᴴ * mean (H n) Y‖ ≤ B^2 := by
    rw [norm_mul,mean_star hH,norm_star,sq]
    exact mul_le_mul ((mean_le_freeNorm hH A).trans ha) ((mean_le_freeNorm hH Y).trans hy)
      (norm_nonneg _) hb
  rw [connected,Complex.sub_re]
  change (mean (H n) (Aᴴ*Y)).re - (mean (H n) Aᴴ * mean (H n) Y).re ≤ _
  have hp := (Complex.re_le_norm (-(mean (H n) Aᴴ * mean (H n) Y)))
  rw [Complex.neg_re,norm_neg] at hp
  linarith only [hx,hp,hm]

def corrRate (C γ δ : ℝ) := jointRate (2*Real.log C+γ) γ δ
def corrCost (B C γ : ℝ) := 2 * C^3 * B * Real.exp γ

theorem corrRate_pos (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) :
    0 < corrRate C γ δ :=
  jointRate_pos (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hc)) hg.le) hg hd

theorem corrCost_ge (hc : 1 ≤ C) (hg : 0 < γ) (hb : 0 ≤ B) :
    2 * B ≤ corrCost B C γ := by
  have hp := one_le_pow₀ (n:=3) hc
  have hq := Real.one_le_exp_iff.mpr hg.le
  calc
    _ = 2 * 1 * B * 1 := by ring
    _ ≤ corrCost B C γ := by unfold corrCost; gcongr

theorem interpolate_block (hc : 1 ≤ C) (hg : 0 < γ) (hd : 0 < δ) (hb : 0 ≤ B)
    (h₁ : x ≤ 2 * B * Real.exp (-δ*k))
    (h₂ : k < d → x ≤ C^(2*(k+1)+1) * B * Real.exp (-γ * ((d-(k+1) : ℕ):ℝ))) :
    x ≤ corrCost B C γ * Real.exp (-(δ/2)*k) * Real.exp (-corrRate C γ δ * d) := by
  let α := 2*Real.log C+γ
  have hα : γ ≤ α := le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.log_nonneg hc))
  have hB := corrCost_ge hc hg hb
  have hp : 0 ≤ corrCost B C γ := le_trans (by positivity) hB
  refine length_distance (hg.le.trans hα) hg hd hp
    (h₁.trans (mul_le_mul_of_nonneg_right hB (Real.exp_pos _).le)) ?_
  by_cases h : k < d
  · have hC : 0 < C := lt_of_lt_of_le zero_lt_one hc
    have hpow : C^(2*k) = Real.exp (2*k*Real.log C) := by
      simpa only [Nat.cast_mul,Nat.cast_ofNat,Real.exp_log hC] using
        (Real.exp_nat_mul (Real.log C) (2*k)).symm
    have hs : Real.exp (2*k*Real.log C) * Real.exp (-γ*((d-(k+1) : ℕ):ℝ)) =
        Real.exp γ * Real.exp (α*k-γ*d) := by
      rw [← Real.exp_add, ← Real.exp_add, Nat.cast_sub h, Nat.cast_succ]
      congr 1
      unfold α
      ring
    refine (h₂ h).trans ?_
    rw [show 2*(k+1)+1 = 2*k+3 by omega, pow_add, hpow]
    calc
      _ = C^3 * B * (Real.exp (2*k*Real.log C) * Real.exp (-γ*((d-(k+1) : ℕ):ℝ))) := by ring
      _ = C^3 * B * Real.exp γ * Real.exp (α*k-γ*d) := by rw [hs]; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        unfold corrCost
        linarith only [show 0 ≤ C^3 * B * Real.exp γ by positivity]
  have he : Real.exp (-δ*k) ≤ Real.exp (α*k - γ*d) := by
    apply Real.exp_le_exp.mpr
    refine (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _)).trans
      (sub_nonneg.mpr ?_)
    exact mul_le_mul hα (Nat.cast_le.mpr (le_of_not_gt h)) (Nat.cast_nonneg _) (hg.le.trans hα)
  exact h₁.trans (mul_le_mul hB he (Real.exp_pos _).le hp)

#print axioms XXZ.StringsIX.Resonance.Model.cross_real
#print axioms XXZ.StringsIX.Resonance.Model.connected_decay
#print axioms XXZ.StringsIX.Resonance.Model.corrRate_pos
#print axioms XXZ.StringsIX.Resonance.Model.corrCost_ge
#print axioms XXZ.StringsIX.Resonance.Model.interpolate_block
end XXZ.StringsIX.Resonance.Model
end
