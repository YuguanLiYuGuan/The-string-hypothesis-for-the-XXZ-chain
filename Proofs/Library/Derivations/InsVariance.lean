import AFUFamily
import StringsIX.OppIXVarLimitTail

/-! Lemma 3.7, Step 2. Fixed-length translates, with boundary terms counted separately. -/
set_option maxHeartbeats 1400000
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
open XXZ.AnnalsGibbs.TBA.Bridge.Steps
open AnnalsGibbs
open Matrix Finset Product StringsIX StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (Both Aux diffF diffF_preserves atLength atLength_succ firstF prependId transport)
open AxPass

variable {n k m : ℕ} {B C γ D : ℝ} {H : Product.State} {X : Fin (n-k) → Physical n} {u d : ℂ}

/-- The sum of the connected correlations of equal-length windows.
The near pairs cost O(n(k+m)); the distant pairs together cost O(n). -/
theorem fixed_variance (hH : IsSelfAdjoint (H n)) (hc : 1 ≤ C)
    (h₂ : TwoPoint (H n) C γ) (h : Local (H n) k X u B C γ)
    (he : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1) :
    (connected (H n) (∑ i, X i) (∑ i, X i)).re ≤
      n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2) := by
  rw [connected_sum]
  simp only [Complex.re_sum]
  exact pair_sum (Gibbs.Centered.remainder_nonneg (zero_le_one.trans hc)) (Nat.sub_le _ _) he _
    (h.short_covariance hH) (fun i j => h.far_covariance (Nat.lt_succ_self k) hc h₂ i j)

/-- The error in the mean includes the two end intervals of length m,
the k missing translates and the finite-window error relative to d. -/
theorem bias (hH : IsSelfAdjoint (H n)) (hc : 1 ≤ C)
    (h : Local (H n) k X u B C γ) (he : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1)
    (hd : (n:ℝ) * ‖u-d‖ ≤ D) :
    ‖mean (H n) (∑ i, X i) - (n:ℂ)*d‖ ≤ (4 * m + (k:ℝ) + 1) * B + D := by
  have hb := (norm_nonneg _).trans h.bulk
  have hp : 0 ≤ Gibbs.Centered.remainder C γ (k+1) m := Gibbs.Centered.remainder_nonneg (zero_le_one.trans hc)
  rw [mean_sum]
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((n:ℂ)*u) _).trans (add_le_add ?_ ?_)
  · refine (boundary_difference hb hp (fun i => mean (H n) (X i)) h.bulk
      (fun i => (norm_state_trace hH _).trans (h.bound i))
      (h.far_mean (m:=m) (Nat.lt_succ_self k) hc)
      (show n-k + min k n = n by omega) he).trans ?_
    gcongr
    exact min_le_left _ _
  · rwa [← mul_sub,norm_mul,Complex.norm_natCast]

def windowCost (n k m : ℕ) (B D : ℝ) :=
  Real.sqrt (n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2)) + ((4 * m + (k:ℝ) + 1) * B + D)

theorem fixed_window_norm (hH : IsSelfAdjoint (H n)) (hc : 1 ≤ C)
    (h₂ : TwoPoint (H n) C γ) (h : Local (H n) k X u B C γ)
    (he : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1) (hd : (n:ℝ) * ‖u-d‖ ≤ D) :
    freeNorm (root H) ((∑ i, X i) - ((n:ℂ)*d) • 1) ≤ windowCost n k m B D := by
  rw [freeNorm, weighted_shift hH]
  let V := n * ((4 * ((k+m:ℕ):ℝ) + 3) * B^2)
  have hv : 0 ≤ V := by unfold V; positivity
  have hb := bias hH hc h he hd
  have hp := (norm_nonneg _).trans hb
  refine Real.sqrt_le_iff.mpr ⟨by unfold windowCost; positivity, ?_⟩
  refine (add_le_add (fixed_variance hH hc h₂ h he) (pow_le_pow_left₀ (norm_nonneg _) hb 2)).trans ?_
  change V + _ ≤ (Real.sqrt V + _)^2
  nlinarith only [Real.sq_sqrt hv,mul_nonneg (Real.sqrt_nonneg V) hp]

theorem window_both (hH : IsSelfAdjoint (H n)) (hc : 1 ≤ C)
    (h₂ : TwoPoint (H n) C γ) (h : Local (H n) k X u B C γ)
    (he : (n:ℝ) * Gibbs.Centered.remainder C γ (k+1) m ≤ 1) (hd : (n:ℝ) * ‖u-d‖ ≤ D) :
    Both (root H) ((∑ i, X i) - ((n:ℂ)*d) • 1) (windowCost n k m B D) := by
  refine ⟨fixed_window_norm hH hc h₂ h he hd, ?_⟩
  rw [conjTranspose_sub,conjTranspose_sum,conjTranspose_smul,conjTranspose_one,
      star_mul,star_natCast,mul_comm (star d)]
  refine fixed_window_norm hH hc h₂ (h.adjoint hH) he ?_
  rwa [← star_sub,norm_star]

#print axioms fixed_variance
#print axioms bias
#print axioms fixed_window_norm
#print axioms window_both
end XXZ.AnnalsGibbs.TBA.Bridge.Steps.Insertion
end

