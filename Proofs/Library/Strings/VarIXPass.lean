import StringsIX.VarIXCount
import StringsIX.VarIXLocal

/-! The truncated single-pass estimate for both orientations.  We use
the finite Cauchy inequality over lengths. Consequently the covariance
estimate is used only at two translates of the same length. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {A : (k : ℕ) → Fin (n-k) → Physical n} {z : ℕ → ℂ} {μ : ℂ}

theorem one_length {X : Fin (n-k) → Physical n} {u : ℂ}
    (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n)) (hk : k < R)
    (hc : 1 ≤ C) (h₂ : TwoPoint (H n) C γ) (h : Local (H n) k X u B C γ)
    (he : (n:ℝ) * remainder C γ R m ≤ 1) :
    weighted (root H n) ((∑ i, X i) - ((n:ℂ)*u) • 1) ≤
      20 * n * (1 + (R:ℝ) + m)^2 * B^2 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h.bulk
  have hp : 0 ≤ remainder C γ R m := remainder_nonneg (by linarith)
  rw [weighted_translates hH]
  refine combine_single hn hk.le hb ?_ ?_ (norm_nonneg _)
  · exact pair_sum hp (Nat.sub_le _ _) he _ (h.short_covariance hH)
      (fun i j => h.far_covariance hk hc h₂ i j)
  · have hs : n-k + min k n = n := by omega
    refine (boundary_difference hb hp (fun i => mean (H n) (X i)) h.bulk
      (fun i => (norm_state_trace hH _).trans (h.bound i)) (h.far_mean (m:=m) hk hc)
      hs he).trans ?_
    gcongr
    exact min_le_left _ _

def mainTerm (A : (k : ℕ) → Fin (n-k) → Physical n) (R : ℕ) (μ : ℂ) :
    Physical n :=
  (∑ k : Fin R, ∑ i, A k.val i) - ((n:ℂ)*μ) • 1

theorem mainTerm_decomposition (A : (k : ℕ) → Fin (n-k) → Physical n)
    (z : ℕ → ℂ) (R : ℕ) (μ : ℂ) :
    mainTerm A R μ =
      (∑ k : Fin R, ((∑ i, A k.val i) - ((n:ℂ)*z k.val) • 1)) +
        ((n:ℂ)*((∑ k : Fin R, z k.val) - μ)) • 1 := by
  rw [mainTerm, sum_sub_distrib, ← Finset.sum_smul, ← Finset.mul_sum,
    mul_sub, sub_smul]
  abel

theorem mainTerm_adjoint (A : (k : ℕ) → Fin (n-k) → Physical n) (R : ℕ) (μ : ℂ) :
    (mainTerm A R μ)ᴴ = mainTerm (fun k i => (A k i)ᴴ) R (star μ) := by
  simp only [mainTerm, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sum, star_mul, star_natCast, mul_comm (star μ)]

theorem partial_sum (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n))
    (hc : 1 ≤ C) (h₂ : TwoPoint (H n) C γ)
    (h : ∀ k < R, Local (H n) k (A k) (z k) B C γ)
    (he : (n:ℝ) * remainder C γ R m ≤ 1) :
    weighted (root H n)
      (∑ k : Fin R, ((∑ i, A k.val i) - ((n:ℂ)*z k.val) • 1)) ≤
      20 * n * (1 + (R:ℝ) + m)^4 * B^2 := by
  refine (weighted_sum _ _ (fun k => one_length hn hH k.isLt hc h₂
    (h k.val k.isLt) he)).trans ?_
  rw [Fintype.card_fin]
  have hr : (R:ℝ) ≤ 1 + (R:ℝ) + m := by
    linarith only [Nat.cast_nonneg (α:=ℝ) m]
  calc
    _ ≤ (1 + (R:ℝ) + m)^2 * (20 * n * (1 + (R:ℝ) + m)^2 * B^2) := by
      gcongr
    _ = _ := by ring

theorem main_bound (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hc : 1 ≤ C) (h₂ : TwoPoint (H n) C γ)
    (h : ∀ k < R, Local (H n) k (A k) (z k) B C γ)
    (he : (n:ℝ) * remainder C γ R m ≤ 1)
    (ht : (n:ℝ) * ‖(∑ k : Fin R, z k.val) - μ‖ ≤ B) :
    weighted (root H n) (mainTerm A R μ) ≤
      42 * B^2 * n * (1 + (R:ℝ) + m)^4 := by
  rw [mainTerm_decomposition A z]
  refine (weighted_add _ _ _).trans ?_
  rw [weighted_scalar hH, norm_mul, Complex.norm_natCast]
  have hs := partial_sum hn hH hc h₂ h he
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr : 1 ≤ 1+(R:ℝ)+m := by
    linarith only [Nat.cast_nonneg (α:=ℝ) R, Nat.cast_nonneg (α:=ℝ) m]
  have hy := (pow_le_pow_left₀ (by positivity) ht 2).trans
    (le_mul_of_one_le_left (pow_nonneg hb 2) (one_le_mul_of_one_le_of_one_le hn'
      (one_le_pow₀ (n:=4) hr)))
  linarith only [hs,hy]

theorem main_both (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hc : 1 ≤ C) (h₂ : TwoPoint (H n) C γ)
    (h : ∀ k < R, Local (H n) k (A k) (z k) B C γ)
    (he : (n:ℝ) * remainder C γ R m ≤ 1)
    (ht : (n:ℝ) * ‖(∑ k : Fin R, z k.val) - μ‖ ≤ B) :
    weighted (root H n) (mainTerm A R μ) ≤ 42 * B^2 * n * (1 + (R:ℝ) + m)^4 ∧
    weighted (root H n) (mainTerm A R μ)ᴴ ≤ 42 * B^2 * n * (1 + (R:ℝ) + m)^4 := by
  refine ⟨main_bound hn hH hb hc h₂ h he ht,?_⟩
  rw [mainTerm_adjoint]
  refine main_bound (z:=fun k => star (z k)) hn hH hb hc h₂
    (fun k hk => (h k hk).adjoint hH) he ?_
  rw [← star_sum, ← star_sub, norm_star]
  exact ht

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.one_length
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mainTerm_decomposition
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mainTerm_adjoint
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.partial_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.main_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.main_both
end XXZ.AnnalsGibbs.Gibbs.Centered
end
