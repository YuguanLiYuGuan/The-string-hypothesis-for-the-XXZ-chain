import StringsIX.VarIXTrace
import AnnalsGibbs.ShiftPaper

/-! The hypotheses in eq:cluster at one fixed volume.  An interval of
length k+1 starting at i has rightmost site i+k, with sites numbered
from zero.  All estimates use the noncommutative Gibbs functional. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {K : Physical n} {A : Fin (n-k) → Physical n} {z : ℂ}

/-- The second estimate, needed here only for pairs of equal lengths.
The parameter m counts sites strictly between the two intervals. -/
def TwoPoint (K : Physical n) (C γ : ℝ) : Prop :=
  ∀ (k m : ℕ) (i j : Fin (n-k)) (X Y : Physical n),
    ActsOn n i.val (i.val+k) X → ActsOn n j.val (j.val+k) Y →
    (i.val+k+m < j.val ∨ j.val+k+m < i.val) →
    ‖connected K X Y‖ ≤ C^(2*(k+1)+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*m)

theorem twoPoint_of_interval (h : IntervalDecay H) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ n, TwoPoint (H n) C γ := by
  obtain ⟨c,g,hc,hg,hh⟩ := h
  refine ⟨c,g,hc,hg,?_⟩
  intro n k m i j X Y hi hj hs
  have h := hh n i.val (i.val+k) j.val (j.val+k) m X Y
    (by omega) (by omega) (by omega) (by omega) hi hj hs
  rwa [show (i.val+k+1-i.val) + (j.val+k+1-j.val) + 1 = 2*(k+1)+1 by omega] at h

theorem twoPoint_free (h : UniformClustering) (b z Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ n, TwoPoint (freeExponent b z Δ n) C γ :=
  twoPoint_of_interval (intervalDecay_of_uniform h b z Δ)

/-- One-point bound and support of translates of a single observable.
The bulk mean z here corresponds to the interval length k+1. -/
structure Local (K : Physical n) (k : ℕ) (A : Fin (n-k) → Physical n)
    (z : ℂ) (B C γ : ℝ) : Prop where
  support : ∀ i, ActsOn n i.val (i.val+k) (A i)
  bound : ∀ i, ‖A i‖ ≤ B
  bulk : ‖z‖ ≤ B
  boundary : ∀ (m : ℕ) (i : Fin (n-k)), m ≤ i.val → i.val + m < n-k →
    ‖mean K (A i) - z‖ ≤ C^(k+2) * ‖A i‖ * Real.exp (-γ*m)

theorem Local.adjoint (h : Local K k A z B C γ) (hK : IsSelfAdjoint K) :
    Local K k (fun i => (A i)ᴴ) (star z) B C γ := by
  refine ⟨fun i => acts_adjoint (h.support i),?_,?_,?_⟩
  · intro i
    rw [Matrix.l2_opNorm_conjTranspose]
    exact h.bound i
  · rw [norm_star]
    exact h.bulk
  · intro m i hi hj
    rw [mean_star hK, ← star_sub, norm_star, Matrix.l2_opNorm_conjTranspose]
    exact h.boundary m i hi hj

theorem Local.enlarge {D δ : ℝ} (h : Local K k A z B C γ)
    (hc : 0 ≤ C) (hd : C ≤ D) (hg : δ ≤ γ) : Local K k A z B D δ := by
  refine ⟨h.support,h.bound,h.bulk,?_⟩
  intro m i hi hj
  refine (h.boundary m i hi hj).trans ?_
  have hd' := hc.trans hd
  gcongr

theorem TwoPoint.enlarge {D δ : ℝ} (h : TwoPoint K C γ)
    (hc : 0 ≤ C) (hd : C ≤ D) (hg : δ ≤ γ) : TwoPoint K D δ := by
  intro k m i j X Y hi hj hs
  refine (h k m i j X Y hi hj hs).trans ?_
  have hd' := hc.trans hd
  gcongr

def remainder (C γ : ℝ) (R m : ℕ) : ℝ :=
  C^(2*R+1) * Real.exp (-γ*m)

theorem remainder_nonneg (hc : 0 ≤ C) : 0 ≤ remainder C γ R m := by
  unfold remainder
  positivity

theorem Local.far_mean (h : Local K k A z B C γ) (hk : k < R)
    (hc : 1 ≤ C) (i : Fin (n-k)) (hi : m ≤ i.val) (hj : i.val + m < n-k) :
    ‖mean K (A i) - z‖ ≤ remainder C γ R m * B := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h.bulk
  have hc' : 0 ≤ C := by linarith
  refine (h.boundary m i hi hj).trans ?_
  rw [remainder, mul_right_comm _ (Real.exp _)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_right₀ hc (by omega))
    (h.bound i) (norm_nonneg _) (by positivity)) (Real.exp_pos _).le

theorem Local.far_covariance (h : Local K k A z B C γ) (hk : k < R)
    (hc : 1 ≤ C) (h₂ : TwoPoint K C γ) (i j : Fin (n-k))
    (hs : i.val+(k+m) < j.val ∨ j.val+(k+m) < i.val) :
    (connected K (A i) (A j)).re ≤ remainder C γ R m * B^2 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h.bulk
  have hc' : 0 ≤ C := by linarith
  refine (Complex.re_le_norm _).trans ((h₂ k m i j (A i) (A j)
    (h.support i) (h.support j) (by omega)).trans ?_)
  rw [remainder, mul_right_comm _ (Real.exp _), sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul (pow_le_pow_right₀ hc (by omega))
    (h.bound i) (norm_nonneg _) (by positivity)) (h.bound j) (norm_nonneg _) (by positivity)

theorem Local.short_covariance (h : Local K k A z B C γ) (hK : IsSelfAdjoint K)
    (i j : Fin (n-k)) : (connected K (A i) (A j)).re ≤ 2 * B^2 := by
  have hb : 0 ≤ B := (norm_nonneg _).trans h.bulk
  refine (Complex.re_le_norm _).trans ((norm_connected_le hK _ _).trans ?_)
  rw [sq, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (h.bound i) (by norm_num))
    (h.bound j) (norm_nonneg _) (by positivity)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.twoPoint_of_interval
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.twoPoint_free
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.adjoint
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.enlarge
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.TwoPoint.enlarge
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.remainder_nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.far_mean
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.far_covariance
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.short_covariance
end XXZ.AnnalsGibbs.Gibbs.Centered
end
