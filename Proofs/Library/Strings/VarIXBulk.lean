import StringsIX.VarIXLocal
import StringsIX.VarIXSeries

/-! At each fixed set of thermodynamic parameters we may take longer and
longer auxiliary volumes with the same parameters.  This transfers local
free-end decay to the bulk mean.  No uniformity in a change of parameters
is inferred from a pointwise assertion. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {δ : ℝ}

theorem mean_le_freeNorm (hH : IsSelfAdjoint (H n)) (A : Physical n) :
    ‖mean (H n) A‖ ≤ freeNorm (root H) A := by
  apply Real.le_sqrt_of_sq_le
  have hz := weighted_shift hH A 0
  have hc := weighted_shift hH A (mean (H n) A)
  have hp := weighted_nonneg (root H n) (A - mean (H n) A • 1)
  simp only [zero_smul,sub_zero,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),
    add_zero] at hz hc
  linarith only [hz,hc,hp]

theorem exp_decay (D : ℝ) (hg : 0 < γ) :
    Tendsto (fun m : ℕ => D * Real.exp (-γ*m)) atTop (𝓝 0) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hg))
  simpa only [mul_comm (-γ), Real.exp_nat_mul, mul_zero] using he.const_mul D

/-- A family of translates at all lengths and volumes. -/
abbrev Translates := (n k : ℕ) → Fin (n-k) → Physical n

/-- First inequality of eq:cluster for the observables in this pass. -/
def OnePoint (H : Product.State) (A : Translates) (z : ℕ → ℂ) (C γ : ℝ) : Prop :=
  ∀ (n k m : ℕ) (i : Fin (n-k)), m ≤ i.val → i.val + m < n-k →
    ‖mean (H n) (A n k i) - z k‖ ≤ C^(k+2) * ‖A n k i‖ * Real.exp (-γ*m)

variable {A : Translates} {z : ℕ → ℂ}

theorem bulk_decay (hc : 0 ≤ C) (hg : 0 < γ)
    (hH : ∀ n, IsSelfAdjoint (H n)) (h₁ : OnePoint H A z C γ)
    (hu : ∀ n k i, ‖A n k i‖ ≤ B)
    (hd : ∀ n k i, freeNorm (root H) (A n k i) ≤ B * Real.exp (-δ*k))
    (k : ℕ) : ‖z k‖ ≤ B * Real.exp (-δ*k) := by
  have ht := (exp_decay (C^(k+2) * B) hg).const_add (B * Real.exp (-δ*k))
  rw [add_zero] at ht
  refine ge_of_tendsto ht (Eventually.of_forall ?_)
  intro m
  let n := k + m + m + 1
  let i : Fin (n-k) := ⟨m, by unfold n; omega⟩
  have hm := (mean_le_freeNorm (hH n) (A n k i)).trans (hd _ _ _)
  have he := h₁ n k m i le_rfl (by change m + m < n-k; unfold n; omega)
  rw [norm_sub_rev] at he
  have hb := he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hu _ _ _) (pow_nonneg hc _)) (Real.exp_pos _).le)
  exact (norm_le_norm_add_norm_sub' (z k) (mean (H n) (A n k i))).trans (add_le_add hm hb)

theorem Local.increase {K : Physical n} {X : Fin (n-k) → Physical n} {u : ℂ}
    (h : Local K k X u B C γ) {D : ℝ} (hb : B ≤ D) : Local K k X u D C γ :=
  ⟨h.support, fun i => (h.bound i).trans hb, h.bulk.trans hb, h.boundary⟩

/-- The bounds before applying exponential clustering.  The adjoint
estimate for the free-end norm is independent of that for A. -/
structure Returns (H : Product.State) (A : Translates) (B δ : ℝ) : Prop where
  support : ∀ n k i, ActsOn n i.val (i.val+k) (A n k i)
  bound : ∀ n k i, ‖A n k i‖ ≤ B
  decay : ∀ n k i, freeNorm (root H) (A n k i) ≤ B * Real.exp (-δ*k)
  adjoint : ∀ n k i, freeNorm (root H) (A n k i)ᴴ ≤ B * Real.exp (-δ*k)

theorem Returns.bulk (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hc : 0 ≤ C) (hg : 0 < γ) (h₁ : OnePoint H A z C γ) (k : ℕ) :
    ‖z k‖ ≤ B * Real.exp (-δ*k) :=
  bulk_decay hc hg hH h₁ h.bound h.decay k

theorem Returns.local_bound (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hd : 0 < δ) (hc : 0 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) (n k : ℕ) : Local (H n) k (A n k) (z k) B C γ := by
  refine ⟨h.support n k,h.bound n k,(h.bulk hH hc hg h₁ k).trans ?_,h₁ n k⟩
  exact mul_le_of_le_one_right hb (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le) (Nat.cast_nonneg _)))

theorem Returns.summable (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hd : 0 < δ) (hc : 0 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) : Summable z :=
  series_summable hd (h.bulk hH hc hg h₁)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.mean_le_freeNorm
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.exp_decay
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.bulk_decay
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Local.increase
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.bulk
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.local_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.summable
end XXZ.AnnalsGibbs.Gibbs.Centered
end
