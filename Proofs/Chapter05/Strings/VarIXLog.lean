import StringsIX.VarIXTail

/-! The logarithmic bound of Proposition m1, for the truncated sum and
then for the complete single pass.  The exponent 4 is for the squared
norm.  The bulk mean may be an external parameter in main_log_both,
or the series itself in Returns.truncated and Returns.full. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {δ a r : ℝ} {A : Translates} {z : ℕ → ℂ}

theorem main_log_both {X : (k : ℕ) → Fin (n-k) → Physical n} {μ : ℂ}
    (hn : 1 ≤ n) (hH : IsSelfAdjoint (H n))
    (hb : 0 ≤ B) (hc : 1 ≤ C) (hg : 0 < γ) (hr : 0 ≤ r) (h₂ : TwoPoint (H n) C γ)
    (h : ∀ k < R, Local (H n) k (X k) (z k) B C γ)
    (hR : (R:ℝ) ≤ r * scale n) (ht : (n:ℝ) * ‖(∑ k : Fin R, z k.val) - μ‖ ≤ B) :
    weighted (root H n) (mainTerm X R μ) ≤ logConstant B C γ r * n * (1+Real.log n)^4 ∧
    weighted (root H n) (mainTerm X R μ)ᴴ ≤ logConstant B C γ r * n * (1+Real.log n)^4 := by
  obtain ⟨hx,hy⟩ := main_both hn hH hb hc h₂ h (gap_exp hn hc hg hR) ht
  exact ⟨hx.trans (gap_total hn hc hg hr hR),hy.trans (gap_total hn hc hg hr hR)⟩

def truncatedCost (B C γ δ a : ℝ) := logConstant (seriesCost B δ) C γ (a+1)

theorem Returns.truncated (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) (h₂ : TwoPoint (H n) C γ)
    (ha : 0 ≤ a) (hp : 1 ≤ δ*a) :
    let Y := mainTerm (A n) (cutoff a n) (∑' k, z k)
    let U := truncatedCost B C γ δ a * n * (1+Real.log n)^4
    weighted (root H n) Y ≤ U ∧ weighted (root H n) Yᴴ ≤ U := by
  have he := seriesCost_ge hb hd
  have hc' : 0 ≤ C := zero_le_one.trans hc
  exact main_log_both hn (hH n) (hb.trans he) hc hg (by positivity : 0 ≤ a+1) h₂
    (fun k _ => (h.local_bound hH hb hd hc' hg h₁ n k).increase he)
    (cutoff_upper hn ha)
    (series_scaled hd hb (h.bulk hH hc' hg h₁) (cutoff_exp hn hd hp))

theorem error_square {S : Product.State} {E : Physical n} (hn : 1 ≤ n)
    (h : (n:ℝ)^3 * freeNorm S E ≤ B) :
    weighted (S n) E ≤ B^2 * n * (1+Real.log n)^4 := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ freeNorm S E := Real.sqrt_nonneg _
  have he := (le_mul_of_one_le_left hs (one_le_pow₀ (n:=3) hn')).trans h
  have he' := pow_le_pow_left₀ hs he 2
  rw [freeNorm,Real.sq_sqrt (weighted_nonneg _ _)] at he'
  exact (he'.trans (le_mul_of_one_le_right (sq_nonneg B) hn')).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (scale_ge_one hn)))

theorem restore {S : Product.State} {X Y : Physical n} {D : ℝ} (hn : 1 ≤ n)
    (h : weighted (S n) Y ≤ D * n * (1+Real.log n)^4)
    (he : (n:ℝ)^3 * freeNorm S (X-Y) ≤ B) :
    weighted (S n) X ≤ (2*D + 2*B^2) * n * (1+Real.log n)^4 := by
  have ht := weighted_add (S n) (X-Y) Y
  rw [sub_add_cancel] at ht
  exact ht.trans (by linarith only [h,error_square hn he])

def fullCost (B C γ δ a : ℝ) := 2 * truncatedCost B C γ δ a + 2 * B^2

theorem Returns.full (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) (h₂ : TwoPoint (H n) C γ)
    (ha : 0 ≤ a) (hp : 5 ≤ δ*a) :
    let Y := mainTerm (A n) n (∑' k, z k)
    let U := fullCost B C γ δ a * n * (1+Real.log n)^4
    weighted (root H n) Y ≤ U ∧ weighted (root H n) Yᴴ ≤ U := by
  obtain ⟨hx,hy⟩ := h.truncated hH hn hb hd hc hg h₁ h₂ ha (by linarith)
  obtain ⟨he,hf⟩ := freeNorm_tail_both h hb hd hn hp (∑' k, z k)
  rw [conjTranspose_sub] at hf
  exact ⟨restore hn hx he,restore hn hy hf⟩

theorem fullCost_nonneg (B C γ δ a : ℝ) : 0 ≤ fullCost B C γ δ a := by
  unfold fullCost truncatedCost logConstant
  positivity

theorem norm_of_square {S : Product.State} {Y : Physical n} {D : ℝ}
    (hd : 0 ≤ D) (h : weighted (S n) Y ≤ D * n * (1+Real.log n)^4) :
    freeNorm S Y ≤ Real.sqrt D * Real.sqrt n * (1+Real.log n)^2 := by
  refine (Real.sqrt_le_sqrt h).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ D*n), Real.sqrt_mul hd,
    show (1+Real.log n)^4 = ((1+Real.log n)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]

theorem Returns.norm_both (h : Returns H A B δ) (hH : ∀ n, IsSelfAdjoint (H n))
    (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (h₁ : OnePoint H A z C γ) (h₂ : TwoPoint (H n) C γ)
    (ha : 0 ≤ a) (hp : 5 ≤ δ*a) :
    let Y := mainTerm (A n) n (∑' k, z k)
    let U := Real.sqrt (fullCost B C γ δ a) * Real.sqrt n * (1+Real.log n)^2
    freeNorm (root H) Y ≤ U ∧ freeNorm (root H) Yᴴ ≤ U := by
  obtain ⟨hx,hy⟩ := h.full hH hn hb hd hc hg h₁ h₂ ha hp
  have hd' := fullCost_nonneg B C γ δ a
  exact ⟨norm_of_square hd' hx,norm_of_square hd' hy⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.main_log_both
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.truncated
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.error_square
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.restore
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.full
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.fullCost_nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.norm_of_square
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Returns.norm_both
end XXZ.AnnalsGibbs.Gibbs.Centered
end
