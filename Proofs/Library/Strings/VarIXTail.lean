import StringsIX.VarIXPass
import StringsIX.VarIXBulk
import StringsIX.VarIXGap

/-! Omitting all returns longer than R.  This estimate does not need
clustering.  Two finite Cauchy inequalities cost n² in norm, so
n⁵ exp(-δ R) ≤ 1 suffices for the stated n⁻³ error. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {δ a : ℝ} {A : Translates} {μ : ℂ}

theorem cutoff_pow (hn : 1 ≤ n) (hδ : 0 < δ) (p : ℕ) (ha : (p:ℝ) ≤ δ * a) :
    (n:ℝ)^p * Real.exp (-δ * cutoff a n) ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs := mul_le_mul_of_nonneg_right ha (scale_pos hn).le
  have hh := mul_le_mul_of_nonneg_left (cutoff_lower n a) hδ.le
  rw [← Real.exp_log hn', ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_one_iff]
  unfold scale at hs hh
  linarith only [hs,hh,Nat.cast_nonneg (α:=ℝ) p]

theorem truncate_sum (X : (k : ℕ) → Fin (n-k) → Physical n) (R : ℕ) :
    (∑ k : Fin R, ∑ i, X k.val i) =
      (∑ k : Fin n, if k.val < R then (∑ i, X k.val i) else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => ∑ i, X k i),
    Fin.sum_univ_eq_sum_range (fun k => if k < R then (∑ i, X k i) else 0), ← sum_filter]
  symm
  refine sum_subset (fun k hk => mem_range.mpr (mem_filter.mp hk).2) ?_
  intro k hk hm
  have h : n ≤ k := le_of_not_gt (fun h =>
    hm (mem_filter.mpr ⟨mem_range.mpr h,mem_range.mp hk⟩))
  exact sum_eq_zero fun i _ => False.elim (by have := i.isLt; omega)

theorem truncate_diff (X : (k : ℕ) → Fin (n-k) → Physical n) (R : ℕ) (μ : ℂ) :
    mainTerm X n μ - mainTerm X R μ =
      ∑ k : Fin n, if R ≤ k.val then (∑ i, X k.val i) else 0 := by
  rw [mainTerm, mainTerm, sub_sub_sub_cancel_right, truncate_sum X R, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k.val < R
  · simp [h,not_le.mpr h]
  simp [h,le_of_not_gt h]

theorem freeNorm_sum {N : ℕ} (S : Product.State) (X : Fin N → Physical n) (hb : 0 ≤ B)
    (h : ∀ i, freeNorm S (X i) ≤ B) : freeNorm S (∑ i, X i) ≤ N * B := by
  have he (i : Fin N) : weighted (S n) (X i) ≤ B^2 := by
    have hi := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h i) 2
    rwa [Real.sq_sqrt (weighted_nonneg _ _)] at hi
  apply Real.sqrt_le_iff.mpr
  rw [mul_pow]
  exact ⟨by positivity,by simpa only [Fintype.card_fin] using weighted_sum (S n) X he⟩

theorem freeNorm_tail (S : Product.State) (X : (k : ℕ) → Fin (n-k) → Physical n)
    (hb : 0 ≤ B) (hd : 0 < δ)
    (h : ∀ k i, freeNorm S (X k i) ≤ B * Real.exp (-δ*k)) (R : ℕ) (μ : ℂ) :
    freeNorm S (mainTerm X n μ - mainTerm X R μ) ≤
      (n:ℝ)^2 * B * Real.exp (-δ*R) := by
  rw [truncate_diff, sq]
  simp only [mul_assoc]
  apply freeNorm_sum S _ (by positivity)
  intro k
  split_ifs with hk
  · refine (freeNorm_sum S _ (show 0 ≤ B * Real.exp (-δ*R) by positivity) ?_).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (by positivity))
    intro i
    refine (h k.val i).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hb)
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hk) (neg_nonpos.mpr hd.le)
  · have hz : freeNorm S (0 : Physical n) = 0 := by simp [freeNorm,weighted,square]
    rw [hz]
    positivity

theorem freeNorm_tail_both (h : Returns H A B δ) (hb : 0 ≤ B) (hd : 0 < δ)
    (hn : 1 ≤ n) (ha : 5 ≤ δ*a) (μ : ℂ) :
    let E := mainTerm (A n) n μ - mainTerm (A n) (cutoff a n) μ
    (n:ℝ)^3 * freeNorm (root H) E ≤ B ∧
    (n:ℝ)^3 * freeNorm (root H) Eᴴ ≤ B := by
  dsimp only
  have hp := cutoff_pow hn hd 5 (by simpa using ha)
  have he : (n:ℝ)^3 * ((n:ℝ)^2 * B * Real.exp (-δ*cutoff a n)) ≤ B := by
    linarith only [mul_le_mul_of_nonneg_right hp hb]
  constructor
  · exact (mul_le_mul_of_nonneg_left
      (freeNorm_tail (root H) (A n) hb hd (h.decay n) _ _) (by positivity)).trans he
  · rw [conjTranspose_sub,mainTerm_adjoint,mainTerm_adjoint]
    exact (mul_le_mul_of_nonneg_left
      (freeNorm_tail (root H) (fun k i => (A n k i)ᴴ) hb hd (h.adjoint n) _ _)
      (by positivity)).trans he

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.cutoff_pow
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.truncate_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.truncate_diff
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.freeNorm_sum
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.freeNorm_tail
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.freeNorm_tail_both
end XXZ.AnnalsGibbs.Gibbs.Centered
end
