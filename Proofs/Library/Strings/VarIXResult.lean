import StringsIX.VarIXLog
import StringsIX.VarIXCut

/-! Proposition m1, the estimate for the single sum of local returns.
This part concerns the free-end Gibbs state before conditioning.  The
one-point hypothesis is required at the current field on all auxiliary
volumes.  The two-point hypothesis is required only at the target volume.
The displayed constant is independent of that volume. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {b w Δ J δ : ℝ} {z : ℕ → ℂ} {A : Translates}
variable {X : (k : ℕ) → Physical (k+1)}

def passCost (B C γ δ J : ℝ) :=
  fullCost ((1+cutConstant J)*B) C γ δ (5/δ)

theorem passCost_nonneg (B C γ δ J : ℝ) : 0 ≤ passCost B C γ δ J :=
  fullCost_nonneg _ _ _ _ _

/-- Estimate for any choice of translates meeting Inserted. -/
theorem xxz_weighted (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ)
    (hc : 1 ≤ C) (hg : 0 < γ) (hj : 16 * Bond.size b w Δ ≤ J)
    (hX : LocalReturns (freeExponent b w Δ) X B δ)
    (ha : ∀ (N k : ℕ) (i : Fin (N-k)), Inserted k (X k) i.val (A N k i))
    (h₁ : OnePoint (freeExponent b w Δ) A z C γ)
    (h₂ : TwoPoint (freeExponent b w Δ n) C γ) :
    let S := root (freeExponent b w Δ) n
    let Y := mainTerm (A n) n (∑' k, z k)
    let U := passCost B C γ δ J * n * (1+Real.log n)^4
    weighted S Y ≤ U ∧ weighted S Yᴴ ≤ U := by
  have hj' := cutConstant_pos J
  exact (hX.xxz hb hj ha).full (free_self b w Δ) hn (by positivity) hd hc hg h₁ h₂
    (by positivity : 0 ≤ 5/δ) (mul_div_cancel₀ (5:ℝ) hd.ne').symm.le

/-- Return of length k+1, translated over precisely n-k positions, and
the full bulk mean subtracted once at each of the n sites. -/
def pass (r : Bool) (X : (k : ℕ) → Physical (k+1)) (z : ℕ → ℂ) (n : ℕ) :=
  mainTerm (translates r X n) n (∑' k, z k)

theorem xxz_norm (r : Bool) (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ)
    (hc : 1 ≤ C) (hg : 0 < γ) (hj : 16 * Bond.size b w Δ ≤ J)
    (hX : LocalReturns (freeExponent b w Δ) X B δ)
    (h₁ : OnePoint (freeExponent b w Δ) (translates r X) z C γ)
    (h₂ : TwoPoint (freeExponent b w Δ n) C γ) :
    let S := root (freeExponent b w Δ)
    let U := Real.sqrt (passCost B C γ δ J) * Real.sqrt n * (1+Real.log n)^2
    freeNorm S (pass r X z n) ≤ U ∧ freeNorm S (pass r X z n)ᴴ ≤ U := by
  obtain ⟨hx,hy⟩ := xxz_weighted hn hb hd hc hg hj hX (translates_inserted r X) h₁ h₂
  have hp := passCost_nonneg B C γ δ J
  exact ⟨norm_of_square hp hx,norm_of_square hp hy⟩

/-- At fixed parameters the project's UniformClustering hypothesis
supplies the second estimate.  Its constants can be different from
the constants in the first estimate. -/
theorem xxz_fixed (r : Bool) (h : UniformClustering)
    (hb : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (hX : LocalReturns (freeExponent b w Δ) X B δ)
    (h₁ : OnePoint (freeExponent b w Δ) (translates r X) z C γ) :
    Summable z ∧ ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n →
      let S := root (freeExponent b w Δ) n
      let Y := pass r X z n
      weighted S Y ≤ D * n * (1+Real.log n)^4 ∧
      weighted S Yᴴ ≤ D * n * (1+Real.log n)^4 := by
  obtain ⟨E,β,he,hβ,h₂⟩ := twoPoint_free h b w Δ
  let J := 16 * Bond.size b w Δ
  have hj : 16 * Bond.size b w Δ ≤ J := le_rfl
  have hx := hX.xxz hb hj (translates_inserted r X)
  have hs := hx.summable (free_self b w Δ) hd (zero_le_one.trans hc) hg h₁
  let D := passCost B (max C E) (min γ β) δ J
  have hD : 0 ≤ D := passCost_nonneg _ _ _ _ _
  refine ⟨hs,D+1,by positivity,?_⟩
  intro n hn
  have hc' : 1 ≤ max C E := hc.trans (le_max_left _ _)
  have hg' := lt_min hg hβ
  have h₁' := h₁.enlarge (zero_le_one.trans hc) (le_max_left C E) (min_le_left γ β)
  have h₂' := (h₂ n).enlarge (zero_le_one.trans he) (le_max_right C E) (min_le_right γ β)
  obtain ⟨hu,hv⟩ := xxz_weighted hn hb hd hc' hg' hj hX (translates_inserted r X) h₁' h₂'
  have hh : D * n * (1+Real.log n)^4 ≤ (D+1) * n * (1+Real.log n)^4 := by
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  exact ⟨hu.trans hh,hv.trans hh⟩

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.passCost_nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_weighted
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_norm
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_fixed
end XXZ.AnnalsGibbs.Gibbs.Centered
end
