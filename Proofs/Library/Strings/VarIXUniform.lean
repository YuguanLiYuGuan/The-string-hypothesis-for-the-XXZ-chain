import StringsIX.VarIXResult

/-! A single constant along a sequence of fields. Only the interaction
size is bounded by compactness. The two clustering estimates and the
decay of the individual returns are required with common constants. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass Bond
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n N m R k : ℕ} {B C γ : ℝ} {H : Product.State}
variable {δ J b w Δ : ℝ} {X : (k : ℕ) → Physical (k+1)}
variable {A : Translates} {z : ℕ → ℂ}

theorem truncatedCost_le (B C γ δ a : ℝ) :
    truncatedCost B C γ δ a ≤ fullCost B C γ δ a := by
  have hp : 0 ≤ truncatedCost B C γ δ a := by
    unfold truncatedCost logConstant
    positivity
  unfold fullCost
  linarith only [hp,sq_nonneg B]

/-- Both estimates use the same constant. R is the logarithmic cutoff
or the full volume. -/
theorem xxz_at_length (hn : 1 ≤ n) (hb : 0 ≤ B) (hd : 0 < δ)
    (hc : 1 ≤ C) (hg : 0 < γ) (hj : 16 * Bond.size b w Δ ≤ J)
    (hX : LocalReturns (freeExponent b w Δ) X B δ)
    (ha : ∀ (N k : ℕ) (i : Fin (N-k)), Inserted k (X k) i.val (A N k i))
    (h₁ : OnePoint (freeExponent b w Δ) A z C γ)
    (h₂ : TwoPoint (freeExponent b w Δ n) C γ)
    (hr : R = cutoff (5/δ) n ∨ R = n) :
    let S := root (freeExponent b w Δ) n
    let Y := mainTerm (A n) R (∑' k, z k)
    let U := passCost B C γ δ J * n * (1+Real.log n)^4
    weighted S Y ≤ U ∧ weighted S Yᴴ ≤ U := by
  rcases hr with rfl|rfl
  · have hj' := cutConstant_pos J
    have hh : 1 ≤ δ*(5/δ) := by rw [mul_div_cancel₀ _ hd.ne']; norm_num
    obtain ⟨hu,hv⟩ := (hX.xxz hb hj ha).truncated (free_self b w Δ) hn
      (by positivity) hd hc hg h₁ h₂ (by positivity) hh
    have hl := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (truncatedCost_le ((1+cutConstant J)*B) C γ δ (5/δ)) (Nat.cast_nonneg n))
      (by positivity : 0 ≤ (1+Real.log n)^4)
    exact ⟨hu.trans hl,hv.trans hl⟩
  · exact xxz_weighted hn hb hd hc hg hj hX ha h₁ h₂

section Family
variable {T : Type} [TopologicalSpace T] [CompactSpace T]
  {coupling field anisotropy : T → ℝ} {t : ℕ → T}
  {O : ℕ → (k : ℕ) → Physical (k+1)} {U : ℕ → Translates} {u : ℕ → ℕ → ℂ}

def family (coupling field anisotropy : T → ℝ) (t : ℕ → T) (n : ℕ) :=
  freeExponent (coupling (t n)) (field (t n)) (anisotropy (t n))

theorem xxz_compact (hB : 0 ≤ B) (hd : 0 < δ) (hc : 1 ≤ C) (hg : 0 < γ)
    (hb : Continuous coupling) (hw : Continuous field) (ha : Continuous anisotropy)
    (hO : ∀ n, 1 ≤ n → LocalReturns (family coupling field anisotropy t n) (O n) B δ)
    (hU : ∀ n, 1 ≤ n → ∀ (N k : ℕ) (i : Fin (N-k)),
      Inserted k (O n k) i.val (U n N k i))
    (h₁ : ∀ n, 1 ≤ n → OnePoint (family coupling field anisotropy t n) (U n) (u n) C γ)
    (h₂ : ∀ n, 1 ≤ n → TwoPoint (family coupling field anisotropy t n n) C γ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 1 ≤ n → ∀ R : ℕ, R = cutoff (5/δ) n ∨ R = n →
      let S := root (family coupling field anisotropy t n) n
      let Y := mainTerm (U n n) R (∑' k, u n k)
      weighted S Y ≤ D * n * (1+Real.log n)^4 ∧
      weighted S Yᴴ ≤ D * n * (1+Real.log n)^4 := by
  obtain ⟨J,hJ⟩ := compact_size hb hw ha
  have hD := passCost_nonneg B C γ δ J
  refine ⟨passCost B C γ δ J + 1,by positivity,?_⟩
  intro n hn R hR
  obtain ⟨hu,hv⟩ := xxz_at_length hn hB hd hc hg (hJ (t n)) (hO n hn)
    (hU n hn) (h₁ n hn) (h₂ n hn) hR
  have he : passCost B C γ δ J * n * (1+Real.log n)^4 ≤
      (passCost B C γ δ J + 1) * n * (1+Real.log n)^4 := by
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  exact ⟨hu.trans he,hv.trans he⟩
end Family

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.truncatedCost_le
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_at_length
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.xxz_compact
end XXZ.AnnalsGibbs.Gibbs.Centered
end
