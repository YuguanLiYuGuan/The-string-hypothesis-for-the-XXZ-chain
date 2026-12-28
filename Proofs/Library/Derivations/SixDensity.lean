import AFOSixLawsAxis
import AFOSixLawsLarge

/-! Section 6.3(3), normalization for open chains. -/
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
open Main

/-- Applies to either of the sets in the conclusion of theorem_6_*.
Both types of the last pair are treated separately. The length is n+2. -/
theorem density_open {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ} (hr : e.r = 2)
    (h : HasDensity R P e A T) {a b : ℝ} (hab : a ≤ b) (hI : Icc a b ⊆ R.inner e) :
    NumLim P (fun n => n + 2) (fun n i => A n i ∩ Icc a b) (2 * ∫ x in a..b, T x) := by
  have h' := h a b hab hI
  rw [hr] at h'
  intro ε hε
  refine tendsto_sub (h' (ε/2) (half_pos hε)) (Eventually.of_forall fun n i h1 h2 => h1 ⟨h2.1, ?_⟩)
  have he : ((A n i ∩ Icc a b).ncard : ℝ) / (n+2 : ℕ) - 2 * (∫ x in a..b, T x) =
      2 * (((A n i ∩ Icc a b).ncard : ℝ) / (2 * (n+2) : ℕ) - ∫ x in a..b, T x) := by
    rw [mul_sub, Nat.cast_mul, Nat.cast_ofNat, div_mul_eq_div_div_swap, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).1 h2.2

#print axioms AF.density_open
#print axioms AF.roots_isotropicC
#print axioms AF.piece_isotropicC
#print axioms AF.far_isotropicC
#print axioms AF.roots_easyAxisC
#print axioms AF.piece_easyAxisC
#print axioms AF.far_easyAxisC
#print axioms AF.roots_irrationalC
#print axioms AF.piece_irrationalC
#print axioms AF.far_irrationalC
#print axioms AF.roots_rationalC
#print axioms AF.piece_rationalC

end XXZ.AnnalsGibbs.TBA.Bridge.Six.AF
end
