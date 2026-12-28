import Static
import Return

/-! What remains of the finite-chain trace identity after removing zero
jumps, odd orders, chains of length one, and zero coupling. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal Classical Topology
namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond
open XXZ.AnnalsGibbs.Product Step61.Site.Fusion.Spin.Pass

theorem path_partition_field (Δ z : ℝ) :
    FreeTrace 0 Δ z (oneStep 0 Δ z) (leftEnd 0 z) rightEnd := by
  intro n
  have hp := pressure_zero Δ z
  rw [pressure_at_zero,(leading_real _).1,← lambda_zero Δ] at hp
  rw [free_trace_zero,hp]
  simpa only [pathPartition, Nat.add_sub_cancel, Complex.ofReal_zero] using (path_zero_value Δ z n).symm

theorem one_site_pos_grade (b Δ z : ℝ) (k : ℕ) (hk : k ≠ 0) :
    (pathGrade b Δ z 0 k).toReal = hopTraceTerm b z Δ 1 k := by
  have h (x w : Bits 1) : ¬ ∃ i, HopAt i x w := by
    rintro ⟨i,j,hij,_⟩
    omega
  cases k with
  | zero => contradiction
  | succ k => simp [pathGrade,grade,hopTraceTerm,hopTerm_succ,h]

/-- Only the equality of the two explicit integrals for positive even
orders in length ≥ 2 remains as an input to this proof. -/
def EvenOrderComparison (b Δ z : ℝ) : Prop :=
  ∀ n k : ℕ, 0 < n → 0 < k → Even k →
    (pathGrade b Δ z n k).toReal = hopTraceTerm b z Δ (n+1) k

theorem free_trace_of_even (b Δ z : ℝ) (h : EvenOrderComparison b Δ z) :
    FreeTrace b Δ z (oneStep b Δ z) (leftEnd b z) rightEnd := by
  intro n
  have hc (k : ℕ) : (pathGrade b Δ z n k).toReal = hopTraceTerm b z Δ (n+1) k := by
    by_cases hk : k = 0
    · subst k; exact diagonal_matches _ _ _ _
    by_cases hn : n = 0
    · subst n; exact one_site_pos_grade _ _ _ _ hk
    by_cases he : Even k
    · exact h n k (Nat.pos_of_ne_zero hn) (Nat.pos_of_ne_zero hk) he
    rw [pathGrade_even _ _ _ _ _ he, ENNReal.toReal_zero,
      hopTraceTerm_odd _ _ _ _ _ (Nat.not_even_iff_odd.mp he)]
  have hp := pathGrade_hasSum b Δ z n
  simp only [hc] at hp
  have he := (free_trace_hasSum b z Δ (n+1)).unique hp
  have hi : (partition (freeExponent b z Δ (n+1)) : ℂ) = pathPartition b Δ z (n+1) :=
    Complex.ext he (by rw [Complex.ofReal_im,(path_positive _ _ _ _).2])
  simpa only [pathPartition, Nat.add_sub_cancel] using hi

theorem pressure_of_even (b Δ z : ℝ) (h : b ≠ 0 → EvenOrderComparison b Δ z) :
    pressure b Δ z = Real.log (lambda b Δ z) - z/2 :=
  actual_pressure b Δ z fun hb => free_trace_of_even b Δ z (h hb)

end XXZ.AnnalsGibbs.Original
