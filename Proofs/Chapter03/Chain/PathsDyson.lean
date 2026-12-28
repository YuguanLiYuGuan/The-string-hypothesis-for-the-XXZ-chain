import Hopping
import Dyson.Matrix
import StringsIX.ThermoCosh

/-! Matrix entries of the Dyson series for the free ends.

The column y is the initial configuration and the row x the final one.
With k+1 hops, s is the time of the last hop and w the configuration
immediately before that hop. The trace enforces the return to y.
The identity with the transfer operator on records is a separate step. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond
open XXZ.AnnalsGibbs.Product Step61.Site.Fusion.Spin.Pass

variable {L : ℕ}

def hopTerm (b z Δ : ℝ) (L : ℕ) : ℕ → ℝ → Bits L → Bits L → ℝ
  | 0 => fun t x y => if x = y then Real.exp (t * diagonalEnergy b z Δ x) else 0
  | k+1 => fun t x y => ∫ s in (0 : ℝ)..t, Real.exp ((t-s) * diagonalEnergy b z Δ x) *
      ∑ w : Bits L, (if ∃ i, HopAt i x w then b else 0) * hopTerm b z Δ L k s w y

theorem hopTerm_zero (b z Δ t : ℝ) (x y : Bits L) :
    hopTerm b z Δ L 0 t x y = if x = y then Real.exp (t * diagonalEnergy b z Δ x) else 0 :=
  rfl

theorem hopTerm_succ (b z Δ : ℝ) (k : ℕ) (t : ℝ) (x y : Bits L) :
    hopTerm b z Δ L (k+1) t x y =
      ∫ s in (0 : ℝ)..t, Real.exp ((t-s) * diagonalEnergy b z Δ x) *
        ∑ w : Bits L, (if ∃ i, HopAt i x w then b else 0) * hopTerm b z Δ L k s w y :=
  rfl

theorem dysonTerm_entry (b z Δ : ℝ) (k : ℕ) (t : ℝ) (x y : Bits L) :
    Dyson.dysonTerm (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ)))
      (hopping b L) k t x y = (hopTerm b z Δ L k t x y : ℂ) := by
  induction k generalizing t x with
  | zero =>
    rw [Dyson.dysonTerm_diagonal_zero, hopTerm_zero]
    split <;> simp [Complex.ofReal_exp]
  | succ k ih =>
    rw [Dyson.dysonTerm_diagonal_succ, hopTerm_succ, ← intervalIntegral.integral_ofReal]
    congr 1
    funext s
    simp only [ih, hopping_entry, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_exp,
      apply_ite Complex.ofReal, Complex.ofReal_zero]

theorem continuous_hopTerm (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    Continuous fun t => hopTerm b z Δ L k t x y := by
  have h := Complex.continuous_re.comp ((Dyson.continuous_dysonTerm
    (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ)))
    (hopping b L) k).matrix_elem x y)
  simpa only [Function.comp_def, dysonTerm_entry, Complex.ofReal_re] using h

def hopTraceTerm (b z Δ : ℝ) (L k : ℕ) : ℝ :=
  ∑ x : Bits L, hopTerm b z Δ L k 1 x x

theorem dysonTerm_trace (b z Δ : ℝ) (L k : ℕ) :
    Matrix.trace (Dyson.dysonTerm (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ)))
      (hopping b L) k 1) = (hopTraceTerm b z Δ L k : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, dysonTerm_entry, hopTraceTerm, Complex.ofReal_sum]

theorem free_trace_hasSum (b z Δ : ℝ) (L : ℕ) :
    HasSum (hopTraceTerm b z Δ L) (partition (freeExponent b z Δ L)) := by
  have h := Complex.hasSum_re (Dyson.hasSum_trace
    (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ))) (hopping b L) 1)
  rw [partition, freeExponent_decomposition]
  simpa only [one_smul, dysonTerm_trace, Complex.ofReal_re] using h

theorem diagonalEnergy_zero (Δ z : ℝ) (x : Bits L) :
    diagonalEnergy 0 z Δ x = z * moment x := by
  simp [diagonalEnergy, occupation, moment, XXZ.Bethe.numberDown]

theorem hopTraceTerm_zero_succ (Δ z : ℝ) (L k : ℕ) : hopTraceTerm 0 z Δ L (k+1) = 0 := by
  simp [hopTraceTerm, hopTerm_succ]

theorem free_trace_zero (Δ z : ℝ) (L : ℕ) :
    partition (freeExponent 0 z Δ L) = Real.exp (L * Real.log (2 * Real.cosh (z/2))) := by
  rw [← (free_trace_hasSum 0 z Δ L).tsum_eq, tsum_eq_single 0]
  · simpa only [hopTraceTerm, hopTerm_zero, ite_true, one_mul, diagonalEnergy_zero] using
      product_cosh z L
  · rintro (_ | k) hk
    · exact (hk rfl).elim
    · exact hopTraceTerm_zero_succ Δ z L k

end XXZ.AnnalsGibbs.Original
