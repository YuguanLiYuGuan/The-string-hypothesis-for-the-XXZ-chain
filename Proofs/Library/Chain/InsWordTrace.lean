import InsWord

/-! Ordered paths for a trace with an arbitrary insertion. The convergence
result is the finite-matrix version in Dyson.Matrix (see Dyson/README.md
for the upstream source and the change of hypotheses). -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass Gibbs.Bond

variable {L : ℕ}

open Chronology EventTimes in
theorem openGrade_of_nonneg {b : ℝ} (hb : 0 ≤ b) (z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    openGrade b z Δ k x y = ENNReal.ofReal (hopTerm b z Δ L k 1 x y) := by
  have h1 : EventTimes.simplex k 1 = ordered (· < ·) := by
    ext t
    simp [EventTimes.simplex, ordered, StrictMono]
  rw [openGrade, integral_density hb z Δ k zero_le_one, h1]
  unfold allLabels
  rw [lintegral_finsetSum _ (fun a _ => density_measurable b z Δ 1 x y a)]
  refine Finset.sum_congr rfl fun a _ => ?_
  apply setLIntegral_congr_fun (measurable_ordered _)
  intro t ht
  rw [openCharge, abs_of_nonneg hb]
  split
  next h =>
    rw [integral_Icc_eq_integral_Ico]
    exact (density_chain hb z Δ zero_le_one a t ht.1 (fun {i j} => ht.2 i j) h).2.symm
  next h => exact (density_zero b z Δ _ _ _ h).symm

theorem openGrade_neg_neg (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    openGrade (-b) z (-Δ) k x y = openGrade b z Δ k x y := by
  simp only [openGrade, openCharge, abs_neg, diagonalEnergy_neg_neg]

theorem hopTerm_openGrade (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    hopTerm b z Δ L k 1 x y =
      (if b < 0 then (-1 : ℝ) ^ k else 1) * (openGrade b z Δ k x y).toReal := by
  split
  next hb =>
    have h := neg_nonneg.mpr hb.le
    rw [← openGrade_neg_neg, openGrade_of_nonneg h,
      ENNReal.toReal_ofReal (Chronology.nonneg h z (-Δ) k zero_le_one x y),
      ← hopTerm_neg_neg, neg_neg, neg_neg]
  next hb =>
    have h := le_of_not_gt hb
    rw [one_mul, openGrade_of_nonneg h,
      ENNReal.toReal_ofReal (Chronology.nonneg h z Δ k zero_le_one x y)]

theorem openGrade_eq_abs_hopTerm (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    openGrade b z Δ k x y = ENNReal.ofReal |hopTerm b z Δ L k 1 x y| := by
  rcases le_total 0 b with h | h
  · rw [openGrade_of_nonneg h, abs_of_nonneg (Chronology.nonneg h z Δ k zero_le_one x y)]
  · have hn := neg_nonneg.mpr h
    rw [← openGrade_neg_neg, openGrade_of_nonneg hn,
      ← abs_of_nonneg (Chronology.nonneg hn z (-Δ) k zero_le_one x y),
      hopTerm_neg_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem openGrade_ne_top (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    openGrade b z Δ k x y ≠ ⊤ := by
  rw [openGrade_eq_abs_hopTerm]
  exact ENNReal.ofReal_ne_top

open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 800000 in
/-- In the trace of the Gibbs exponential times X, the paths run from y
to x and X supplies the return matrix element. -/
theorem free_trace_insert_hasSum (b z Δ : ℝ) (X : Matrix (Bits L) (Bits L) ℂ) :
    HasSum (fun k => Complex.ofReal (if b < 0 then (-1 : ℝ) ^ k else 1) *
      ∑ x : Bits L, ∑ y : Bits L, ((openGrade b z Δ k x y).toReal : ℂ) * X y x)
      (Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) * X)) := by
  have h := ((Dyson.hasSum_dysonTerm
    (Matrix.diagonal (fun v => (diagonalEnergy b z Δ v : ℂ)))
    (hopping b L) 1).mul_right X).matrix_trace
  rw [freeExponent_decomposition]
  rw [one_smul] at h
  refine h.congr_fun fun k => ?_
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dysonTerm_entry,
    hopTerm_openGrade, Complex.ofReal_mul, Finset.mul_sum, mul_assoc]

end XXZ.AnnalsGibbs.Original
