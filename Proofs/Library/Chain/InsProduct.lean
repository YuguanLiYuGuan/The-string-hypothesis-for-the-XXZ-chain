import InsSplit
import InsPhysical
import InsWeight

/-! An open path in the trace with a physical insertion.
For fixed initial spins y and bond records B, legality determines at
most one terminal configuration. Sum over it first, keeping the
centering exponential outside the path integral. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond

variable {n a c : ℕ}

def spinWeight (b z Δ : ℝ) (X : Physical (n+1)) (y : Bits (n+1))
    (B : Fin (n+1) → UnrestrictedRecord) : ℂ :=
  let S := UnrestrictedRecord.recordSite y (UnrestrictedRecord.records B)
  UnrestrictedRecord.firstWeight b z (S 0) *
    along b z Δ (sampleSite y (UnrestrictedRecord.records B)) 0 n *
    UnrestrictedRecord.finalWeight (S (Fin.last n)) *
    X y (fun i => UnrestrictedRecord.terminal (S i))

theorem along_sample_eq (b z Δ : ℂ) (y : Bits (n+1)) (B : ℕ → UnrestrictedRecord) :
    along b z Δ (sampleSite y B) 0 n =
      ∏ i : Fin n, UnrestrictedRecord.edgeWeight b z Δ
        (UnrestrictedRecord.recordSite y B i.castSucc)
        (UnrestrictedRecord.recordSite y B i.succ) := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Nat.zero_add, ← sampleSite_eq y B i.castSucc, ← sampleSite_eq y B i.succ]
  rfl

/-- The sum is over the row index of the free exponential. The matrix
element of X has the opposite order, with y in the row. -/
theorem sum_terminal (b z Δ : ℝ) (X : Physical (n+1)) (y : Bits (n+1))
    (B : Fin (n+1) → UnrestrictedRecord) :
    (∑ x, (UnrestrictedRecord.amplitude b z Δ x y B : ℂ) * X y x) =
      Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) * spinWeight b z Δ X y B := by
  let S := UnrestrictedRecord.recordSite y (UnrestrictedRecord.records B)
  let out : Bits (n+1) := fun i => UnrestrictedRecord.terminal (S i)
  rw [Finset.sum_eq_single out]
  · rw [UnrestrictedRecord.amplitude_factorization,
      ite_eq_left (show (fun i => UnrestrictedRecord.terminal (S i)) = out from rfl), mul_one]
    simp only [spinWeight,along_sample_eq,out,S]
    ring
  · intro x _ hx
    rw [UnrestrictedRecord.amplitude_factorization,ite_eq_right (Ne.symm hx),mul_zero,zero_mul]
  · simp

theorem spinWeight_integrable_unrestricted (b z Δ : ℝ) (X : Physical (n+1))
    (y : Bits (n+1)) :
    Integrable (spinWeight b z Δ X y) (UnrestrictedRecord.bonds (n+1)) := by
  let C := Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2)
  have h : Integrable (fun B => ∑ x, (UnrestrictedRecord.amplitude b z Δ x y B : ℂ) * X y x)
      (UnrestrictedRecord.bonds (n+1)) :=
    integrable_finsetSum _ fun x _ =>
      (UnrestrictedRecord.amplitude_integrable b z Δ x y).ofReal.mul_const _
  refine (h.const_mul C⁻¹).congr (.of_forall fun B => ?_)
  exact (congrArg (C⁻¹ * ·) (sum_terminal b z Δ X y B)).trans
    (inv_mul_cancel_left₀ (Complex.exp_ne_zero _) _)

/-- Integrability remains true for arbitrary X on restricting the
exterior law. The support hypothesis is only used for the trace identity. -/
theorem spinWeight_integrable (b z Δ : ℝ) (X : Physical (n+1)) (a c : ℕ)
    (y : Bits (n+1)) :
    Integrable (spinWeight b z Δ X y) (UnrestrictedRecord.mixed (n+1) a c) := by
  rw [UnrestrictedRecord.mixed, ← UnrestrictedRecord.pi_restrict_balance]
  exact (spinWeight_integrable_unrestricted b z Δ X y).restrict

theorem physical_path_product {X : Physical (n+1)} (hX : ActsOn (n+1) a c X)
    (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ (n+1)) * X) =
      Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) *
        ∑ y, ∫ B, spinWeight b z Δ X y B ∂UnrestrictedRecord.mixed (n+1) a c := by
  rw [UnrestrictedRecord.physical_insert hX,
    ← integral_finsetSum _ (fun y _ => spinWeight_integrable b z Δ X a c y),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun B => ?_)
  change UnrestrictedRecord.integrand b z Δ X B =
    Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ) / 2) * ∑ y, spinWeight b z Δ X y B
  rw [UnrestrictedRecord.integrand, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => sum_terminal b z Δ X y B

#print axioms sum_terminal
#print axioms spinWeight_integrable
#print axioms physical_path_product

end XXZ.AnnalsGibbs.Original.Insertion
