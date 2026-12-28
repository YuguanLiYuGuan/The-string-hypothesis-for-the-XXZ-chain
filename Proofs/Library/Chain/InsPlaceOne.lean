import InsPlace

/-! A matrix element of a single translated insertion fixes every
spin outside the interval. This alone forces zero total current on
the exterior bonds. No conservation property of the insertion is
needed. -/
noncomputable section
open MeasureTheory
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass Gibbs.Bond

variable {L n d p a c : ℕ}

theorem singleLaw_mixed (L p d : ℕ) :
    Measure.pi (singleLaw L p d) = UnrestrictedRecord.mixed L (p+1) (p+d) := by
  unfold UnrestrictedRecord.mixed
  congr 1
  funext i
  have he : i ∈ UnrestrictedRecord.exterior L (p+1) (p+d) ↔ i.val ≤ p ∨ p+d ≤ i.val := by
    change i.val+1 ≤ p+1 ∨ p+d < i.val+1 ↔ _
    omega
  simp only [he, singleLaw, bal]

theorem placed_agreement {X : Physical d} {y x : Bits L}
    (h : placed L p X y x ≠ 0) :
    ∀ j : Fin L, j.val ≤ p ∨ p+d < j.val → x j = y j := by
  by_contra hn
  exact h (ite_eq_right hn)

/-- The exterior law depends only on where nonzero matrix elements can
change the configuration. -/
theorem physical_insert_of_agreement {X : Physical L}
    (hoff : ∀ y x, X y x ≠ 0 → ∀ i : Fin L, i.val < a ∨ c < i.val → x i = y i)
    (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ L) * X) =
      ∫ B, UnrestrictedRecord.integrand b z Δ X B ∂UnrestrictedRecord.mixed L a c := by
  rw [UnrestrictedRecord.free_trace_insert, UnrestrictedRecord.mixed]
  apply UnrestrictedRecord.integral_pi_balance
  intro B h j hj
  by_contra hn
  apply h
  unfold UnrestrictedRecord.integrand
  refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
  by_cases hx : X y x = 0
  · rw [hx, mul_zero]
  have he : ¬ UnrestrictedRecord.Accept x y B := fun ha =>
    hn (UnrestrictedRecord.accept_exterior ha (hoff y x hx) j hj)
  simp [UnrestrictedRecord.amplitude, he]

theorem spinWeight_integrable_one (b z Δ : ℝ) (X : Physical (n+1)) (p d : ℕ)
    (y : Bits (n+1)) :
    Integrable (spinWeight b z Δ X y) (Measure.pi (singleLaw (n+1) p d)) := by
  rw [singleLaw_mixed]
  exact spinWeight_integrable b z Δ X (p+1) (p+d) y

theorem trace_one (X : Physical d) (b z Δ : ℝ) :
    Matrix.trace (NormedSpace.exp (freeExponent b z Δ (n+1)) * placed (n+1) p X) =
      Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ)/2) *
        evaluate (singleLaw (n+1) p d) (spinWeight b z Δ (placed (n+1) p X)) := by
  have hoff (y x : Bits (n+1)) (h : placed (n+1) p X y x ≠ 0) (i : Fin (n+1))
      (hi : i.val < p+1 ∨ p+d < i.val) : x i = y i :=
    placed_agreement h i (by omega)
  rw [physical_insert_of_agreement hoff, evaluate, singleLaw_mixed,
    ← integral_finsetSum _ (fun y _ => spinWeight_integrable b z Δ _ (p+1) (p+d) y),
    ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun B => ?_)
  change UnrestrictedRecord.integrand b z Δ (placed (n+1) p X) B =
    Complex.exp (-(z:ℂ) * ((n+1:ℕ):ℂ)/2) *
      ∑ y, spinWeight b z Δ (placed (n+1) p X) y B
  rw [UnrestrictedRecord.integrand, Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => sum_terminal b z Δ _ y B

#print axioms singleLaw_mixed
#print axioms placed_agreement
#print axioms physical_insert_of_agreement
#print axioms spinWeight_integrable_one
#print axioms trace_one
end XXZ.AnnalsGibbs.Original.Insertion
end
