import AFYTail
import AFYOWeak

/-! The full counting measures on the physical domains. For open ends the
test functions on the half-line or open half-circle need no extension to
the missing endpoints. The test-to-measure argument is shared with the
occupied positions. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology Real NNReal
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ}

/-- The same sets in the two normalizations. The factor r is two for open ends.
The finiteness event is explicit because counting is defined by zero on infinite sets. -/
def AvailableLimits (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry)
    (A : ∀ n, Ω n → Set ℝ) (T : ℝ → ℝ) : Prop :=
  (∀ᶠ p : Sigma Ω in Raw.likely P, (A p.1 p.2 ∩ R.centres e).Finite) ∧
  ∃ (hi : IntegrableOn T (R.centres e)) (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T),
    WeakCentres R e P (availableMeasure R e A) (availableLimit R e T hi hp) ∧
    WeakCentres R e P
      (fun p => counting (A p.1 p.2 ∩ R.centres e) ((p.1 + 2 : ℕ) : ℝ))
      ((e.r : ℝ≥0) • availableLimit R e T hi hp)

theorem available_scale (e : Bdry) (Z : Set ℝ) (n : ℕ) :
    counting Z ((n+2 : ℕ) : ℝ) =
    (e.r : ℝ≥0) • counting Z ((e.r * (n+2) : ℕ) : ℝ) := by
  by_cases hf : Z.Finite
  · have hr : (0 : ℝ) < e.r := by exact_mod_cast e.r_pos
    apply FiniteMeasure.eq_of_forall_apply_eq
    intro s _
    apply NNReal.coe_injective
    rw [counting_apply hf (by positivity), smul_apply, smul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, counting_apply hf (by rw [Nat.cast_mul]; positivity),
      Nat.cast_mul]
    field_simp
  · simp [counting, hf]

theorem HasDensity.available_global (h : HasDensity R P e A T)
    (hd : centreDomains R) (ho : IsOpen (R.inner e)) (hm : MeasurableSet (R.centres e))
    (hi : IntegrableOn T (R.centres e)) (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T)
    (ht : EndpointTight R P e A) : AvailableLimits R P e A T := by
  have hμ (p : Sigma Ω) (N : ℝ) :
      ∀ᵐ x ∂(counting (A p.1 p.2 ∩ R.centres e) N : Measure ℝ), x ∈ R.centres e := by
    by_cases hf : (A p.1 p.2 ∩ R.centres e).Finite
    · exact (counting_ae hf _).mono fun _ hx => hx.2
    · simp [counting, hf]
  have hν : ∀ᵐ x ∂(availableLimit R e T hi hp : Measure ℝ), x ∈ R.centres e :=
    (withDensity_absolutelyContinuous _ (fun x => ENNReal.ofReal (T x))).ae_le
      (ae_restrict_mem hm)
  refine ⟨h.available_finite ho ht, hi, hp, weakCentres_of_tests hd (fun p => hμ p _) hν ?_,
    weakCentres_of_tests hd (fun p => hμ p _) ?_ ?_⟩
  · intro g hg hb _
    rw [availableLimit_integral]
    exact h.available_tests hi hp ho ht g hg hb
  · rw [FiniteMeasure.toMeasure_smul]
    exact Measure.ae_smul_measure hν _
  · intro g hg hb _
    simp only [available_scale e, FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure,
      NNReal.smul_def, NNReal.coe_natCast, smul_eq_mul, availableLimit_integral]
    exact (h.available_tests hi hp ho ht g hg hb).const_mul (e.r : ℝ)

#print axioms HasDensity.available_global
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
