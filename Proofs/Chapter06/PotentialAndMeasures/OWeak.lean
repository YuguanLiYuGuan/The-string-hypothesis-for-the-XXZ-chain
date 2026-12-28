import AFYOGlobal

/-! The occupied measures of Theorems 1.2(2) and 6.3(3) for the same
choice of strings. The integrability and positivity used to construct the
finite measure are the fields of the InnerData used in ReadDetAll.
Mathlib v4.36.0 (Apache 2.0), commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
MeasureTheory/Measure/FiniteMeasure and MeasureTheory/Measure/WithDensity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Topology XXZ.StringsIX.GridIX
open scoped Topology Real NNReal
set_option autoImplicit false

variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {e : Bdry} {m : ∀ n, Ω n → ℕ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}
  {ι : Type*} {u : ι → ℕ} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ} {A : ∀ n, Ω n → ι → Set ℝ}
  {h : ℕ → ℝ} {S : ∀ n ω, Choice u (m n ω)} {j : ι} {ν : ℝ}

def centreDensity {C : Set ℝ} {f : ℝ → ℝ} (hi : IntegrableOn f C)
    (hp : ∀ᵐ x ∂volume.restrict C, 0 ≤ f x) : FiniteMeasure ℝ :=
  ⟨(volume.restrict C).withDensity (fun x => ENNReal.ofReal (f x)), by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lt_top_iff_ne_top.mpr
      ((lintegral_ofReal_ne_top_iff_integrable hi.aestronglyMeasurable hp).mpr hi)⟩

theorem centreDensity_integral {C : Set ℝ} {f : ℝ → ℝ} (hi : IntegrableOn f C)
    (hp : ∀ᵐ x ∂volume.restrict C, 0 ≤ f x) (g : ℝ → ℝ) :
    (∫ x, g x ∂(centreDensity hi hp : Measure ℝ)) = ∫ x in C, g x * f x := by
  change (∫ x, g x ∂(volume.restrict C).withDensity (fun y => ENNReal.ofReal (f y))) = _
  rw [integral_withDensity_eq_integral_toReal_smul₀ hi.aemeasurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hp] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul, mul_comm]

/-- Per rL the target is ρ_j dx. Per L it is r times the same measure.
In the open case both assertions hold in the weak topology on the
positive half, without any hypothesis at its missing endpoint(s). -/
def OccupiedLimits (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry)
    (B : ∀ n, Ω n → Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ (hi : IntegrableOn f (R.centres e)) (hp : ∀ᵐ x ∂volume.restrict (R.centres e), 0 ≤ f x),
    WeakCentres R e P (fun p => counting (B p.1 p.2) ((e.r * (p.1+2) : ℕ) : ℝ))
      (centreDensity hi hp) ∧
    WeakCentres R e P (fun p => counting (B p.1 p.2) ((p.1+2 : ℕ) : ℝ))
      ((e.r : ℝ≥0) • centreDensity hi hp)

theorem DeterministicStrings.occupied_global (H : DeterministicStrings R P e w u θ ρ A h S)
    (hd : centreDomains R) (D : R.InnerData e u ρ ν) (hj : 1 ≤ u j) :
    OccupiedLimits R P e (occupiedBy S j) (ρ j) := by
  have hi := D.int j hj
  have hp := D.nonneg j hj
  have hμ (p : Sigma Ω) (N : ℝ) :
      ∀ᵐ x ∂(counting (occupiedBy S j p.1 p.2) N : Measure ℝ), x ∈ R.centres e :=
    (counting_ae (occupiedBy_finite S j p.1 p.2) _).mono fun _ hx => (H.occupied_subset j _ _ hx).1
  have hν : ∀ᵐ x ∂(centreDensity hi hp : Measure ℝ), x ∈ R.centres e :=
    (withDensity_absolutelyContinuous _ (fun x => ENNReal.ofReal (ρ j x))).ae_le
      (ae_restrict_mem D.meas)
  refine ⟨hi, hp, weakCentres_of_tests hd (fun p => hμ p _) hν ?_,
    weakCentres_of_tests hd (fun p => hμ p _) ?_ ?_⟩
  · intro g hg hb hp'
    rw [centreDensity_integral]
    exact (H.occupied_tests hj g hg hb hp').1
  · rw [FiniteMeasure.toMeasure_smul]
    exact Measure.ae_smul_measure hν _
  · intro g hg hb hp'
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_natCast,
      smul_eq_mul, centreDensity_integral]
    exact (H.occupied_tests hj g hg hb hp').2

#print axioms centreDensity_integral
#print axioms DeterministicStrings.occupied_global
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
