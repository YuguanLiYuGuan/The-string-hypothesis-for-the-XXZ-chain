import Bridge.Est

/-!
Interface with StringsIX: the estimates of Section 3.2 for the rows of the table, 0 ≤ Δ < 1.

`SplitIX.thermal_product` and `SplitIX.thermal` are (P1) and (3.14) for the Gibbs law of the joint eigenvectors of one sector
N = m_L, on the strips |Im ζ' - φ| < δ with φ ∈ {0,π}.  Here they are transferred to the phases φ_{D_j} and the widths πc_j of the
table of Section 4.3.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open StringsIX.Resonance.Opp.General (stripFactor stripDen stripProduct scale dLimit)
open Step61.Site.Fusion.Spin.MetricForm
open StringsIX.SplitIX (interior_of_strip)

example (L M : ℕ) : MeasurableSpace (Sector L M) := inferInstance
example (L M : ℕ) : DiscreteMeasurableSpace (Sector L M) := inferInstance

variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))] {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
  {q : ∀ L, Coeff L (m L)} {M : ℕ} {ph per : Bool} {b z ν t a g T : ℝ}

/-- The Gibbs law of the joint eigenvectors in the sectors N = m_L, with the weights e^{-bE}. -/
def gibbs (per : Bool) (t a g : ℝ) (V : ∀ L, Frame L (m L)) (b : ℝ) (L : ℕ) : Measure (Sector L (m L)) :=
  lawM (StringsIX.Resonance.Opp.General.law per t a g V b) L

instance (L : ℕ) : IsProbabilityMeasure (gibbs per t a g V b L) := lawM_univ _ (Gibbs.sum_boltzmann _)

theorem maps_phase (ph : Bool) (T : ℝ) : MapsTo (fun ζ : ℂ => ζ + (Line.phase ph : ℂ) * Complex.I) (Inv.offLines T {0})
    (Inversion.Reorder.Fusion.Twisted.domain ph T) := fun ζ hζ => (domain_iff ph T ζ).2 hζ

/-- (P1) in probability for the phase φ ∈ {0,π}. -/
theorem estP_phase (b : ℝ) (ht : 0 ≤ t) (h : ∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, T ≤ |k*t-j*π|) :
    Inv.EstP (gibbs per t a g V b) t (Line.phase ph) T {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) := by
  have h1 := prob_zero (StringsIX.SplitIX.thermal_product b ht h hm hi hp hd)
    (g := fun ζ : ℂ => ζ + (Line.phase ph : ℂ) * Complex.I) (by fun_prop) (maps_phase ph T)
  intro K hK hKU ε hε
  refine (h1 K hK hKU ε hε).congr fun L => ?_
  dsimp only
  simp only [prod_eq]
  rfl

/-- (3.14) in absolute mean for the phase φ ∈ {0,π}, with the function d_D of StringsIX. -/
theorem estDer_phase (ht : 0 ≤ t) (h : ∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, T ≤ |k*t-j*π|)
    (hu : StringsIX.Resonance.Model.uniformBulk b z (Real.cos t)) (hν : 0 < ν) (hν' : ν < 1)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) (hz : HasDerivAt (Gibbs.Bond.pressure b (Real.cos t)) (ν-1/2) z) :
    DifferentiableOn ℂ (fun ζ => dLimit M (interior_of_strip hp) b z (ζ + (Line.phase ph : ℂ) * Complex.I)) (Inv.offLines T {0}) ∧
    Inv.EstDer (gibbs per t a g V b) t (Line.phase ph) T {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh (t * Complex.I) L)
      (fun L i => Inv.fusedT (ends per a g) Complex.sinh Complex.cosh t L (f L i)) (M+2) (fun L => (ends per a g).r * L)
      (fun ζ => dLimit M (interior_of_strip hp) b z (ζ + (Line.phase ph : ℂ) * Complex.I)) := by
  have h1 := StringsIX.SplitIX.thermal ht h hm hp hd hu hν hν' hn hz
  have h2 := StringsIX.SplitIX.thermal_product b ht h hm (Gibbs.Bond.interior_of_limit hν hν' hn) hp hd
  have ho := StringsIX.Resonance.Opp.General.domain_open ph T
  refine ⟨h1.holomorphic.comp (by fun_prop) (maps_phase ph T), ?_⟩
  have h3 : TendstoLocallyUniformlyOn (fun _ : ℕ => dLimit M (interior_of_strip hp) b z) (dLimit M (interior_of_strip hp) b z)
      atTop (Inversion.Reorder.Fusion.Twisted.domain ph T) := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    exact fun ε hε _ _ => ⟨univ, univ_mem, Eventually.of_forall fun _ _ _ => by simpa only [dist_self] using hε⟩
  have h4 := (h1.meanB.sub h1.meanA).mul_const (1/2 : ℂ)
  have h5 := h4.sub (h2.product ho h1.holomorphic.continuousOn h3)
  have h6 := mean_zero h5 (g := fun ζ : ℂ => ζ + (Line.phase ph : ℂ) * Complex.I) (by fun_prop) (maps_phase ph T)
  intro K hK hKU
  refine (h6 K hK hKU).congr fun L => ?_
  refine iSup_congr fun ζ => iSup_congr fun _ => lintegral_congr fun i => ?_
  congr 1
  have e1 := diff_eq per M L t a g (f L i) ph ζ (scale per L)
  have e2 := prod_eq per M L t a g (f L i) ph ζ
  rw [ends_r per a g L, Complex.ofReal_natCast] at e1
  dsimp only
  rw [← e1, ← e2, ends_r per a g L]
  unfold StringsIX.SplitIX.weightedB StringsIX.SplitIX.weightedA StringsIX.SplitIX.difference
  ring

#print axioms estP_phase
#print axioms estDer_phase
end XXZ.AnnalsGibbs.TBA.Bridge
end
