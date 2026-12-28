import Bridge.Ends
import AnnalsGibbs.ClaudeTBABaxE

/-!
Interface with StringsIX: absolute means and probabilities.

`Prob.Weights` are nonnegative weights p_L(i) on finite index sets, `SplitIX.InMean` is convergence to zero in absolute mean,
uniformly on compact sets and with one bound for each sample.  The law of the sample is the measure Σ_i p_L(i) δ_i.  Convergence
in the sense of `InMean` implies `ProbZero` (Markov's inequality) and `MeanZero`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX (Prob.Weights SplitIX.InMean)

variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] (w : StringsIX.Prob.Weights ι)

/-- The law with the weights p_L(i). -/
def lawM (L : ℕ) : Measure (ι L) := ∑ i, ENNReal.ofReal (w.p L i) • Measure.dirac i

variable [∀ L, DiscreteMeasurableSpace (ι L)]

theorem lint_lawM (L : ℕ) (f : ι L → ℝ≥0∞) : ∫⁻ i, f i ∂lawM w L = ∑ i, ENNReal.ofReal (w.p L i) * f i := by
  unfold lawM
  rw [lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lintegral_smul_measure, lintegral_dirac' _ (Measurable.of_discrete), smul_eq_mul]

theorem lawM_univ {L : ℕ} (h : ∑ i, w.p L i = 1) : IsProbabilityMeasure (lawM w L) := by
  constructor
  have h1 := lint_lawM w L fun _ => 1
  rw [lintegral_one] at h1
  rw [h1]
  simp only [mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => w.pos L i, h, ENNReal.ofReal_one]

variable {w} {U V : Set ℂ} {F : Sigma ι → ℂ → ℂ} {g : ℂ → ℂ}

theorem mean_zero (h : StringsIX.SplitIX.InMean w U F) (hg : ContinuousOn g V) (hV : MapsTo g V U) :
    Inv.MeanZero (lawM w) V fun L i ζ => F ⟨L,i⟩ (g ζ) := by
  intro K hK hKV
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  rcases eq_or_ne ε ⊤ with rfl | h1
  · exact Eventually.of_forall fun L => le_top
  have h2 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' h1
  filter_upwards [h (g '' K) (image_subset_iff.2 fun ζ hζ => hV (hKV hζ)) (hK.image_of_continuousOn (hg.mono hKV)) _ h2]
    with L ⟨a, ha, hs, hm⟩
  refine iSup₂_le fun ζ hζ => ?_
  rw [lint_lawM]
  calc _ ≤ ∑ i, ENNReal.ofReal (a i) := Finset.sum_le_sum fun i _ => by
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (w.pos L i)]
        exact ENNReal.ofReal_le_ofReal (hm i _ (mem_image_of_mem g hζ))
    _ = ENNReal.ofReal (∑ i, a i) := (ENNReal.ofReal_sum_of_nonneg fun i _ => ha i).symm
    _ ≤ ε := (ENNReal.ofReal_le_ofReal hs.le).trans_eq (ENNReal.ofReal_toReal h1)

theorem prob_zero (h : StringsIX.SplitIX.InMean w U F) (hg : ContinuousOn g V) (hV : MapsTo g V U) :
    Inv.ProbZero (lawM w) V fun L i ζ => F ⟨L,i⟩ (g ζ) := by
  intro K hK hKV ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun δ hδ => ?_
  rcases eq_or_ne δ ⊤ with rfl | h1
  · exact Eventually.of_forall fun L => le_top
  have h2 : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' h1
  filter_upwards [h (g '' K) (image_subset_iff.2 fun ζ hζ => hV (hKV hζ)) (hK.image_of_continuousOn (hg.mono hKV)) _
    (mul_pos hε h2)] with L ⟨a, ha, hs, hm⟩
  set S : Set (ι L) := {ω | ∃ ζ ∈ K, ε ≤ ‖F ⟨L,ω⟩ (g ζ)‖} with hS
  have h3 : lawM w L S = ∑ i, ENNReal.ofReal (w.p L i) * S.indicator 1 i := by
    rw [← lint_lawM, lintegral_indicator_one (MeasurableSet.of_discrete)]
  rw [h3]
  calc _ ≤ ∑ i, ENNReal.ofReal (a i / ε) := Finset.sum_le_sum fun i _ => by
        by_cases hi : i ∈ S
        · rw [indicator_of_mem hi, Pi.one_apply, mul_one]
          obtain ⟨ζ, hζ, h4⟩ := hi
          refine ENNReal.ofReal_le_ofReal ((le_div_iff₀ hε).2 ?_)
          exact (mul_le_mul_of_nonneg_left h4 (w.pos L i)).trans (hm i _ (mem_image_of_mem g hζ))
        · rw [indicator_of_notMem hi, mul_zero]; exact zero_le
    _ = ENNReal.ofReal ((∑ i, a i) / ε) := by
        rw [Finset.sum_div]
        exact (ENNReal.ofReal_sum_of_nonneg fun i _ => div_nonneg (ha i) hε.le).symm
    _ ≤ δ := by
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq (ENNReal.ofReal_toReal h1)
        rw [div_le_iff₀ hε, mul_comm]
        exact hs.le

#print axioms mean_zero
#print axioms prob_zero
end XXZ.AnnalsGibbs.TBA.Bridge
end
