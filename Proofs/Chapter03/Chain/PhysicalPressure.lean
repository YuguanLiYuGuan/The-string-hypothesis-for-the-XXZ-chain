import Flat
import Chrono
import Match
import WordWeight
import Amplitude

/-! Identification of the two expansions, including the diagonal atom,
odd orders, negative coupling and the one-site chain. -/

noncomputable section
open MeasureTheory Set Filter
open scoped Classical ENNReal Topology
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Gibbs XXZ.AnnalsGibbs.Gibbs.Bond XXZ.AnnalsGibbs.Product
namespace Batch

variable {n k : ℕ} {ℓ : Fin (n+1) → ℕ}

theorem chart_integral (b Δ z : ℝ) (k : ℕ) (x : Bits (n+1)) (σ : Slot ℓ → Bool) :
    (∫⁻ B, flatWeight b Δ z k x B ∂chart σ) =
      ∑' e : {e : Fin k ≃ Slot ℓ // Ordered e},
        ∫⁻ t in EventTimes.ordered (· < ·), charge b Δ z x (tags ⟨ℓ,σ,e⟩) t := by
  rw [chart,lintegral_map (flatWeight_measurable _ _ _ _ _) (pack_meas _)]
  by_cases h : ∑ i, ℓ i = k
  · have hs : box σ ⊆ block ℓ := fun _ hu i => ⟨(hu i).2.1,(hu i).1⟩
    rw [← lintegral_indicator (box_meas σ)]
    have hcut (F : (Slot ℓ → ℝ) → ℝ≥0∞) :
        (∫⁻ u, (box σ).indicator F u) = ∫⁻ u in block ℓ, (box σ).indicator F u := by
      rw [← lintegral_indicator (measurable_block ℓ),indicator_indicator,inter_eq_right.mpr hs]
    rw [hcut,shuffle_slot h]
    refine tsum_congr fun e => ?_
    exact setLIntegral_congr_fun (EventTimes.measurable_ordered _)
      fun _ ht => pack_weight e.property σ b Δ z x ht
  · have hx : IsEmpty {e : Fin k ≃ Slot ℓ // Ordered e} := by
      refine ⟨fun e => h ?_⟩
      simpa [Slot,Fintype.card_sigma] using Fintype.card_congr e.val.symm
    rw [tsum_empty]
    have hg (u) (hu : u ∈ box σ) : flatWeight b Δ z k x (pack σ u) = 0 := by
      rw [flatWeight,packed_sum σ hu,ite_eq_right h]
    exact (setLIntegral_congr_fun (box_meas σ) hg).trans (lintegral_zero)

theorem integral_all (b Δ z : ℝ) (k : ℕ) (x : Bits (n+1)) :
    (∫⁻ B, flatWeight b Δ z k x B ∂Measure.pi (fun _ => pathMeasure)) =
    ∑ tag : Fin k → Fin (n+1) × Bool, ∫⁻ t in EventTimes.ordered (· < ·),
      charge b Δ z x tag t := by
  let F := fun tag : Fin k → Fin (n+1) × Bool =>
    ∫⁻ t in EventTimes.ordered (· < ·), charge b Δ z x tag t
  change _ = ∑ tag, F tag
  have he : (∑' a, F a) = ∑ a, F a := tsum_fintype _
  rw [chart_sum,lintegral_sum_measure,← he,← tsum_tags F]
  unfold Data
  rw [tsum_sigma']
  refine tsum_congr fun ℓ => ?_
  rw [lintegral_sum_measure,tsum_prod']
  exact tsum_congr fun σ => chart_integral b Δ z k x σ

end Batch

theorem degree_by_degree (b Δ z : ℝ) (n k : ℕ) :
    (pathGrade b Δ z n k).toReal = hopTraceTerm b z Δ (n+1) k := by
  by_cases hk : Even k
  · have he : pathGrade b Δ z n k = ENNReal.ofReal (hopTraceTerm b z Δ (n+1) k) := by
      rw [pathGrade_flat,hopTraceTerm,ENNReal.ofReal_sum_of_nonneg
        (fun x _ => hopTerm_nonneg b z Δ _ _ hk x x)]
      exact Finset.sum_congr rfl fun x _ =>
        (Batch.integral_all b Δ z k x).trans (hopTerm_ordered b z Δ _ _ hk x).symm
    rw [he]
    exact ENNReal.toReal_ofReal (Finset.sum_nonneg (fun x _ => hopTerm_nonneg b z Δ _ _ hk x x))
  rw [pathGrade_even _ _ _ _ _ hk, ENNReal.toReal_zero,
    hopTraceTerm_odd _ _ _ _ _ (Nat.not_even_iff_odd.mp hk)]

theorem even_comparison (b Δ z : ℝ) : EvenOrderComparison b Δ z :=
  fun n k _ _ _ => degree_by_degree b Δ z n k

theorem physical_trace (b Δ z : ℝ) :
    FreeTrace b Δ z (oneStep b Δ z) (leftEnd b z) rightEnd :=
  free_trace_of_even _ _ _ (even_comparison b Δ z)

theorem gibbs_pressure (b Δ z : ℝ) :
    pressure b Δ z = Real.log (lambda b Δ z) - z/2 :=
  actual_pressure b Δ z fun _ => physical_trace b Δ z

theorem gibbs_asymptotic (b Δ z : ℝ) :
    ∃ A C γ : ℝ, 0 < A ∧ 0 < C ∧ 0 < γ ∧
      ∀ L : ℕ, 0 < L → |scaledPartition b Δ z (lambda b Δ z) L - A| ≤ C * Real.exp (-γ * L) := by
  obtain ⟨A,C,γ,hA,hC,hγ,h⟩ := path_amplitude b Δ z
  refine ⟨A,C,γ,hA,hC,hγ,?_⟩
  rintro (_|n) hn
  · contradiction
  have he := h (n+1) hn
  rwa [normalizedPaths,pathPartition,Nat.add_sub_cancel,← physical_trace b Δ z n,
    Complex.ofReal_re] at he

theorem gibbs_all_boundaries (b Δ z gL gR θ : ℝ) (periodic : Bool) :
    Tendsto (fun L : ℕ => Real.log (partition (exponent b z Δ gL gR θ periodic L)) / L)
        atTop (𝓝 (Real.log (lambda b Δ z) - z/2)) := by
  rw [← gibbs_pressure]
  exact pressure_xxz b Δ z gL gR θ periodic

end XXZ.AnnalsGibbs.Original
