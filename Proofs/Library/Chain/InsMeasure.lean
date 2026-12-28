import InsAccept
import InsFlats
import InsWordTrace

/-! Exchange the sum over chronological orders with the integral over
the individual unrestricted bond records. At ties we make no claim. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass Batch
variable {L k : ℕ} {ℓ : Fin L → ℕ}

theorem packed_count (σ : Slot ℓ → Bool) {u : Slot ℓ → ℝ} (hu : u ∈ block ℓ) :
    count (pack σ u) = ∑ i, ℓ i :=
  Finset.sum_congr rfl fun i _ => by rw [packed σ hu, List.length_ofFn]

theorem project {e : Fin k ≃ Slot ℓ} (he : Ordered e) (σ : Slot ℓ → Bool)
    (t : Fin k → ℝ) (hb : t ∘ e.symm ∈ block ℓ) :
    ∀ m ≤ L, bondEvents (word (tags ⟨ℓ,σ,e,he⟩) t) m =
      (records (pack σ (t ∘ e.symm)) m).events := by
  rintro (_|m) hm
  · exact bondEvents_left _
  · let i : Fin L := ⟨m,hm⟩
    rw [show m + 1 = i.val + 1 from rfl, records_succ, packed σ hb i]
    exact bondEvents_ofFn he σ t i

theorem pack_density {e : Fin k ≃ Slot ℓ} (he : Ordered e)
    (σ : Slot ℓ → Bool) (b z Δ : ℝ) (x y : Bits L) {t : Fin k → ℝ}
    (ht : t ∈ EventTimes.ordered (· < ·)) :
    density b z Δ k x y (pack σ (t ∘ e.symm)) =
      openCharge b Δ z x y (tags ⟨ℓ,σ,e,he⟩) t := by
  let w := word (tags ⟨ℓ,σ,e,he⟩) t
  have ho : w.Pairwise fun a b => a.2.1 < b.2.1 := List.pairwise_ofFn.mpr ht.2
  have hm : ∀ a ∈ w, a.2.1 ∈ Ioo (0:ℝ) 1 := List.forall_mem_ofFn_iff.mpr ht.1
  have hb : t ∘ e.symm ∈ block ℓ := fun i =>
    ⟨fun _ => ht.1 _,fun _ _ hij => ht.2 _ _ (he i _ _ hij)⟩
  have hc : ∑ i, ℓ i = k := by
    simpa [Slot,Fintype.card_sigma] using (Fintype.card_congr e).symm
  let B := pack σ (t ∘ e.symm)
  have hj := project he σ t hb
  have ha : Accept x y B ↔ HopChain x y w := by
    rw [Accept,vacuum_iff]
    exact accept_iff (records B) ho hm hj
  rw [density,packed_count σ hb,hc,openCharge]
  by_cases hw : HopChain x y w
  · rw [ite_eq_left (And.intro rfl (ha.mpr hw)),ite_eq_left hw,
      diagonal_on_trajectory b z Δ hw ho (records B) hj]
    rfl
  · rw [ite_eq_right (show ¬ (k = k ∧ Accept x y B) from fun h => hw (ha.mp h.2)),
      ite_eq_right hw]

theorem chart_density (b z Δ : ℝ) (k : ℕ) (x y : Bits L) (σ : Slot ℓ → Bool) :
    (∫⁻ B, density b z Δ k x y B ∂chart σ) =
      ∑' e : {e : Fin k ≃ Slot ℓ // Ordered e},
        ∫⁻ t in EventTimes.ordered (· < ·), openCharge b Δ z x y (tags ⟨ℓ,σ,e⟩) t := by
  rw [chart,lintegral_map (density_measurable b z Δ k x y) (pack_meas _)]
  by_cases h : ∑ i, ℓ i = k
  · rw [shuffle_slot h]
    refine tsum_congr fun e => ?_
    exact setLIntegral_congr_fun (EventTimes.measurable_ordered _)
      fun _ ht => pack_density e.property σ b z Δ x y ht
  · have hi : IsEmpty {e : Fin k ≃ Slot ℓ // Ordered e} := by
      refine ⟨fun e => h ?_⟩
      simpa [Slot,Fintype.card_sigma] using (Fintype.card_congr e.val).symm
    rw [tsum_empty]
    have hz (u) (hu : u ∈ block ℓ) : density b z Δ k x y (pack σ u) = 0 := by
      simp [density,packed_count σ hu,h]
    exact (setLIntegral_congr_fun (measurable_block ℓ) hz).trans lintegral_zero

abbrev bonds (L : ℕ) := Measure.pi (fun _ : Fin L => law)

theorem integral_density (b z Δ : ℝ) (k : ℕ) (x y : Bits L) :
    (∫⁻ B, density b z Δ k x y B ∂bonds L) = openGrade b z Δ k x y := by
  let F := fun tag : Fin k → Fin L × Bool =>
    ∫⁻ t in EventTimes.ordered (· < ·), openCharge b Δ z x y tag t
  change _ = ∑ tag, F tag
  have he : (∑' a, F a) = ∑ a, F a := tsum_fintype _
  rw [bonds, chart_sum,lintegral_sum_measure,← he,← tsum_tags F]
  unfold Data
  rw [tsum_sigma']
  refine tsum_congr fun ℓ => ?_
  rw [lintegral_sum_measure,tsum_prod']
  exact tsum_congr fun σ => chart_density b z Δ k x y σ

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
