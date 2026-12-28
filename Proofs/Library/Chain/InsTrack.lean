import InsPath
import Trajectory

/-! Integrated diagonal energy along an open path. Adapted from
Trajectory.lean. No terminal equality or zero net flux is required. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ} {x y : Bits L} {w : List (HopEvent L)}

def recordSite (x : Bits L) (B : ℕ → UnrestrictedRecord) (i : Fin L) : Triple :=
  (B i.val,B (i.val+1),x i)

theorem track_occupation (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → UnrestrictedRecord) (he : ∀ i ≤ L, bondEvents w i = (B i).events)
    (i : Fin L) (t : ℝ) :
    occupation (track y w t) i = (atTime (recordSite y B i) t : ℝ) := by
  have ht := (h.at_time ho t).site_balance i
  rw [prefixAt,bondEvents_filter_time,bondEvents_filter_time,he _ i.isLt.le,he _ i.isLt] at ht
  have heq : (if track y w t i then 1 else 0 : ℤ) = atTime (recordSite y B i) t := ht
  rw [← heq,occupation]
  split <;> simp

def wallCost (y : Bits L) (B : ℕ → UnrestrictedRecord) (i : Fin L) : ℝ :=
  if h : i.val+1 < L then interaction (recordSite y B i) (recordSite y B ⟨i.val+1,h⟩) else 0

theorem track_cost (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → UnrestrictedRecord) (he : ∀ i ≤ L, bondEvents w i = (B i).events) (i : Fin L) :
    IntegrableOn (fun t => adjacentDiffSq (track y w t) i) (Icc (0:ℝ) 1) ∧
    (∫ t in Icc (0:ℝ) 1, adjacentDiffSq (track y w t) i) = wallCost y B i := by
  have hm : Measurable (fun t => adjacentDiffSq (track y w t) i) := by
    have hm (k : Fin L) : Measurable (fun t => occupation (track y w t) k) := by
      simp_rw [track_occupation h ho B he]
      exact (measurable_of_countable fun u : ℤ => (u:ℝ)).comp
        (atTime_measurable measurable_const measurable_id)
    unfold adjacentDiffSq
    split
    · exact ((hm i).sub (hm _)).pow_const _
    · exact measurable_const
  constructor
  · apply Integrable.mono' (g := fun _ => (1:ℝ))
      (integrableOn_const (by simp)) hm.aestronglyMeasurable
    exact .of_forall fun t => by
      unfold adjacentDiffSq
      split
      · unfold occupation
        split_ifs <;> norm_num
      · simp
  · unfold wallCost adjacentDiffSq
    split
    · simp only [interaction,track_occupation h ho B he]
    · simp

theorem diagonal_on_trajectory (b z Δ : ℝ) (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → UnrestrictedRecord) (he : ∀ i ≤ L, bondEvents w i = (B i).events) :
    (∫ t in Icc (0:ℝ) 1, diagonalEnergy b z Δ (track y w t)) =
      z * ((∑ i, occupation y i) - (L:ℝ)/2) - b * Δ * ∑ i, wallCost y B i := by
  let f (i : Fin L) (t : ℝ) := adjacentDiffSq (track y w t) i
  have hi (i : Fin L) (_ : i ∈ Finset.univ) :
      Integrable (f i) (volume.restrict (Icc (0:ℝ) 1)) :=
    (track_cost h ho B he i).1
  have hc (t : ℝ) : ∑ i, occupation (track y w t) i = ∑ i, occupation y i :=
    (h.at_time ho t).number
  simp only [diagonalEnergy,hc]
  rw [integral_sub (integrableOn_const (by simp))
    ((integrable_finsetSum Finset.univ hi).const_mul (b*Δ)),
    integral_const_mul (b * Δ), integral_finsetSum Finset.univ hi]
  have hv (i : Fin L) : (∫ t in Icc (0:ℝ) 1, f i t) = wallCost y B i :=
    (track_cost h ho B he i).2
  simp [hv]

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
