import Converse
import Grades

/-! On an ordered closed trajectory the integrated diagonal energy is
the field of the initial configuration minus the sum of bond interactions.
The proof uses the current through each bond at each time. -/
noncomputable section
open MeasureTheory Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original
open Step61.Site.Fusion.Spin.Pass

variable {L : ℕ} {x y : Bits L} {w : List (HopEvent L)}

theorem HopChain.number (h : HopChain x y w) :
    ∑ k, occupation x k = ∑ k, occupation y k := by
  induction h with
  | nil => rfl
  | @cons y u e w he _ ih =>
    rw [ih]
    obtain ⟨j,_,hs⟩ := he
    split at hs <;> exact hs.total_occupation

def track (y : Bits L) (w : List (HopEvent L)) (t : ℝ) : Bits L :=
  fun i => decide (afterEvents y (prefixAt w t) i = 1)

theorem HopChain.at_time (h : HopChain x y w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1) (t : ℝ) :
    HopChain (track y w t) y (prefixAt w t) := by
  obtain ⟨v,hv⟩ := h.time_prefix ho t
  have he : track y w t = v := by
    funext i
    have hs : (if v i then 1 else 0 : ℤ) = afterEvents y (prefixAt w t) i := hv.site_balance i
    simp only [track, ← hs]
    cases v i <;> simp
  rwa [he]

def recordSite (x : Bits L) (B : ℕ → Record) (i : Fin L) : Triple :=
  (B i.val,B (i.val+1),x i)

theorem track_occupation (h : HopChain x x w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → Record) (he : ∀ i ≤ L, bondEvents w i = (B i).events)
    (i : Fin L) (t : ℝ) :
    occupation (track x w t) i = (atTime (recordSite x B i) t : ℝ) := by
  have ht := (h.at_time ho t).site_balance i
  rw [prefixAt,bondEvents_filter_time,bondEvents_filter_time,he _ i.isLt.le,he _ i.isLt] at ht
  have heq : (if track x w t i then 1 else 0 : ℤ) = atTime (recordSite x B i) t := ht
  rw [← heq,occupation]
  split <;> simp

def wallCost (x : Bits L) (B : ℕ → Record) (i : Fin L) : ℝ :=
  if h : i.val+1 < L then interaction (recordSite x B i) (recordSite x B ⟨i.val+1,h⟩) else 0

theorem track_cost (h : HopChain x x w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → Record) (he : ∀ i ≤ L, bondEvents w i = (B i).events) (i : Fin L) :
    IntegrableOn (fun t => adjacentDiffSq (track x w t) i) (Icc (0:ℝ) 1) ∧
    (∫ t in Icc (0:ℝ) 1, adjacentDiffSq (track x w t) i) = wallCost x B i := by
  have hm : Measurable (fun t => adjacentDiffSq (track x w t) i) := by
    have hm (k : Fin L) : Measurable (fun t => occupation (track x w t) k) := by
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

theorem diagonal_on_trajectory (b z Δ : ℝ) (h : HopChain x x w)
    (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (B : ℕ → Record) (he : ∀ i ≤ L, bondEvents w i = (B i).events) :
    (∫ t in Icc (0:ℝ) 1, diagonalEnergy b z Δ (track x w t)) =
      z * ((∑ i, occupation x i) - (L:ℝ)/2) - b * Δ * ∑ i, wallCost x B i := by
  let f (i : Fin L) (t : ℝ) := adjacentDiffSq (track x w t) i
  have hi (i : Fin L) (_ : i ∈ Finset.univ) :
      Integrable (f i) (volume.restrict (Icc (0:ℝ) 1)) :=
    (track_cost h ho B he i).1
  have hc (t : ℝ) : ∑ i, occupation (track x w t) i = ∑ i, occupation x i :=
    (h.at_time ho t).number
  simp only [diagonalEnergy,hc]
  rw [integral_sub (integrableOn_const (by simp))
    ((integrable_finsetSum Finset.univ hi).const_mul (b*Δ)),
    integral_const_mul (b * Δ), integral_finsetSum Finset.univ hi]
  have hv (i : Fin L) : (∫ t in Icc (0:ℝ) 1, f i t) = wallCost x B i :=
    (track_cost h ho B he i).2
  simp [hv]

end XXZ.AnnalsGibbs.Original
