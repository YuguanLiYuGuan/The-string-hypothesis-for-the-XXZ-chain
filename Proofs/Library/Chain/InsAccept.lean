import InsPath
import Trajectory
import ChronoTrack

/-! For an ordered list of hops the local tests determine the endpoint.
The final bond is empty because the chain has free ends. -/
noncomputable section
open Set
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass

theorem accept_iff {L : ℕ} {w : List (HopEvent L)} {x y : Bits L}
    (B : ℕ → UnrestrictedRecord) (ho : w.Pairwise fun a b => a.2.1 < b.2.1)
    (ht : ∀ a ∈ w, a.2.1 ∈ Ioo (0:ℝ) 1)
    (he : ∀ i ≤ L, bondEvents w i = (B i).events) :
    ((B L).events = [] ∧ ∀ i : Fin L,
      legal (B i.val, B (i.val+1), y i) ∧ terminal (B i.val, B (i.val+1), y i) = x i) ↔
      HopChain x y w := by
  have htime (i : Fin L) (t : ℝ) :
      afterEvents y (prefixAt w t) i = atTime (B i.val, B (i.val+1), y i) t := by
    rw [afterEvents, prefixAt, bondEvents_filter_time, bondEvents_filter_time,
      he _ i.isLt.le, he _ i.isLt]
    rfl
  have hfinal {u : Bits L} (h : HopChain u y w) (i : Fin L) :
      terminal (B i.val, B (i.val+1), y i) = u i := by
    rw [terminal, ← htime]
    exact congrFun (Chronology.track_final h (r := 1) (fun a ha => (ht a ha).2.le)) i
  constructor
  · rintro ⟨hr, ha⟩
    have hb (a : HopEvent L) (ha : a ∈ w) : a.1.val + 1 < L := by
      by_contra hn
      have h : a.1.val + 1 = L := by omega
      have hm : a.2 ∈ bondEvents w L :=
        List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, decide_eq_true h⟩, rfl⟩
      rw [he _ le_rfl, hr] at hm
      exact List.not_mem_nil hm
    have hp (a : HopEvent L) (hm : a ∈ w) (i : Fin L) :
        afterEvents y (prefixAt w a.2.1) i ∈ Icc (0:ℤ) 1 := by
      rw [htime]
      exact (ha i).1 _ (Ioo_subset_Icc_self (ht a hm))
    obtain ⟨u, hu, _⟩ := chain_of_prefix ho hb hp
    have hu' : u = x := funext fun i => (hfinal hu i).symm.trans (ha i).2
    rwa [hu'] at hu
  · intro h
    refine ⟨(he _ le_rfl).symm.trans h.bondEvents_right, fun i => ⟨?_, hfinal h i⟩⟩
    intro t _
    have hs : (if track y w t i then 1 else 0 : ℤ) = afterEvents y (prefixAt w t) i :=
      (h.at_time ho t).site_balance i
    rw [← htime, ← hs]
    split <;> simp

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
