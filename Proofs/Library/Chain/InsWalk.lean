import InsSplit

noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

abbrev Stream := ℕ → UnrestrictedRecord.Triple
def shift (Y : Stream) (m : ℕ) : Stream := fun i => Y (m+i)
def closedSite (Y : Stream) (i : ℕ) := ∃ s : Triple, Y i = UnrestrictedRecord.lift s
structure Walk {n : ℕ} (s : Triple) (y : Bits n) (B : Fin n → UnrestrictedRecord)
    (Y : Stream) : Prop where
  start : Y 0 = UnrestrictedRecord.lift s
  site : ∀ i : Fin n, Y (i.val+1) = ((Y i.val).2.1,B i,y i)

end XXZ.AnnalsGibbs.Original.Insertion
end
