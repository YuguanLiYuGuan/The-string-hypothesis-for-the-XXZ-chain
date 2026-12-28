import InsLocalWord
import InsWindow

/-! Cut a free path precisely at its exterior sites, with both crossing
bonds belonging to the insertion. No division by a link weight. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Product Step61.Site.Fusion.Spin.Pass

def along (b z Δ : ℂ) (Y : ℕ → UnrestrictedRecord.Triple) (a n : ℕ) : ℂ :=
  ∏ i : Fin n, hopWeight b z Δ (Y (a+i.val)) (Y (a+i.val+1))

theorem along_add (b z Δ : ℂ) (Y : ℕ → UnrestrictedRecord.Triple) (a m n : ℕ) :
    along b z Δ Y a (m+n) = along b z Δ Y a m * along b z Δ Y (a+m) n := by
  unfold along
  rw [Fin.prod_univ_add]
  simp only [Fin.val_castAdd, Fin.val_natAdd, Nat.add_assoc]

theorem along_lift (b z Δ : ℂ) (Y : ℕ → Triple) (a n : ℕ) :
    along b z Δ (UnrestrictedRecord.lift ∘ Y) a n =
      ∏ i : Fin n, link b Δ z (Y (a+i.val)) (Y (a+i.val+1)) := rfl

variable {s t : Triple} {n d j : ℕ} {x : Bits n} {B : ℕ → UnrestrictedRecord}

def ends (d : ℕ) (x : Bits n) (B : ℕ → UnrestrictedRecord) (j : ℕ) : Bits d :=
  fun i => UnrestrictedRecord.terminal (sampleSite x B (j+1+i.val))

theorem along_extract (hd : 0 < d)
    (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1))
    (X : Physical d) (b z Δ : ℂ) :
    term (physical d) X b z Δ (spins d x j) ((s,t),interior d B j) =
      X (spins d x j) (ends d x B j) * along b z Δ (sampleSite x B) j (d+1) := by
  rw [term_eq_prod hd,output_extract hs ht]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => ?_)
  rw [node_extract hs ht i.val i.isLt.le,node_extract hs ht (i.val+1) i.isLt]
  rfl

theorem split_one (hd : 0 < d)
    (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1))
    (X : Physical d) (b z Δ : ℂ) (r : ℕ) :
    along b z Δ (sampleSite x B) 0 (j+(d+1)+r) * X (spins d x j) (ends d x B j) =
      along b z Δ (sampleSite x B) 0 j *
        term (physical d) X b z Δ (spins d x j) ((s,t),interior d B j) *
          along b z Δ (sampleSite x B) (j+d+1) r := by
  rw [along_extract hd hs ht, along_add, along_add _ _ _ _ 0 j (d+1), Nat.zero_add,
    Nat.zero_add, ← Nat.add_assoc j d 1]
  ring

end XXZ.AnnalsGibbs.Original.Insertion
end
