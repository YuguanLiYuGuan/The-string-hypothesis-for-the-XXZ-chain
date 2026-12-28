import InsBlock
import InsFlats

/-! Locate a contiguous insertion in an arbitrary path, including both
crossing bonds. Indices j and j+d+1 are the exterior sites. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.Insertion
open Step61.Site.Fusion.Spin.Pass

variable {d n : ℕ}
def extend (x : Bits n) (j : ℕ) := if hj : j < n then x ⟨j,hj⟩ else false

def sampleSite (x : Bits n) (B : ℕ → UnrestrictedRecord) (j : ℕ) :
    UnrestrictedRecord.Triple := (B j,B (j+1),extend x j)

def spins (d : ℕ) (x : Bits n) (j : ℕ) : Bits d :=
  fun i => extend x (j+1+i.val)

def interior (d : ℕ) (B : ℕ → UnrestrictedRecord) (j : ℕ) : Interior d :=
  fun i => B (j+2+i.val)

theorem sampleSite_eq (x : Bits n) (B : ℕ → UnrestrictedRecord) (i : Fin n) :
    sampleSite x B i.val = UnrestrictedRecord.recordSite x B i := by
  simp [sampleSite,extend,i.isLt,UnrestrictedRecord.recordSite]

variable {s t : Triple} {x : Bits n} {B : ℕ → UnrestrictedRecord} {j : ℕ}

theorem bond_extract (hd : 0 < d)
    (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1)) (i : ℕ) (hi : i ≤ d) :
    bond ((s,t),interior d B j) i = B (j+1+i) := by
  by_cases h : i = 0
  · subst i
    exact congrArg (fun u => u.2.1) hs
  by_cases h' : i-1 < d-1
  · simp only [bond, ite_eq_right h, dite_eq_left h',interior]
    congr 1
    omega
  · have e : i = d := by omega
    simp only [bond,ite_eq_right h,dite_eq_right h']
    rw [show j+1+i = j+d+1 by omega]
    exact congrArg Prod.fst ht

theorem site_extract (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1)) (i : Fin d) :
    site (spins d x j) ((s,t),interior d B j) i = sampleSite x B (j+1+i.val) := by
  rw [site,bond_extract (d:=d) (Nat.zero_lt_of_lt i.isLt) hs ht _ i.isLt.le,
    bond_extract (d:=d) (Nat.zero_lt_of_lt i.isLt) hs ht _ i.isLt]
  rfl

theorem node_extract (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1)) (i : ℕ) (hi : i ≤ d+1) :
    node (spins d x j) ((s,t),interior d B j) i = sampleSite x B (j+i) := by
  cases i with
  | zero => exact hs
  | succ i =>
    by_cases h : i < d
    · rw [node, dite_eq_left h,site_extract hs ht]
      rw [show j+1+i = j+(i+1) by omega]
    · rw [node, dite_eq_right h,show i = d by omega]
      exact ht

theorem output_extract (hs : UnrestrictedRecord.lift s = sampleSite x B j)
    (ht : UnrestrictedRecord.lift t = sampleSite x B (j+d+1)) :
    (physical d).output (spins d x j) ((s,t),interior d B j) =
      fun i : Fin d => UnrestrictedRecord.terminal (sampleSite x B (j+1+i.val)) := by
  funext i
  exact congrArg UnrestrictedRecord.terminal (site_extract hs ht i)

theorem balanced_site {i : ℕ} (x : Bits n) (h₀ : total (B i).events = 0)
    (h₁ : total (B (i+1)).events = 0) :
    ∃ s : Triple, UnrestrictedRecord.lift s = sampleSite x B i :=
  ⟨(⟨_,(B i).increasing,(B i).times,h₀⟩,⟨_,(B (i+1)).increasing,(B (i+1)).times,h₁⟩,extend x i),
    rfl⟩

end XXZ.AnnalsGibbs.Original.Insertion
end
