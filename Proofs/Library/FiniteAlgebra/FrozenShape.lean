import XXZ.PhaseThreeFrozenMass
import XXZ.PhaseThreeFrozenCapacity
import XXZ.PhaseThreeAnchorData

/-! Consequences of the physical reading of the layers.
Row r+1 is indexed from r = 0. -/

noncomputable section
open Polynomial Finset Filter
namespace XXZ.Step61.Fixed.Anchor.ShapeData
open FusionPhysicalFrozenRows FusionPhysicalFrozenColumnRoots FusionPhysicalFrozenHoleCounts
open FusionPhysicalFrozenDescent FusionPhysicalFrozenAllColumns FusionPhysicalFrozenShift
open FusionPhysicalFrozenGrid (mid above rowSize)
variable {n : ℕ} {I : Type*} [Fintype I] {f : I → ℤ} {b : I → ℂ}

def O (f : I → ℤ) (b : I → ℂ) (r : ℕ) := FusionPhysicalFrozenDescent.columns f b (r+1)
def occSize (f : I → ℤ) (b : I → ℂ) (r : ℕ) := (O f b r).card

theorem count (f : I → ℤ) (b : I → ℂ) (e : ℤ) :
    (marks f b e).card = rowSize f e := by
  simp only [marks,rowSize, Multiset.card_map,Finset.sum_boole,Nat.cast_id]; rfl

theorem split (dat : Data n f b) (r : ℕ) :
    marks f b r = marks f b ((r:ℤ)+2) + O f b r := by
  have d := dat.nest (e:=r) (by omega)
  rw [of_marks,of_marks] at d
  have le : marks f b ((r:ℤ)+2) ≤ marks f b r := by
    simpa only [FusionPhysicalFrozenColumnRoots.roots] using
      Polynomial.roots.le_of_dvd (FusionPhysicalFrozenColumnRoots.monic _).ne_zero d
  unfold O FusionPhysicalFrozenDescent.columns
  push_cast
  rw [add_sub_cancel_right,show (r:ℤ)+1+1=r+2 by omega,add_tsub_cancel_of_le le]

theorem sizes (dat : Data n f b) (r : ℕ) :
    rowSize f r = rowSize f ((r:ℤ)+2) + occSize f b r := by
  simpa only [count,Multiset.card_add,occSize] using congrArg Multiset.card (split dat r)

theorem width_step (dat : Data n f b) (r : ℕ) :
    FusionPhysicalFrozenShift.width f r = occSize f b r + FusionPhysicalFrozenShift.width f (r+1) := by
  simp only [FusionPhysicalFrozenShift.width,Nat.cast_add,Nat.cast_one,show (r:ℤ)+1+1=r+2 by omega]
  have := sizes dat r
  omega

theorem occupied (dat : Data n f b) {r : ℕ} (h : 0 < occSize f b r) :
    0 < height f r := by
  have := height_step f r
  have := width_step dat r
  omega

theorem narrow (dat : Data n f b) {r : ℕ} (h : 0 < height f r) :
    height f (r+1) < height f r := by
  have st := height_step f r
  suffices FusionPhysicalFrozenShift.width f r ≠ 0 by omega
  intro eq
  obtain ⟨i,hi⟩ := (height_iff r).mp h
  have ext (k : ℕ) : FusionPhysicalFrozenShift.width f (r+k) = 0 := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      have := width_step dat (r+k)
      change FusionPhysicalFrozenShift.width f (r+k+1) = 0
      omega
  have low := ext ((f i-r).toNat)
  have a : rowSize f (r+(f i-r).toNat : ℕ) = 0 := by unfold FusionPhysicalFrozenShift.width at low;omega
  have bnd := Finset.single_le_sum (f:=fun k => if f k=((r+(f i-r).toNat:ℕ):ℤ) then 1 else 0)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  change (if f i=((r+(f i-r).toNat:ℕ):ℤ) then 1 else 0) ≤ rowSize f (r+(f i-r).toNat:ℕ) at bnd
  rw [a, if_pos (by omega)] at bnd
  omega

theorem done (dat : Data n f b) {r : ℕ} (h : height f 0 ≤ r) : height f r = 0 := by
  by_contra! hn
  have desc (s : ℕ) (hs : 0 < height f s) : height f s + s ≤ height f 0 := by
    induction s with
    | zero => omega
    | succ k ih =>
      have := height_step f k
      have l : 0 < height f k := by omega
      have := narrow dat l
      specialize ih l
      omega
  have := desc r (by omega)
  omega

theorem reciprocal (dat : Data n f b) (r : ℕ) :
    O f b r = inverses (O f b r) := by
  have ha := fixed dat r
  have hc : Fixed f b ((r:ℤ)+2) := by simpa using fixed dat (r+2)
  unfold Fixed at ha hc
  rw [split dat r, invert_add, ←hc] at ha
  exact add_left_cancel ha

theorem nz (dat : Data n f b) (r : ℕ) : ∀ y ∈ O f b r, y ≠ 0 := by
  intro y hy
  have hm : y ∈ marks f b r := by rw [split dat]; exact Multiset.mem_add.mpr (.inr hy)
  obtain ⟨i,_,rfl⟩ := member hm
  exact dat.nz i

theorem grid_size (dat : Data n f b) (r : ℕ) :
    FusionPhysicalFrozenGrid.gridSize f (r+1) = occSize f b r + 2*height f (r+1) := by
  have h := height_grid f r
  have := sizes dat r
  push_cast at h
  omega

theorem exact_row (dat : Data n f b) {r : ℕ} (h : 0 < height f r) :
    FusionPhysicalFrozenAllColumns.Row f b (r+1) :=
  physical dat (Nat.succ_pos _) (by simpa using (height_iff r).mp h)

theorem constant (dat : Data n f b) (r : ℕ) : (occ (O f b r)).eval 0 = 1 := by
  by_cases h : 0 < occSize f b r
  · exact occ_constant (nz dat r) (reciprocal dat r) (exact_row dat (occupied dat h)).positive_endpoint
  · have e : O f b r = 0 := Multiset.card_eq_zero.mp (show occSize f b r = 0 by omega)
    simp [e, occ]

theorem mid_one (dat : Data n f b) (r : ℕ) : mid f b r = 1 := by
  suffices hh : (occ (marks f b r)).eval 0 = 1 by
    change (poly (marks f b r)).eval 0 = 1 at hh
    rw [← of_marks,ev] at hh
    simpa [FusionPhysicalFrozenGrid.P,mid] using hh
  by_cases h : 0 < height f r
  · rw [split dat r,show occ (marks f b ((r:ℤ)+2) + O f b r) =
        occ (marks f b ((r:ℤ)+2)) * occ (O f b r) from FusionPhysicalFrozenColumnRoots.add _ _,
      eval_mul,constant dat,mul_one]
    have lt : height f (r+2) < height f r := by
      have := narrow dat h
      have := height_step f (r+1)
      change height f (r+1+1) < height f r
      omega
    have ih := mid_one dat (r+2)
    change (poly (marks f b ((r:ℤ)+2))).eval 0 = 1
    rw [←of_marks,ev]
    simpa [FusionPhysicalFrozenGrid.P,mid] using ih
  · have hz : marks f b r = 0 := by
      apply Multiset.eq_zero_of_forall_notMem
      intro x hx
      obtain ⟨i,hi,_⟩ := member hx
      exact h ((height_iff _).mpr ⟨i,hi.ge⟩)
    simp [hz,occ]
termination_by height f r

end XXZ.Step61.Fixed.Anchor.ShapeData

