import XXZ.PhaseThreeFrozenShape

/-! From the degrees of the nested levels to the exact row counts.
The height here equals H, not the number of remaining columns. -/
noncomputable section
open Polynomial Finset Filter
namespace XXZ.Step61.Fixed.Anchor.ShapeData
open FusionPhysicalFrozenAllColumns (Data)
open FusionPhysicalFrozenShift
variable {n L : ℕ} {I : Type*} [Fintype I] {f : I → ℤ} {b : I → ℂ}

def shape (L : ℕ) (f : I → ℤ) (b : I → ℂ) : Shape L := fun i => occSize f b i.val

private theorem telescoping {F G : ℕ → ℕ} (h : ∀ i, F i = G i + F (i+1))
    {r N : ℕ} (hr : r ≤ N) :
    (∑ i ∈ range N, if r ≤ i then G i else 0) + F N = F r := by
  induction N, hr using Nat.le_induction with
  | base =>
    rw [sum_eq_zero (fun i hi => ite_eq_right (not_le.mpr (mem_range.mp hi))),zero_add]
  | succ N hN ih => rw [sum_range_succ,ite_eq_left hN,add_assoc,←h,ih]

theorem column (dat : Data n f b) (h : height f 0 = L) (i : Fin L) :
    col (shape L f b) i = FusionPhysicalFrozenShift.width f i := by
  have h0 := done dat h.le
  have he := height_step f L
  have w : FusionPhysicalFrozenShift.width f L = 0 := by omega
  have u := telescoping (width_step dat) i.isLt.le
  rw [w,add_zero,← Fin.sum_univ_eq_sum_range] at u
  exact u

theorem tail (dat : Data n f b) (h : height f 0 = L) (i : Fin L) :
    H (shape L f b) i = height f (i.val+1) := by
  have u := telescoping (height_step f) i.isLt
  rw [done dat h.le, add_zero, ← Fin.sum_univ_eq_sum_range] at u
  unfold H
  simp_rw [column dat h]
  exact u

theorem area (dat : Data n f b) (h : height f 0 = L) :
    mass (shape L f b) = L := by
  have u := telescoping (height_step f) (Nat.zero_le L)
  rw [done dat h.le,add_zero,h,←Fin.sum_univ_eq_sum_range] at u
  unfold mass
  simp_rw [column dat h]
  simpa using u

theorem parity_row (dat : Data n f b) (r : ℕ) (hr : Even r) :
    Even (occSize f b r) := by
  by_cases h : 0 < occSize f b r
  · have a := ((exact_row dat (occupied dat h)).odd_endpoint hr.add_one).1
    rw [grid_size dat] at a
    exact (Nat.even_add.mp a).mpr (even_two_mul _)
  · rw [Nat.eq_zero_of_not_pos h];exact Even.zero

theorem even_height (dat : Data n f b) (r : ℕ) (hr : Even r) :
    2 ∣ height f r := by
  by_cases h : 0 < height f r
  · have hh := height_step f r
    have ih := height_step f (r+1)
    have ww := width_step dat r
    have e2 := even_height dat (r+2) (hr.add (even_two))
    change 2 ∣ height f (r+1+1) at e2
    have e := even_iff_two_dvd.mp (parity_row dat r hr)
    omega
  · omega
termination_by height f r
decreasing_by
  have h1 := narrow dat h
  change height f (r+1+1) < height f r
  omega

theorem parity (dat : Data n f b) (h : height f 0 = L) (i : Fin L)
    (he : evenRow i = true) : 2 ∣ H (shape L f b) i := by
  rw [tail dat h]
  exact even_height dat _ (Nat.even_iff.mpr (of_decide_eq_true he))

theorem regular (dat : Data n f b) {r : ℕ} (hn : -1 ∈ O f b r) : Even (r+1) := by
  by_contra h
  have a : 0 < occSize f b r := Multiset.card_pos.mpr (fun hz => by rw [hz] at hn; simp at hn)
  have c := ((exact_row dat (occupied dat a)).odd_endpoint (Nat.not_even_iff_odd.mp h)).2
  apply c
  exact (mem_roots (occ_monic (O f b r)).ne_zero).mp (by rw [occ_roots];exact hn)

theorem grid (dat : Data n f b) (h : height f 0 = L) (i : Fin L) :
    gridSize (shape L f b) i = FusionPhysicalFrozenGrid.gridSize f (i.val+1) := by
  rw [gridSize,tail dat h,grid_size dat]
  rfl

theorem G_eq (dat : Data n f b) (h : height f 0 = L) (i : Fin L) :
    G (gridSize (shape L f b) i) (evenRow i) =
    FusionPhysicalAnnulus.U (i.val+1)*(1-X^(FusionPhysicalFrozenGrid.gridSize f (i.val+1))) := by
  rw [G,grid dat h,evenRow,FusionPhysicalAnnulus.U,mul_comm]
  simp [Nat.even_iff,add_comm]

theorem row_exists (dat : Data n f b) (h : height f 0 = L) (i : Fin L)
    (hpos : 0 < height f (i.val)) :
    ∃ B, Row (gridSize (shape L f b) i) (evenRow i) (O f b i.val) B := by
  have r := exact_row dat hpos
  obtain ⟨B,e⟩ := r.grid
  have d : gridSize (shape L f b) i = occSize f b i.val + 2 * height f (i.val+1) :=
    (grid dat h i).trans (grid_size dat i.val)
  have dz : 0 < gridSize (shape L f b) i := by
    have := height_step f i.val
    have := width_step dat i.val
    have := height_step f (i.val+1)
    omega
  exact ⟨B,make_row dz ((G_eq dat h i).trans e) r.positive_endpoint
    (fun hv => (Nat.even_add.mp (d ▸ hv : Even (occSize f b i.val + 2*height f (i.val+1)))).mpr
      (even_two_mul _)) (nz dat i.val) (reciprocal dat i.val)⟩

end XXZ.Step61.Fixed.Anchor.ShapeData

