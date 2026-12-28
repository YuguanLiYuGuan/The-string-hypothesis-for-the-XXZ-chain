import XXZ.PhaseThreeFrozenTotal

/-! Identify the leading coefficients, with their actual constants. -/
noncomputable section
open Polynomial Filter Finset
namespace XXZ.Step61.Fixed.Anchor.ShapeData
open FusionPhysicalFrozenAllColumns (Data)
open FusionPhysicalFrozenShift FusionPhysicalFrozenGrid
open FusionPhysicalFrozenColumnRoots FusionPhysicalFrozenHoleCounts FusionPhysicalFrozenAnnulus
variable {n : ℕ} {I : Type*} [Fintype I] {f : I → ℤ} {b : I → ℂ}

theorem split_const (dat : Data n f b) (e : ℤ) :
    left f b e * mid f b e * right f b e = 1 := by
  rw [←dat.prod,left,mid,right,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  split_ifs <;> first | omega | ring

theorem right_one (dat : Data n f b) (r : ℕ) : right f b r = 1 := by
  by_cases h : 0 < height f r
  · have lt := narrow dat h
    rw [show right f b r = mid f b ((r:ℤ)+1) * right f b (r+1:ℕ) by
      rw [right,mid,right,←prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      split_ifs <;> first | omega | ring, right_one dat (r+1),mul_one]
    simpa using mid_one dat (r+1)
  · rw [height_iff] at h
    apply prod_eq_one
    intro i _
    exact ite_eq_right (fun he => h ⟨i,he.le⟩)
termination_by height f r

theorem left_one (dat : Data n f b) (r : ℕ) : left f b r = 1 := by
  simpa only [mid_one dat r,right_one dat r,mul_one] using split_const dat r

theorem scale_one (dat : Data n f b) (r : ℕ) : FusionPhysicalFrozenGrid.scale f b (r+1) = 1 := by
  rw [FusionPhysicalFrozenGrid.scale,show ((r+1:ℕ):ℤ)-1=(r:ℤ) by omega,show ((r+1:ℕ):ℤ)+1=((r+2:ℕ):ℤ) by omega]
  simp only [left_one dat,right_one dat,one_mul,inv_one]

theorem reciprocal_P (dat : Data n f b) (r : ℕ) (z : ℂ) :
    reciprocalP f b r z = P f b r z := by
  rw [←FusionPhysicalFrozenRowFormula.eval_inverse,←ev,of_marks,of_marks,inverse_marks,
    ←(FusionPhysicalFrozenAllColumns.fixed dat r : marks f b r = inverses (marks f b r))]

theorem limit_hole (dat : Data n f b) {L : ℕ} (h : height f 0 = L) (i : Fin L)
    {B : ℂ[X]} (hb : Row (Anchor.gridSize (shape L f b) i) (evenRow i) (O f b i) B) :
    ∀ᶠ z in cofinite, limitValue L (i.val+1) f b z = B.eval z := by
  have ne (r:ℕ) : ∀ᶠ z : ℂ in cofinite, P f b (r:ℤ) z ≠ 0 := by
    filter_upwards [Filter.eventually_all.mpr (fun i => eventually_cofinite_ne (b i))] with z hz
    apply prod_ne_zero_iff.mpr
    intro k _
    split <;> simp [sub_ne_zero.mpr (hz k)]
  filter_upwards [eventually_cofinite_ne (0:ℂ),ne i,ne (i.val+2)] with z hz ha hc
  have e := G_eq dat h i
  rw [hb.factor] at e
  have t := congrArg (Polynomial.eval z) e
  rw [eval_mul, eval_mul,eval_sub,eval_one,eval_pow,eval_X] at t
  have h1 : ((i.val+1:ℕ):ℤ)-1 = i.val := by omega
  have h2 : ((i.val+1:ℕ):ℤ)+1 = ((i.val+2:ℕ):ℤ) := by omega
  rw [FusionPhysicalFrozenGrid.grid dat.nz (Nat.succ_pos _) hz
    (by rw [h1];exact reciprocal_P dat i z) (by rw [h2];exact reciprocal_P dat _ _)
    (by rw [h2];exact hc)]
  rw [h1,h2,mid_one dat,mid_one dat,scale_one dat,one_mul,one_mul,div_one,←t]
  have eq : P f b i z = P f b (i.val+2:ℕ) z * (occ (O f b i)).eval z := by
    rw [←ev,←ev,of_marks,of_marks,split dat, FusionPhysicalFrozenColumnRoots.add,eval_mul]
    push_cast
    rfl
  field_simp
  rw [eq]
  ring

theorem leading_hole (dat : Data n f b) (h : height f 0 = 2*n) (i : Fin (2*n))
    {B : ℂ[X]} (hb : Row (Anchor.gridSize (shape (2*n) f b) i) (evenRow i) (O f b i) B) :
    ∀ᶠ z in cofinite, leading n (i.val+1) f b z = z^(2*n-height f (i.val+1))* B.eval z := by
  filter_upwards [limit_hole dat h i hb, eventually_cofinite_ne (0:ℂ)] with z eq hn
  apply mul_left_cancel₀ (pow_ne_zero (height f (i.val+1)) hn)
  rw [leading_eq dat.nz dat.prod _ n hn,mid_one dat,one_mul,eq,←mul_assoc,←pow_add]
  have hh := (size_le (area dat h) i).2
  rw [tail dat h] at hh
  rw [Nat.add_sub_of_le hh]

end XXZ.Step61.Fixed.Anchor.ShapeData

