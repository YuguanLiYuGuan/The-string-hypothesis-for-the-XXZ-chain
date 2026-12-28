import XXZ.PhaseThreeTangentLimit
import XXZ.PhaseThreeFrozenEqual
import XXZ.PhaseThreeTangentRow

/-! The contribution of a difference at one active height. The two
terms are related by reciprocal evaluation. All occurrences of the
higher layer cancel before using polynomial interpolation. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Anchor.RowDiff
open FusionPhysicalFrozenRows Comparison
variable {n : ℕ} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}
    {p p' : ℕ → Line n} {δ : ℕ → ℂ} {D : ℕ → Polynomial ℂ}


open Polynomial
open FusionPhysicalFrozenColumnRoots (of_marks marks)
open FusionPhysicalFrozenGrid (left above rowSize gridSize invP)
open FusionPhysicalFrozenHoleCounts (level ev)
open FusionPhysicalFrozenAllColumns (Data)
open ShapeData (O)
theorem level_split (dat : Data n f b) (r : ℕ) :
    level f b r = level f b (r+2:ℕ) * occ (O f b r) := by
  rw [of_marks,of_marks,ShapeData.split dat,FusionPhysicalFrozenColumnRoots.add]
  push_cast
  rfl

private theorem level_inv (dat : Data n f b) (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (level f b r).eval z⁻¹ = (level f b r).eval z / z^(rowSize f r) := by
  rw [ev,ev,invP f b dat.nz _ hz,ShapeData.mid_one dat,one_mul,ShapeData.reciprocal_P dat]

private theorem occ_inverse (dat : Data n f b) (r : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (occ (O f b r)).eval z⁻¹ = (occ (O f b r)).eval z / z^(O f b r).card := by
  have he := occ_inv (ShapeData.nz dat r) hz
  rw [ShapeData.constant dat,one_mul,← ShapeData.reciprocal dat] at he
  exact (eq_div_iff (pow_ne_zero _ hz)).mpr ((mul_comm _ _).trans he.symm)

private theorem row_size (dat : Data n f b) (r : ℕ) :
    FusionPhysicalFrozenGrid.gridSize f (r+1) =
      (above f r + above f (r+2:ℕ) + rowSize f (r+2:ℕ)) * 2 + (O f b r).card := by
  have hs := ShapeData.sizes dat r
  unfold ShapeData.occSize at hs
  rw [FusionPhysicalFrozenGrid.gridSize]
  push_cast
  rw [add_sub_cancel_right,show (r:ℤ)+1+1=r+2 by omega]
  omega

private theorem leading_algebra (x y l m u v p o R S : ℂ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hl : l ≠ 0) (_hm : m ≠ 0) (hp : p ≠ 0) (ho : o ≠ 0) :
    ((-2:ℂ)⁻¹ * v * u) * (y⁻¹ * (p/l)) * (y*p) *
      (2*(x*R*p*(y*p))/(x*(p*o)*(y*p)*(x*(p*o)*(y*p))) -
       2*(x⁻¹*(S/m)*(p/l)*(y⁻¹*(p/l))) /
         (x⁻¹*(p/l*(o/m))*(y⁻¹*(p/l))*(x⁻¹*(p/l*(o/m))*(y⁻¹*(p/l))))) =
      (v/(x*y*l))*u*((x*y*l)^2*m*S-R)/o^2 := by
  field_simp
  ring

def adjust (f : Fin (2*n) → ℤ) (r : ℕ) : ℤ :=
  ((2*n:ℕ):ℤ) - (↑(above f r + above f (r+2:ℕ) + rowSize f (r+2:ℕ)) : ℤ)

set_option maxHeartbeats 550000 in
theorem leading_formula (dat : Data n f b) (r : ℕ) (hd : D (r+2) = 0) {R S : ℂ[X]}
    (hR : D r = C (left f b r) * X^(above f r) * R * level f b ((r:ℤ)+2))
    (hS : ∀ z : ℂ, z ≠ 0 → S.eval z = z^(O f b r).card * R.eval z⁻¹) :
    ∀ᶠ z in cofinite, leading f b D r z = z^adjust f r * (if Even (r+1) then 1+z else 1) *
      (z^(FusionPhysicalFrozenGrid.gridSize f (r+1))*S.eval z-R.eval z) / (occ (O f b r)).eval z ^ 2 := by
  have np : level f b (r+2:ℕ) ≠ 0 := by
    rw [of_marks]
    exact (FusionPhysicalFrozenColumnRoots.monic _).ne_zero
  filter_upwards [eventually_eval_ne_zero_cofinite np,
    eventually_eval_ne_zero_cofinite (occ_monic (O f b r)).ne_zero,eventually_cofinite_ne 0]
      with z hp ho hz
  have hr : R.eval z⁻¹ = S.eval z / z^(O f b r).card := by
    rw [hS _ hz,mul_div_cancel_left₀ _ (pow_ne_zero _ hz)]
  rw [ShapeData.left_one dat,map_one,one_mul,show (r:ℤ)+2 = ((r+2:ℕ):ℤ) by omega] at hR
  simp only [leading,slope,factorW,hd,hR,eval_zero,mul_zero,add_zero,eval_mul,
    eval_pow,eval_X,layer_eval dat,level_split dat r,level_inv dat (r+2) hz,
    occ_inverse dat r hz,hr,inv_pow]
  rw [row_size dat,adjust,zpow_sub₀ hz,zpow_natCast,zpow_natCast,
    pow_add _ _ (O f b r).card,pow_mul z _ 2,pow_add,pow_add]
  exact leading_algebra _ _ _ _ _ _ _ _ _ _ (pow_ne_zero _ hz)
    (pow_ne_zero _ hz) (pow_ne_zero _ hz) (pow_ne_zero _ hz) hp ho

end XXZ.Step61.Fixed.Anchor.RowDiff
