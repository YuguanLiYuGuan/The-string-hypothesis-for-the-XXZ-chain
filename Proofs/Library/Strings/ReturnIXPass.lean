import StringsIX.ReturnIXSite
import StringsIX.ReturnIXList

/-! The normalized pass is the existing physical matrix row for any
permutation of the sites. Reading a word in multiplication order
puts the derivative site at the left of its return. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

abbrev Letter := Bool × Bool

def letters (π : Equiv.Perm (Fin n)) (x y : Bits n) : List Letter :=
  (List.ofFn (fun j => (x (π j),y (π j)))).reverse

theorem letters_length (π : Equiv.Perm (Fin n)) (x y : Bits n) :
    (letters π x y).length = n := by simp [letters]

theorem scalar_letters (d : Letter → ℂ) (π : Equiv.Perm (Fin n)) (x y : Bits n) :
    Returns.scalar d (letters π x y) = ∏ j, d (x j,y j) := by
  rw [Returns.scalar,letters,List.map_reverse,List.prod_reverse,List.map_ofFn,Fin.prod_ofFn]
  exact Equiv.prod_comp π (fun j => d (x j,y j))

def bitSign (a : Bool) (x : Bits n) := ∏ i, c.spinSign a (x i)
def diagonalD (a : Bool) (n : ℕ) : Product.Physical n := Matrix.diagonal (c.bitSign a)
def stay (a : Bool) (xy : Letter) :=
  c.spinSign a xy.1 * (if xy.1 = xy.2 then 1 else 0)
def rawBlock (κ : ℂ) (xy : Letter) := block c.s (c.eta κ) ((c.w-κ)/2) xy.1 xy.2

def normPass (π : Equiv.Perm (Fin n)) (i j : c.Height) (κ : ℂ) : Product.Physical n :=
  (c.scale κ ^ n)⁻¹ • row c.s (c.eta κ) ((c.w-κ)/2) π i j

theorem raw_entry (π : Equiv.Perm (Fin n)) (i j : c.Height) (κ : ℂ) (x y : Bits n) :
    row c.s (c.eta κ) ((c.w-κ)/2) π i j x y =
      run (c.rawBlock κ) (letters π x y) i j := by
  rw [row_entry,run,letters,List.map_reverse,List.map_ofFn]
  rfl

theorem scale_run (κ : ℂ) (w : List Letter) :
    run (fun x => c.localBlock x κ) w = (c.scale κ)⁻¹ ^ w.length • run (c.rawBlock κ) w := by
  induction w with
  | nil => simp [run_nil]
  | cons x w ih =>
    rw [run_cons,ih,run_cons,List.length_cons,pow_succ']
    change ((c.scale κ)⁻¹ • c.rawBlock κ x) * _ = _
    rw [Matrix.smul_mul,Matrix.mul_smul,smul_smul]

theorem pass_entry (π : Equiv.Perm (Fin n)) (i j : c.Height) (κ : ℂ) (x y : Bits n) :
    c.normPass π i j κ x y =
      run (fun xy => c.localBlock xy κ) (letters π x y) i j := by
  rw [normPass,Matrix.smul_apply,c.raw_entry,c.scale_run,letters_length,inv_pow,
    Matrix.smul_apply]

theorem bitSign_sq (a : Bool) (x : Bits n) :
    c.bitSign a x*c.bitSign a x = 1 := by
  simp only [bitSign,← Finset.prod_mul_distrib,c.spinSign_sq,Finset.prod_const_one]

theorem diagonalD_sq (a : Bool) (n : ℕ) :
    c.diagonalD a n * c.diagonalD a n = 1 := by
  ext x y
  rw [diagonalD,Matrix.mul_diagonal,Matrix.diagonal_apply,Matrix.one_apply]
  split
  next h => rw [h,c.bitSign_sq]
  exact zero_mul _

theorem end_row (a : Bool) :
    EndRow (fun xy => c.localBlock xy 0) (c.terminal a) (c.stay a) :=
  c.terminal_entry a

theorem diagonal_entry (π : Equiv.Perm (Fin n)) (x y : Bits n) (a : Bool) :
    Returns.scalar (c.stay a) (letters π x y) = c.diagonalD a n x y := by
  rw [scalar_letters,diagonalD,Matrix.diagonal_apply]
  by_cases he : x = y
  · subst y; simp [stay,bitSign]
  rw [ite_eq_right he]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp he
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  simp [stay,hj]

theorem pass_start (π : Equiv.Perm (Fin n)) (a : Bool) (j : c.Height) :
    c.normPass π (c.terminal a) j 0 =
      ((1 : EndSpace c.s) (c.terminal a) j) • c.diagonalD a n := by
  ext x y
  rw [pass_entry,(c.end_row a).run,c.diagonal_entry,Matrix.smul_apply,smul_eq_mul,mul_comm]

theorem endpoint_pass (π : Equiv.Perm (Fin n)) (a : Bool) :
    c.normPass π (c.terminal a) (c.terminal a) 0 = c.diagonalD a n := by
  rw [c.pass_start,Matrix.one_apply_eq,one_smul]

#print axioms XXZ.StringsIX.Resonance.Model.pass_entry
#print axioms XXZ.StringsIX.Resonance.Model.diagonalD_sq
#print axioms XXZ.StringsIX.Resonance.Model.pass_start
#print axioms XXZ.StringsIX.Resonance.Model.endpoint_pass
end XXZ.StringsIX.Resonance.Model
end
