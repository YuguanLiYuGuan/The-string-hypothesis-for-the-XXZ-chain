import StringsIX.HighestIXExtreme
import Mathlib.Data.Matrix.Basic

/-! Multiplication in the extra site's finite-dimensional height
space. Number heights from either end, so the non-diagonal step
always increases the level in these coordinates. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Ends
open Complex Finset Step61.Site.Fusion
set_option maxHeartbeats 600000

variable {s : ℕ} (r : Equiv.Perm (Fin s)) (η d : ℂ)
abbrev Mat (s : ℕ) := Matrix (Fin s) (Fin s) ℂ

def onLevel (j : ℕ) (a : Fin s → ℂ) : Mat s :=
  Matrix.of fun i k => if (r i).val = (r k).val + j then a k else 0

def band (b : ℕ) (a : ℕ → ℂ) : Mat s :=
  Matrix.of fun i l => if (r i).val = (r l).val + b then a (r i).val else 0

theorem contract (j b : ℕ) (a : ℕ → ℂ) (v : Fin s → ℂ) :
    band r b a * onLevel r j v =
      onLevel r (j+b) (fun k => a ((r k).val + (j+b)) * v k) := by
  ext i k
  simp only [Matrix.mul_apply,band,onLevel,Matrix.of_apply]
  by_cases he : (r i).val = (r k).val + (j+b)
  · rw [ite_eq_left he]
    let l := r.symm ⟨(r k).val+j,by omega⟩
    have hl : (r l).val = (r k).val+j := by simp [l]
    rw [sum_eq_single l]
    · rw [ite_eq_left hl,ite_eq_left (by omega : (r i).val = (r l).val+b),he]
    · intro u _ hu
      have h : (r u).val ≠ (r k).val+j := fun h =>
        hu (r.injective (Fin.ext (h.trans hl.symm)))
      rw [ite_eq_right h,mul_zero]
    simp
  rw [ite_eq_right he]
  refine sum_eq_zero fun u _ => ?_
  split_ifs <;> first | omega | simp

theorem band_add (j : ℕ) (a b : Fin s → ℂ) :
    onLevel r j a + onLevel r j b = onLevel r j (fun k => a k+b k) := by
  ext i k
  simp [onLevel]
  split <;> simp

def block (v : ℂ) (changeSpin : Bool) :=
  if changeSpin then band r 1 (fun i => sinh (d+i*η))
  else band r 0 (fun i => sinh (v-(d+i*η)))

/-- Contraction with the sum of all words having j inputs opposite
to the constant output. Split by the first spin in the word. -/
def column (m : ℕ) : ℂ → ℕ → Mat s :=
  Nat.rec (motive:=fun _ => ℂ → ℕ → Mat s)
    (fun _ j => if j=0 then 1 else 0)
    (fun _ a v j => block r η d v false * a (v+η) j +
      if j=0 then 0 else block r η d v true * a (v+η) (j-1)) m

theorem offset (k : Fin s) (j : ℕ) :
    d+(((r k).val+j:ℕ):ℂ)*η = (d+(r k).val*η)+j*η := by push_cast;ring

theorem evaluate (m : ℕ) (v : ℂ) (j : ℕ) :
    column r η d m v j =
    onLevel r j (fun k => paths η (d+(r k).val*η) m v j) := by
  induction m generalizing j v with
  | zero =>
    ext i k
    have he : (r i).val = (r k).val ↔ i=k := Fin.ext_iff.symm.trans r.injective.eq_iff
    cases j <;> simp [column,onLevel,Matrix.one_apply,paths,he]
  | succ m ih =>
    change block r η d v false * column r η d m (v+η) j +
      (if j=0 then 0 else block r η d v true * column r η d m (v+η) (j-1)) = _
    cases j with
    | zero =>
      rw [ite_eq_left rfl,add_zero,ih]
      simp only [block,Bool.false_eq_true,contract,paths_succ,
        ↓reduceIte,add_zero,Nat.cast_zero,zero_mul]
    | succ j =>
      rw [ite_eq_right (Nat.succ_ne_zero j),Nat.add_sub_cancel,ih,ih]
      simp only [block,Bool.false_eq_true,ite_false,ite_true,contract,Nat.add_zero,
        band_add,paths_succ,offset, Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]

#print axioms contract
#print axioms evaluate
end XXZ.StringsIX.Highest.Ends
end
