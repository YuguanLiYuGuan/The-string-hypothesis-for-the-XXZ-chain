import StringsIX.ReturnIXVariation

/-! Identify the interior product, including an empty interior segment
between the departure site and the return site. A one-dimensional
interior reduces to the product of its unique diagonal entry. -/
noncomputable section
namespace XXZ.StringsIX.Returns
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 410000
open Resonance

variable {ι X : Type} [Fintype ι] [DecidableEq ι]
variable (a b : ι)

def cols (T : Sq ι) : Sq ι := Matrix.of fun i j => if j = a ∨ j = b then 0 else T i j
def interior (A : X → Sq ι) (x : X) := cols a b (inside a b A x)

theorem cols_mul (T : Sq ι) (A : X → Sq ι) (x : X) :
    T * inside a b A x = cols a b T * inside a b A x := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : k = a ∨ k = b <;> simp only [cols,inside,Matrix.of_apply,
    h,ite_false,ite_true,mul_zero]

theorem cols_run (T : Sq ι) (A : X → Sq ι) (x : X) (w : List X) :
    T * run (inside a b A) (x::w) = cols a b T * run (inside a b A) (x::w) := by
  rw [run_cons,← mul_assoc,cols_mul,mul_assoc]

theorem interior_word (A : X → Sq ι) (w : List X) (y : X) :
    run (inside a b A) (w++[y]) = run (interior a b A) w * inside a b A y := by
  induction w with
  | nil => simp [run_nil,run_cons]
  | cons z w ih =>
    rw [List.cons_append,run_cons,run_cons]
    have h (v : List X) (T : Sq ι) : T * run (inside a b A) (v++[y]) =
        cols a b T * run (inside a b A) (v++[y]) := by
      cases v with
      | nil => exact cols_run a b T A y []
      | cons x v => exact cols_run a b T A x (v++[y])
    rw [h,ih,mul_assoc]
    rfl

theorem E_many (U : X → ℂ → Sq ι) (x y : X) (w : List X) :
    E U a b (x::(w++[y])) =
      (cols a b (derivM (U x)) * run (interior a b (origin U)) w *
        inside a b (origin U) y) a a := by
  have h : derivM (U x) * run (inside a b (origin U)) (w++[y]) =
      cols a b (derivM (U x)) * run (inside a b (origin U)) (w++[y]) := by
    cases w with
    | nil => exact cols_run a b _ _ y []
    | cons z v => exact cols_run a b _ _ z (v++[y])
  rw [E,h,interior_word,mul_assoc]

variable {a b} {k : ι}

theorem only_inside (hk : k ≠ a ∧ k ≠ b)
    (hu : ∀ i, i ≠ a → i ≠ b → i = k) (A : X → Sq ι)
    (T : Sq ι) (x : X) (w : List X) (i j : ι) :
    (T * run (inside a b A) (x::w)) i j =
      T i k * (A x * run (inside a b A) w) k j := by
  rw [run_cons,Matrix.mul_apply,Finset.sum_eq_single k]
  · simp only [Matrix.mul_apply,inside,Matrix.of_apply,hk.1,hk.2,or_self,ite_false]
  · intro l _ hl
    have ho : l = a ∨ l = b := by
      by_contra! hh
      exact hl (hu l hh.1 hh.2)
    simp [Matrix.mul_apply,inside,ho]
  simp

theorem unique_height (hk : k ≠ a ∧ k ≠ b)
    (hu : ∀ i, i ≠ a → i ≠ b → i = k) (A : X → Sq ι)
    (T : Sq ι) (w : List X) (y : X) (i j : ι) :
    (T * run (inside a b A) (w++[y])) i j =
      T i k * scalar (fun x => A x k k) w * A y k j := by
  induction w generalizing T i with
  | nil =>
    rw [List.nil_append,only_inside hk hu,run_nil,Matrix.mul_one,scalar_nil,mul_one]
  | cons x w ih =>
    rw [List.cons_append,only_inside hk hu,ih,scalar_cons]
    simp only [mul_assoc]

#print axioms XXZ.StringsIX.Returns.E_many
#print axioms XXZ.StringsIX.Returns.unique_height
end XXZ.StringsIX.Returns
end
