import Bridge.AxisSplitBulk

/-! Cyclic trace with one fixed derivative, thermal/05_column.tex:69–76.
The order in the physical tensor product is the derivative, l sites,
and n sites. The auxiliary trace is taken in the opposite order. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits)
open StringsIX.Resonance.Opp (Both transport)
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Letter → ℂ → Matrix ι ι ℂ}
  {e f : ι → ℂ} {b z Δ B K δ : ℝ}

section Defs
variable (H e f)

def term (l n : ℕ) : Physical (1+l+n) :=
  ∑ j, ∑ a, ∑ i, join false
    (join false (derR H 1 false j i) (passR H l false 0 a j)) (passR H n false 0 i a)

def longError (l n : ℕ) : Physical (1+l+n) :=
  ∑ j, ∑ a, ∑ i, join false
    (join false (derR H 1 false j i) (passR H l false 0 a j)) (resR H e f n i a)

def firstPart (l n : ℕ) : Physical (1+l+n) :=
  ∑ j, ∑ a, join false
    (join false (colR H e 1 j) (passR H l false 0 a j)) (rowR H f n a)

def shortError (l n : ℕ) : Physical (1+l+n) :=
  ∑ j, ∑ a, join false
    (join false (colR H e 1 j) (resR H e f l a j)) (rowR H f n a)

def retained (l n : ℕ) : Physical (1+l+n) :=
  join false (∑ j, join false (colR H e 1 j) (rowR H f l j)) (1 : Physical n)
end Defs

theorem trace_entry (l n : ℕ) (x y : Bits (1+l+n)) :
    let x' := Product.first false (1+l) n x
    let y' := Product.first false (1+l) n y
    let A := Matrix.of fun i a => passR H n false 0 i a
      (Product.last false (1+l) n x) (Product.last false (1+l) n y)
    let C := Matrix.of fun a j => passR H l false 0 a j
      (Product.last false 1 l x') (Product.last false 1 l y')
    let D := Matrix.of fun j i => derR H 1 false j i
      (Product.first false 1 l x') (Product.first false 1 l y')
    term H l n x y = Matrix.trace (A * C * D) := by
  dsimp only
  rw [Matrix.trace_mul_cycle]
  simp only [term, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.sum_apply, join, Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  exact sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

theorem first_cut (l n : ℕ) :
    term H l n - longError H e f l n = firstPart H e f l n := by
  ext x y
  simp only [term,longError,firstPart,Matrix.sum_apply, Matrix.sub_apply,
    join,Matrix.of_apply,resR,colR,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun i _ => by ring

theorem second_cut (hl : Laws H e f) (l n : ℕ) :
    firstPart H e f l n - shortError H e f l n = retained H e f l n := by
  unfold retained
  rw [← rowR_unit hl n]
  ext x y
  simp only [firstPart,shortError,Matrix.sum_apply, Matrix.sub_apply,
    join,Matrix.of_apply,resR,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring

theorem two_cuts (hl : Laws H e f) (l n : ℕ) :
    term H l n - retained H e f l n = longError H e f l n + shortError H e f l n := by
  rw [← second_cut hl, ← first_cut]
  abel

theorem retained_response (l n : ℕ) :
    retained H e f l n =
      join false (transport (Nat.add_comm l 1) (respR H e f l)) (1 : Physical n) := by
  have h {m k : ℕ} (he : m = k) (X : Physical m) : transport he.symm (transport he X) = X := by
    subst k
    rfl
  unfold retained respR
  rw [h (Nat.add_comm 1 l)]

#print axioms trace_entry
#print axioms first_cut
#print axioms second_cut
#print axioms two_cuts
#print axioms retained_response
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic
end
