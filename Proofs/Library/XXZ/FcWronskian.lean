import XXZ.FcDifferential
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring

/-! The polynomial map (F) in the finite transfer algebra section.
Horner evaluation modulo the quadratic whose roots are the two arguments
keeps the quotient polynomial even at coincident arguments. -/

noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

abbrev Index (n : ℕ) := Fin n ⊕ Fin n

/-- The two elementary symmetric functions of the shifted arguments. -/
def argSum (z : ℂ) : ℂ[X] := C (2*z) * X + C (z-1)
def argProd (z : ℂ) : ℂ[X] := (X - C ((z-1)/2))^2

/-- Coefficient zero is stored first. The top coefficient a is separate. -/
def input : (n : ℕ) → ℂ → (Fin n → ℂ) → ℂ[X]
  | 0, a, _ => C a
  | n+1, a, u => X * input n a (fun i => u i.succ) + C (u 0)

/-- The pair (A,B) represents A x + B at either of the two arguments. -/
def reduce (z : ℂ) : (n : ℕ) → ℂ → (Fin n → ℂ) → ℂ[X] × ℂ[X]
  | 0, a, _ => (0, C a)
  | n+1, a, u =>
    let p := reduce z n a (fun i => u i.succ)
    (argSum z * p.1 + p.2, C (u 0) - argProd z * p.1)

def product (z : ℂ) (p : ℂ[X] × ℂ[X]) : ℂ[X] :=
  argProd z * p.1 ^ 2 + argSum z * p.1 * p.2 + p.2 ^ 2

def divided (p q : ℂ[X] × ℂ[X]) : ℂ[X] := p.1 * q.2 - p.2 * q.1

def Q (n : ℕ) (x : Index n → ℂ) := input n 1 (x ∘ Sum.inl)
def T (n : ℕ) (x : Index n → ℂ) := input n 0 (x ∘ Sum.inr)

def site (n : ℕ) (z : ℂ) (x : Index n → ℂ) : ℂ[X] :=
  let q := reduce z n 1 (x ∘ Sum.inl)
  let t := reduce z n 0 (x ∘ Sum.inr)
  product z q + (1+X) * divided t q

/-- The top coefficient is fixed. The remaining n+n coefficients use
the same index set as the two inputs. -/
def mapCoeff (n : ℕ) (z : ℂ) (x : Index n → ℂ) (i : Index n) : ℂ :=
  (site n z x).coeff (finSumFinEquiv i).val

theorem reduce_spec {z s v w : ℂ} (hs : (argSum z).eval s = v+w)
    (hp : (argProd z).eval s = v*w) (n : ℕ) (a : ℂ) (u : Fin n → ℂ) :
    (input n a u).eval v =
      (reduce z n a u).1.eval s * v + (reduce z n a u).2.eval s := by
  induction n with
  | zero => simp [input, reduce]
  | succ n ih =>
    simp only [input, reduce, eval_add, eval_mul, eval_sub, eval_X, eval_C, hs, hp,
      ih (fun i => u i.succ)]
    ring

theorem product_spec {z s v w : ℂ} (hs : (argSum z).eval s = v+w)
    (hp : (argProd z).eval s = v*w) (n : ℕ) (a : ℂ) (u : Fin n → ℂ) :
    (product z (reduce z n a u)).eval s = (input n a u).eval v * (input n a u).eval w := by
  have hs' : (argSum z).eval s = w+v := hs.trans (add_comm ..)
  have hp' : (argProd z).eval s = w*v := hp.trans (mul_comm ..)
  rw [reduce_spec hs hp, reduce_spec hs' hp']
  simp only [product, eval_add, eval_mul, eval_pow, hs, hp]
  ring

theorem divided_spec {z s v w : ℂ} (hs : (argSum z).eval s = v+w)
    (hp : (argProd z).eval s = v*w) (n : ℕ) (x : Index n → ℂ) :
    (v-w) * (divided (reduce z n 0 (x ∘ Sum.inr)) (reduce z n 1 (x ∘ Sum.inl))).eval s =
      (T n x).eval v * (Q n x).eval w - (T n x).eval w * (Q n x).eval v := by
  have hs' : (argSum z).eval s = w+v := hs.trans (add_comm ..)
  have hp' : (argProd z).eval s = w*v := hp.trans (mul_comm ..)
  simp only [T, Q, reduce_spec hs hp, reduce_spec hs' hp', divided, eval_sub, eval_mul]
  ring

/-- The free-boundary relation (F), including its sign. -/
theorem site_eval {z s v w : ℂ} (hs : (argSum z).eval s = v+w)
    (hp : (argProd z).eval s = v*w) (hne : v ≠ w) (n : ℕ) (x : Index n → ℂ) :
    (site n z x).eval s = (Q n x).eval v * (Q n x).eval w +
      (1+s) * (((T n x).eval v * (Q n x).eval w - (T n x).eval w * (Q n x).eval v) /
        (v-w)) := by
  rw [← divided_spec hs hp n x, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  simp only [site, eval_add, product_spec hs hp, eval_mul, eval_one, eval_X, Q]

/-- At s = −1 the quotient is multiplied by zero, even if v = w. -/
theorem site_neg_one (n : ℕ) (z : ℂ) (x : Index n → ℂ) :
    (site n z x).eval (-1) = (Q n x).eval (-(1+z)/2) ^ 2 := by
  have hs : (argSum z).eval (-1) = -(1+z)/2 + -(1+z)/2 := by
    simp only [argSum, eval_mul, eval_add, eval_C, eval_X]
    ring
  have hp : (argProd z).eval (-1) = -(1+z)/2 * (-(1+z)/2) := by
    simp only [argProd, eval_pow, eval_sub, eval_C, eval_X]
    ring
  simp only [site, eval_add, eval_mul, eval_one, eval_X, add_neg_cancel, zero_mul,
    add_zero, product_spec hs hp, Q, pow_two]

end XXZ.Step37.FcWronskian
