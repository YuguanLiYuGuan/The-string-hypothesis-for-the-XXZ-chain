import XXZ.PhaseFourDetRatIFT
import Mathlib.Algebra.QuadraticAlgebra.Defs

/-! Step 60 isotropic §§1–2. Both the original and scaled arguments
are roots of a monic quadratic. Reducing a polynomial in that algebra
also computes its divided difference at coincident arguments. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Det.Isotropic.Shift
open Step37.FcWronskian

abbrev Pair (s t : ℂ[X]) := QuadraticAlgebra ℂ[X] (-t) s

def atRoot (s t : ℂ[X]) : ℂ[X] →+* Pair s t :=
  eval₂RingHom ((algebraMap ℂ[X] (Pair s t)).comp C) ⟨0,1⟩

def norm (s t U : ℂ[X]) : ℂ[X] :=
  let p := atRoot s t U
  t*p.im^2 + s*p.im*p.re + p.re^2

def diff (s t P U : ℂ[X]) : ℂ[X] :=
  let p := atRoot s t P
  let u := atRoot s t U
  p.im*u.re-p.re*u.im

variable (s t U V P R : ℂ[X])

theorem atRoot_C (c : ℂ) :
    atRoot s t (C c) = ⟨C c,0⟩ := by
  rw [atRoot,coe_eval₂RingHom,eval₂_C]
  rfl

theorem atRoot_X : atRoot s t X = ⟨0,1⟩ := by
  rw [atRoot,coe_eval₂RingHom,eval₂_X]

theorem atRoot_input (z : ℂ) (n : ℕ) (a : ℂ) (u : Fin n → ℂ) :
    atRoot (argSum z) (argProd z) (input n a u) =
      ⟨(reduce z n a u).2,(reduce z n a u).1⟩ := by
  induction n with
  | zero => rw [input,reduce,atRoot_C]
  | succ n ih =>
    rw [input,map_add,map_mul,atRoot_X,ih,atRoot_C]
    ext1 <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,QuadraticAlgebra.re_mul,
      QuadraticAlgebra.im_mul,reduce] <;> ring

theorem site_eq (z : ℂ) (n : ℕ) (x : Index n → ℂ) :
    site n z x =
      norm (argSum z) (argProd z) (Q n x) +
        (1+X)*diff (argSum z) (argProd z) (T n x) (Q n x) := by
  simp only [norm,diff,Q,T,atRoot_input,site,product,divided]

theorem norm_mul : norm s t (U*V) = norm s t U * norm s t V := by
  simp only [norm,map_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem diff_add : diff s t (P+R) U = diff s t P U + diff s t R U := by
  simp only [diff,map_add,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
  ring

theorem diff_mul : diff s t (P*V) (U*V) = diff s t P U * norm s t V := by
  simp only [diff,norm,map_mul,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
  ring

theorem split (z : ℂ) (n : ℕ) (x : Index n → ℂ)
    (hQ : Q n x = U*V) (hT : T n x = P*V+R*U) :
    site n z x =
      (norm (argSum z) (argProd z) V +
        (1+X)*diff (argSum z) (argProd z) R V)*norm (argSum z) (argProd z) U +
      (1+X)*norm (argSum z) (argProd z) V*diff (argSum z) (argProd z) P U := by
  rw [site_eq,hQ,hT,norm_mul,diff_add,diff_mul,mul_comm U V,diff_mul]
  ring

theorem atRoot_dual :
    atRoot (2*X) (X^2) U = ⟨U-X*derivative U,derivative U⟩ := by
  induction U using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [map_add,hp,hq,map_add]
    ext1 <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]; ring
  | monomial i c =>
    induction i with
    | zero => rw [monomial_zero_left,atRoot_C,derivative_C,mul_zero,sub_zero]
    | succ i ih =>
      rw [show monomial (i+1) c = X * monomial i c by
        rw [X_mul_monomial],
        map_mul,atRoot_X,ih,derivative_mul,derivative_X]
      ext1 <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul] <;> ring

theorem large_norm : norm (2*X) (X^2) U = U^2 := by
  simp only [norm,atRoot_dual]
  ring

theorem large_diff : diff (2*X) (X^2) R V = derivative R*V-R*derivative V := by
  simp only [diff,atRoot_dual]
  ring

theorem large_output :
    norm (argSum 1) (argProd 1) V + (1+X)*diff (argSum 1) (argProd 1) R V =
      Large.output V R := by
  have hs : argSum 1 = 2*X := by rw [argSum,mul_one,map_ofNat,sub_self,map_zero,add_zero]
  have ht : argProd 1 = X^2 := by simp [argProd]
  rw [hs,ht,large_norm,large_diff,Large.output]

theorem eval_root {y v w : ℂ} (hs : s.eval y = v+w) (ht : t.eval y = v*w) :
    U.eval v = (atRoot s t U).re.eval y + v * (atRoot s t U).im.eval y := by
  induction U using Polynomial.induction_on' with
  | add P Q hp hq =>
    simp only [map_add,eval_add,hp,hq,QuadraticAlgebra.re_add,QuadraticAlgebra.im_add]
    ring
  | monomial i c =>
    induction i with
    | zero => simp [monomial_zero_left,atRoot_C]
    | succ i ih =>
      rw [show monomial (i+1) c = X * monomial i c by
        rw [X_mul_monomial],
        eval_mul,eval_X,ih,map_mul,atRoot_X]
      simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,eval_add,eval_mul,eval_neg,hs,ht,
        eval_zero,eval_one]
      ring

theorem eval_norm {y v w : ℂ} (hs : s.eval y = v+w) (ht : t.eval y = v*w) :
    (norm s t U).eval y = U.eval v * U.eval w := by
  rw [eval_root s t U hs ht,eval_root s t U (hs.trans (add_comm _ _)) (ht.trans (mul_comm _ _))]
  simp only [norm,eval_add,eval_mul,eval_pow,hs,ht]
  ring

theorem eval_diff {y v w : ℂ} (hs : s.eval y = v+w) (ht : t.eval y = v*w) :
    (v-w)*(diff s t P U).eval y = P.eval v*U.eval w-P.eval w*U.eval v := by
  have hs' := hs.trans (add_comm _ _)
  have ht' := ht.trans (mul_comm _ _)
  rw [eval_root s t P hs ht,eval_root s t U hs' ht',eval_root s t P hs' ht',eval_root s t U hs ht]
  simp only [diff,eval_sub,eval_mul]
  ring

end XXZ.Step65.Det.Isotropic.Shift
