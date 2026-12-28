import XXZ.PhaseFourDetShift

/-! The two substitutions x₊,x₋ divided by η². At η=0 their
elementary symmetric functions are those of the rational shifts. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step65.Det.Isotropic.Shift
open Step37.FcWronskian

def offset (z : ℂ) := (dslope sinh 0 (z/2)/2)^2
def scaledSum (z : ℂ) := C (2*cosh z)*X + C (2*offset z)
def scaledProd (z : ℂ) := (X-C (offset z))^2

theorem analytic_offset : AnalyticAt ℂ offset 0 :=
  by
    have h : AnalyticAt ℂ (fun z : ℂ => dslope sinh 0 (z/2)) 0 :=
      ((show AnalyticAt ℂ sinh ((0:ℂ)/2) from analyticAt_sinh).dslope 0).comp
        (f:=fun z : ℂ => z/2) (by fun_prop)
    have hh : AnalyticAt ℂ (fun z : ℂ => dslope sinh 0 (z/2)/2) 0 := h.div_const
    exact hh.pow 2

theorem offset_mul (z : ℂ) : z^2 * offset z = (cosh z-1)/2 := by
  have h := sub_smul_dslope sinh 0 (z/2)
  rw [sub_zero,smul_eq_mul,sinh_zero,sub_zero] at h
  have he := cosh_two_mul (z/2)
  rw [show 2*(z/2)=z by ring] at he
  rw [offset,←mul_pow,←show z/2*dslope sinh 0 (z/2) = z*(dslope sinh 0 (z/2)/2) by ring,h]
  linear_combination -he/2-cosh_sq_sub_sinh_sq (z/2)/2

theorem offset_zero : offset 0 = 1/4 := by
  norm_num [offset,dslope_same,(hasDerivAt_sinh _).deriv]

theorem sum_zero : scaledSum 0 = Rational.s := by
  rw [scaledSum,cosh_zero,offset_zero,Rational.s]
  norm_num

theorem prod_zero : scaledProd 0 = Rational.t := by
  rw [scaledProd,offset_zero,Rational.t]

def down (e : ℂ) := C e * X

theorem sum_comp (z : ℂ) :
    (argSum (cosh z)).comp (down (z^2)) = C (z^2)*scaledSum z := by
  rw [argSum,add_comp,mul_comp,C_comp,X_comp,C_comp,down,scaledSum,
    show cosh z-1 = z^2*offset z*2 by rw [offset_mul];ring]
  simp only [map_mul]
  ring

theorem prod_comp (z : ℂ) :
    (argProd (cosh z)).comp (down (z^2)) = C (z^2)^2*scaledProd z := by
  rw [argProd,pow_comp,sub_comp,X_comp,C_comp,down,scaledProd,←offset_mul,map_mul]
  ring

theorem small_comp (e : ℂ) (P : ℂ[X]) :
    (P.scaleRoots e).comp (down e) = C e ^ P.natDegree * P := by
  apply Polynomial.funext
  intro z
  rw [eval_comp,down,eval_mul,eval_C,eval_X,scaleRoots_eval_mul,eval_mul,eval_pow,eval_C]

theorem companion_comp (e : ℂ) {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    (companion P d e).comp (down e) = C e ^ d * P := by
  rw [companion,mul_comp,C_comp,small_comp,map_pow,←mul_assoc,←pow_add,
    Nat.sub_add_cancel hd]

variable {s t a b : ℂ[X]} {e : ℂ}

theorem atRoot_comp (hs : s.comp (down e) = C e*a)
    (ht : t.comp (down e) = C e^2*b) (P : ℂ[X]) :
    atRoot a b (P.comp (down e)) =
      ⟨(atRoot s t P).re.comp (down e),C e*(atRoot s t P).im.comp (down e)⟩ := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    rw [add_comp,map_add,hp,hq,map_add]
    ext1 <;> simp only [QuadraticAlgebra.re_add,QuadraticAlgebra.im_add,add_comp]; ring
  | monomial i c =>
    induction i with
    | zero => simp [monomial_zero_left,atRoot_C]
    | succ i ih =>
      rw [←X_mul_monomial,mul_comp,X_comp,map_mul,ih,map_mul,atRoot_X,
        show atRoot a b (down e) = ⟨0,C e⟩ by
          rw [down,map_mul,atRoot_C,atRoot_X]
          ext1 <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]]
      ext1 <;> simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        add_comp,mul_comp,neg_comp,zero_comp,one_comp,hs,ht] <;> ring

theorem norm_comp (hs : s.comp (down e) = C e*a)
    (ht : t.comp (down e) = C e^2*b) (P : ℂ[X]) :
    (norm s t P).comp (down e) = norm a b (P.comp (down e)) := by
  simp only [norm,atRoot_comp hs ht,add_comp,mul_comp,pow_comp,hs,ht]
  ring

theorem diff_comp (hs : s.comp (down e) = C e*a)
    (ht : t.comp (down e) = C e^2*b) (P U : ℂ[X]) :
    C e * (diff s t P U).comp (down e) =
      diff a b (P.comp (down e)) (U.comp (down e)) := by
  simp only [diff,atRoot_comp hs ht,sub_comp,mul_comp]
  ring

theorem atRoot_C_pow (s t : ℂ[X]) (e : ℂ) (m : ℕ) :
    atRoot s t (C e^m) = ⟨C e^m,0⟩ := by
  rw [←map_pow,atRoot_C]

theorem norm_scale (s t P : ℂ[X]) (e : ℂ) (m : ℕ) :
    norm s t (C e^m*P) = C e^(2*m) * norm s t P := by
  rw [two_mul,pow_add,norm_mul]
  simp only [norm,atRoot_C_pow]
  ring

theorem diff_scale (s t P U : ℂ[X]) (e : ℂ) (d m : ℕ) :
    diff s t (C e^d*P) (C e^m*U) = C e^(d+m)*diff s t P U := by
  simp only [diff,map_mul,atRoot_C_pow,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,pow_add]
  ring

end XXZ.Step65.Det.Isotropic.Shift
