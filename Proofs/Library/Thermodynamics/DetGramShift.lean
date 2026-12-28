import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import XXZ.PhaseFourDetGramWindow

/-! Step68_jacobian (4) and Step70_det §4.3. The shifted factors can
be compared before taking any ratio. The polynomial identities
therefore remain valid even at a collision. -/
noncomputable section
open Complex Matrix Finset
namespace XXZ.Step68.Shift
open Step70.Volume
variable {q N : ℕ}

abbrev base (u : ℂ) := sinh u ^ 2

-- Same three-line identity as XXZ/FcBetheEquation.lean, s_sub, used here
-- with sinh² directly so that the calculation does not require the IFT.
private theorem base_sub (v w : ℂ) :
    base v - base w = sinh (v-w) * sinh (v+w) := by
  rw [base,base,sinh_sub,sinh_add]
  linear_combination sinh w^2 * cosh_sq_sub_sinh_sq v - sinh v^2 * cosh_sq_sub_sinh_sq w

def y (η v : ℂ) (e : Bool) := base (v + if e then η/2 else -(η/2))
def z (η v : ℂ) (e : Bool) := base (v + if e then η else -η)
def pair (η v w : ℂ) := (z η v true-base w)*(z η v false-base w)

theorem shifted (η v w : ℂ) (e : Bool) :
    (y η v e-y η w true)*(y η v e-y η w false) =
      (base v-base w)*(z η v e-base w) := by
  cases e <;> simp only [y,z,ite_false,Bool.false_eq_true,ite_true,base_sub] <;>
    ring_nf

theorem pair_symmetric (η v w : ℂ) : pair η v w=pair η w v := by
  simp only [pair,z,Bool.false_eq_true,ite_false,ite_true,base_sub]
  rw [show w+η-v=-(v+-η-w) by ring,show w+-η-v=-(v+η-w) by ring,sinh_neg,sinh_neg]
  ring_nf

theorem four (η v w : ℂ) :
    ((y η v true-y η w true)*(y η v true-y η w false))*
      ((y η v false-y η w true)*(y η v false-y η w false)) =
      (base v-base w)^2*pair η v w := by
  rw [shifted,shifted,pair]
  ring

theorem y_product (η v : ℂ) :
    y η v true * y η v false=(base v-base (η/2))^2 := by
  rw [base_sub]
  simp only [y,Bool.false_eq_true,ite_true,ite_false,base,sub_eq_add_neg]
  ring

theorem y_boundary (η v : ℂ) :
    (1+y η v true)*(1+y η v false)=(base v+cosh (η/2)^2)^2 := by
  have hc (u : ℂ) : 1+base u=cosh u^2 := by
    unfold base
    linear_combination -(cosh_sq_sub_sinh_sq u)
  have hh : cosh (v+η/2)*cosh (v-η/2)=base v+cosh (η/2)^2 := by
    rw [cosh_add,cosh_sub,base]
    linear_combination cosh (η/2)^2 * cosh_sq_sub_sinh_sq v +
      sinh v^2 * cosh_sq_sub_sinh_sq (η/2)
  simp only [y,Bool.false_eq_true,ite_true,ite_false,←sub_eq_add_neg,hc,←mul_pow,hh]

theorem y_difference (η v : ℂ) : y η v true-y η v false=sinh η*sinh (2*v) := by
  simp only [y,Bool.false_eq_true,ite_true,ite_false,base_sub]
  rw [show v+η/2-(v+-(η/2))=η by ring,show v+η/2+(v+-(η/2))=2*v by ring]

def values (η : ℂ) (v : Fin q → ℂ) (i : Fin q × Bool) := y η (v i.1) i.2
def gap (η : ℂ) (v : Fin q → ℂ) := ∏ i, ‖y η (v i) true-y η (v i) false‖
def scatter (η : ℂ) (v : Fin q → ℂ) := ∏ i, ∏ j ∈ Ioi i, ‖pair η (v i) (v j)‖

theorem cross (η : ℂ) (v : Fin q → ℂ) (i j : Fin q) :
    (∏ t : Bool, ∏ r : Bool,
      if (i,t)=(j,r) then 1 else ‖values η v (i,t)-values η v (j,r)‖) =
      if i=j then ‖y η (v i) true-y η (v i) false‖^2
      else ‖base (v i)-base (v j)‖^2*‖pair η (v i) (v j)‖ := by
  by_cases hi : i=j
  · subst j
    simp [values]
    rw [norm_sub_rev (y η (v i) false),sq]
  have h := congrArg (‖·‖) (four η (v i) (v j))
  simpa [Fintype.prod_bool,values,hi,norm_mul,norm_pow] using h

theorem vandermonde_shift (e : Fin N ≃ Fin q × Bool) (η : ℂ) (v : Fin q → ℂ) :
    ‖(vandermonde (values η v ∘ e)).det‖ =
      gap η v * ‖(vandermonde (base ∘ v)).det‖^2 * scatter η v := by
  have hg : 0 ≤ gap η v := by unfold gap;positivity
  have hs : 0 ≤ scatter η v := by unfold scatter;positivity
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [det_unorder,mul_pow,mul_pow,det_square,
    show scatter η v^2=(∏ i, ∏ j, if i=j then 1 else ‖pair η (v i) (v j)‖) by
      exact twice (fun i j => ‖pair η (v i) (v j)‖) (fun _ _ => by rw [pair_symmetric])]
  simp only [cross,gap,Function.comp_apply,←prod_pow,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  conv_rhs => lhs;lhs;rw [←prod_ite_eq_of_mem _ i (fun j => ‖y η (v j) true-y η (v j) false‖^2)
    (mem_univ i)]
  rw [←prod_mul_distrib,←prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j;simp
  simp [h]

open Polynomial
variable {n : ℕ} {η : ℂ} {T Γ : ℂ[X]}

def block (v : Fin q → ℂ) : ℂ[X] := ∏ i, (X-C (base (v i)))
def omitted (v : Fin q → ℂ) (i : Fin q) : ℂ[X] := ∏ j ∈ univ.erase i, (X-C (base (v j)))
def U (η : ℂ) (v : Fin q → ℂ) (Q₀ : ℂ[X]) (i : Fin q) (e : Bool) :=
  (1+y η (v i) e)*(Q₀*omitted v i).eval (z η (v i) e)

theorem split_block (v : Fin q → ℂ) (i : Fin q) :
    block v=(X-C (base (v i)))*omitted v i :=
  (mul_prod_erase _ (fun j => X-C (base (v j))) (mem_univ i)).symm

def tail (η : ℂ) (v : Fin q → ℂ) (Q₀ : ℂ[X]) :=
  ∏ i, ‖Q₀.eval (z η (v i) true)*Q₀.eval (z η (v i) false)‖
def boundary (η : ℂ) (v : Fin q → ℂ) := ∏ i, ‖base (v i)+cosh (η/2)^2‖
def both (η : ℂ) (v : Fin q → ℂ) (Γ : ℂ[X]) :=
  ∏ i, ‖Γ.eval (y η (v i) true)*Γ.eval (y η (v i) false)‖
def inside (v : Fin q → ℂ) (T : ℂ[X]) := ∏ i, ‖T.eval (base (v i))‖
def center (η : ℂ) (v : Fin q → ℂ) := ∏ i, ‖base (v i)-base (η/2)‖

theorem omitted_pair (η : ℂ) (v : Fin q → ℂ) (i : Fin q) :
    ‖(omitted v i).eval (z η (v i) true)*(omitted v i).eval (z η (v i) false)‖ =
      ∏ j, if i=j then 1 else ‖pair η (v i) (v j)‖ := by
  simp only [omitted,eval_prod,eval_sub,eval_X,eval_C,←prod_mul_distrib,norm_prod]
  have h : univ.erase i=univ.filter (fun j => i≠j) := by
    ext j
    simp [ne_comm]
  rw [h,prod_filter]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : i=j <;> simp [h,pair]

theorem U_pair (η : ℂ) (v : Fin q → ℂ) (Q₀ : ℂ[X]) (i : Fin q) :
    ‖U η v Q₀ i true * U η v Q₀ i false‖ =
      ‖base (v i)+cosh (η/2)^2‖^2 *
      ‖Q₀.eval (z η (v i) true)*Q₀.eval (z η (v i) false)‖ *
      ∏ j, if i=j then 1 else ‖pair η (v i) (v j)‖ := by
  rw [←omitted_pair,←norm_pow,←y_boundary]
  simp only [U,eval_mul,norm_mul]
  ring

theorem U_product (η : ℂ) (v : Fin q → ℂ) (Q₀ : ℂ[X]) :
    (∏ i, ‖U η v Q₀ i true*U η v Q₀ i false‖) =
      boundary η v^2 * tail η v Q₀ * scatter η v^2 := by
  have hh := twice (fun i j => ‖pair η (v i) (v j)‖) (fun _ _ => by rw [pair_symmetric])
  simp only [U_pair,boundary,tail,scatter,hh,prod_mul_distrib,prod_pow]

theorem both_product (v : Fin q → ℂ) (Q₀ : ℂ[X])
    (h : ∀ i e, Γ.eval (y η (v i) e) = -T.eval (base (v i))*U η v Q₀ i e) :
    both η v Γ = inside v T^2 * (boundary η v^2 * tail η v Q₀ * scatter η v^2) := by
  rw [←U_product]
  simp only [both,inside,h,←prod_pow,←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [norm_mul,norm_neg]
  ring

theorem both_homogeneous (η : ℂ) (v : Fin q → ℂ) (n : ℕ) :
    both η v (X^(2*n)) = (center η v^(2*n))^2 := by
  simp only [both,center,eval_pow,eval_X,←mul_pow,y_product,norm_pow,←prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [←pow_mul,←pow_mul,Nat.mul_comm 2]

theorem selected_cancellation (e : Fin N ≃ Fin q × Bool)
    (v : Fin q → ℂ) (Q₀ : ℂ[X])
    (h : ∀ i e, Γ.eval (y η (v i) e) = -T.eval (base (v i))*U η v Q₀ i e) :
    (‖(vandermonde (values η v ∘ e)).det‖*inside v T*boundary η v)^2 * tail η v Q₀ =
      (gap η v * ‖(vandermonde (base ∘ v)).det‖^2)^2 * both η v Γ := by
  rw [vandermonde_shift,both_product v Q₀ h]
  ring

theorem homogeneous_cancellation (e : Fin N ≃ Fin q × Bool)
    (v : Fin q → ℂ) (Q₀ : ℂ[X])
    (h : ∀ i e, ((X:ℂ[X])^(2*n)).eval (y η (v i) e) = -T.eval (base (v i))*U η v Q₀ i e) :
    ‖(vandermonde (values η v ∘ e)).det‖ * inside v T * boundary η v *
      Real.sqrt (tail η v Q₀) =
    gap η v * ‖(vandermonde (base ∘ v)).det‖^2 * center η v^(2*n) := by
  have hb : 0 ≤ boundary η v := by unfold boundary;positivity
  have hi : 0 ≤ inside v T := by unfold inside;positivity
  have hg : 0 ≤ gap η v := by unfold gap;positivity
  have hc : 0 ≤ center η v := by unfold center;positivity
  have ht : 0 ≤ tail η v Q₀ := by unfold tail;positivity
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt ht,selected_cancellation e v Q₀ h,both_homogeneous,
    mul_pow (gap η v * _)]

theorem gap_factor (η : ℂ) (v : Fin q → ℂ) :
    gap η v=‖sinh η‖^q*(∏ i, ‖sinh (2*v i)‖) := by
  simp [gap,y_difference,prod_mul_distrib]

theorem center_nonzero {v : Fin q → ℂ} (h : ∀ i, base (v i)≠base (η/2)) :
    center η v ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (h i)))

theorem necessary (v : Fin q → ℂ) (Q₀ : ℂ[X]) (hc : center η v ≠ 0)
    (h : ∀ i e, ((X:ℂ[X])^(2*n)).eval (y η (v i) e) = -T.eval (base (v i))*U η v Q₀ i e) :
    (∀ i, T.eval (base (v i)) ≠ 0) ∧ boundary η v ≠ 0 ∧
      0 < tail η v Q₀ ∧ scatter η v ≠ 0 := by
  have hf : both η v (X^(2*n)) ≠ 0 := by
    rw [both_homogeneous]
    exact pow_ne_zero _ (pow_ne_zero _ hc)
  rw [both_product v Q₀ h] at hf
  simp only [sq,mul_ne_zero_iff,and_self] at hf
  refine ⟨fun i => ?_,hf.2.1.1,lt_of_le_of_ne ?_ (Ne.symm hf.2.1.2),hf.2.2⟩
  · exact norm_ne_zero_iff.mp (prod_ne_zero_iff.mp hf.1 i (mem_univ i))
  · unfold tail;positivity

theorem shifted_injective (e : Fin N ≃ Fin q × Bool) {v : Fin q → ℂ}
    (h : Function.Injective (base ∘ v)) (hg : gap η v ≠ 0) (hs : scatter η v ≠ 0) :
    Function.Injective (values η v ∘ e) := by
  apply Matrix.det_vandermonde_ne_zero_iff.mp
  apply norm_ne_zero_iff.mp
  rw [vandermonde_shift]
  exact mul_ne_zero (mul_ne_zero hg (pow_ne_zero _
    (norm_ne_zero_iff.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h)))) hs

end XXZ.Step68.Shift
