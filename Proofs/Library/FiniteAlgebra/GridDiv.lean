import XXZ.PhaseThreeGrid

/-! Real anchor row, manuscript/cusp24.md. The ordinary first
coefficient contributes d·u(y). For an extra factor 1+y away
from the endpoint, 2d/(1+y) is integral by the geometric series.
At the occupied negative endpoint remove a copy of X+1 first. -/

noncomputable section
open Polynomial Finset
namespace XXZ.Step61.Fixed.Anchor

variable {d : ℕ} {ε : Bool} {O : Multiset ℂ} {B : ℂ[X]} {y z : ℂ}

theorem occ_erase (hy : y ∈ O) : occ O = (X-C y) * occ (O.erase y) := by
  conv_lhs => rw [← Multiset.cons_erase hy]
  rw [occ,Multiset.map_cons,Multiset.prod_cons]
  rfl

theorem Row.erase_integral (h : Row d ε O B) (y : ℂ) (hz : IsIntegral ℤ z) :
    IsIntegral ℤ ((occ (O.erase y)).eval z) := by
  rw [occ,eval_multiset_prod,Multiset.map_map]
  apply IsIntegral.multiset_prod
  intro w hw
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hw
  rw [Function.comp_apply,eval_sub,eval_X,eval_C]
  exact hz.sub (h.integral (Multiset.mem_of_mem_erase hu))

theorem integral_div_diff {m : ℕ} (hz : IsIntegral ℤ z) (hp : z^m = 1) (hne : z ≠ 1) :
    IsIntegral ℤ ((m:ℂ)/(1-z)) := by
  have hn : 1-z ≠ 0 := sub_ne_zero.mpr hne.symm
  have hs : ∑ i ∈ range m, z^i = 0 := by
    have h := geom_sum_mul_neg z m
    rw [hp,sub_self] at h
    exact (mul_eq_zero.mp h).resolve_right hn
  have he : (m:ℂ)/(1-z) = ∑ k ∈ range m, ∑ i ∈ range k, z^i := by
    rw [div_eq_iff hn,sum_mul]
    simp only [geom_sum_mul_neg,sum_sub_distrib,hs,sum_const,card_range,nsmul_eq_mul,
      mul_one,sub_zero]
  rw [he]
  exact IsIntegral.sum _ fun _ _ => IsIntegral.sum _ fun i _ => hz.pow i

theorem Row.derivative_integral (h : Row d ε O B) (hy : y ∈ O) :
    IsIntegral ℤ ((derivative (G d ε)).eval y / B.eval y) := by
  rw [h.factor,occ_erase hy,mul_assoc,derivative_mul,derivative_X_sub_C,
    eval_add,eval_mul,eval_mul,eval_one,one_mul,eval_mul,eval_sub,eval_X,eval_C,
    sub_self,zero_mul,add_zero,mul_div_cancel_right₀ _ (h.nonzero _ hy)]
  exact h.erase_integral _ (h.integral hy)

private theorem regular (h : Row d ε O B) (hy : y ∈ O)
    (he : ε = true → y ≠ -1) :
    IsIntegral ℤ (((2*d^2:ℕ):ℂ) / B.eval y) := by
  let U : ℂ[X] := if ε then 1+X else 1
  have hu : U.eval y ≠ 0 := by
    unfold U
    split
    · rename_i hε
      rw [eval_add,eval_one,eval_X]
      exact fun hh => he hε (eq_neg_of_add_eq_zero_right hh)
    · simp
  have hp : y^d = 1 := by
    have hg := h.eval_zero hy
    change eval y ((1-X^d)*U) = 0 at hg
    rw [eval_mul,eval_sub,eval_one,eval_pow,eval_X] at hg
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hg).resolve_right hu)).symm
  have hu' : IsIntegral ℤ (((2*d:ℕ):ℂ) / U.eval y) := by
    unfold U
    split
    · rename_i hε
      rw [eval_add,eval_one,eval_X,← sub_neg_eq_add]
      apply integral_div_diff (h.integral hy).neg
      · rw [pow_mul,neg_sq,← pow_mul,Nat.mul_comm,pow_mul,hp,one_pow]
      · exact fun hh => he hε (neg_eq_iff_eq_neg.mp hh)
    · rw [eval_one,div_one]
      exact isIntegral_natCast _
  have hh : -y * (derivative (G d ε)).eval y = (d:ℂ) * U.eval y := by
    change -y * (derivative ((1-X^d)*U)).eval y = _
    rw [derivative_mul,derivative_sub,derivative_one,derivative_X_pow,eval_add,
      eval_mul,eval_mul,eval_sub,eval_zero,eval_mul,eval_C,eval_pow,eval_X,
      eval_sub,eval_one,eval_pow,eval_X,hp,sub_self,zero_mul,add_zero]
    have h' : y * y^(d-1) = 1 := by
      rw [← pow_succ',Nat.sub_add_cancel h.pos,hp]
    linear_combination (d:ℂ) * U.eval y * h'
  have hi := ((h.integral hy).neg.mul (h.derivative_integral hy)).mul hu'
  rw [← mul_div_assoc (-y),hh] at hi
  convert hi using 1
  push_cast
  have hb := h.nonzero _ hy
  field_simp


private theorem remove_endpoint (h : Row d true O B) (hy : (-1:ℂ) ∈ O) :
    Row d false (O.erase (-1)) B := by
  refine ⟨h.pos,?_,fun he => h.one (Multiset.mem_of_mem_erase he),
    fun _ he => h.nonzero _ (Multiset.mem_of_mem_erase he)⟩
  have e := h.factor
  rw [occ_erase hy,map_neg,map_one,sub_neg_eq_add,add_comm X,mul_assoc] at e
  simp only [G,ite_true] at e
  have hn : (1+X:ℂ[X]) ≠ 0 := by
    simpa [add_comm] using X_add_C_ne_zero (1:ℂ)
  simp only [G,Bool.false_eq_true,ite_false,mul_one]
  exact mul_left_cancel₀ hn ((mul_comm _ _).trans e)

theorem Row.div_integral (h : Row d ε O B) (hy : y ∈ O) :
    IsIntegral ℤ (((2*d^2:ℕ):ℂ) / B.eval y) := by
  by_cases he : ε = true ∧ y = -1
  · obtain ⟨rfl,rfl⟩ := he
    have h' := remove_endpoint h hy
    by_cases hm : (-1:ℂ) ∈ O.erase (-1)
    · exact regular h' hm (by simp)
    have hne : (occ (O.erase (-1))).eval (-1) ≠ 0 := by
      intro hz
      have hh := (mem_roots (occ_monic (O.erase (-1))).ne_zero).mpr hz
      rw [occ_roots] at hh
      exact hm hh
    have hev := congrArg (eval (-1)) h'.factor
    simp only [G,Bool.false_eq_true,ite_false,mul_one,eval_sub,eval_one,eval_pow,
      eval_X,eval_mul] at hev
    have hp : (-1:ℂ)^d = -1 := by
      rcases neg_one_pow_eq_or ℂ d with hp|hp
      · exact False.elim ((mul_ne_zero hne (h.nonzero _ hy))
          (by rw [←hev,hp,sub_self]))
      · exact hp
    have he' : (occ (O.erase (-1))).eval (-1) * B.eval (-1) = 2 := by
      rw [← hev,hp]
      norm_num
    have hi := h.erase_integral (-1) (h.integral hy)
    rw [show ((2*d^2:ℕ):ℂ) / B.eval (-1) =
      ((d^2:ℕ):ℂ) * (occ (O.erase (-1))).eval (-1) by
      rw [div_eq_iff (h.nonzero _ hy),mul_assoc,he']
      push_cast
      ring]
    exact IsIntegral.mul (isIntegral_natCast _) hi
  exact regular h hy (fun hε h' => he ⟨hε,h'⟩)

theorem Row.endpoint (h : Row d ε O B) (hy : (-1:ℂ) ∈ O) {r : ℂ}
    (hr : r^2 = B.eval (-1)/2) :
    r ≠ 0 ∧ IsIntegral ℤ (((2*d^2:ℕ):ℂ) / r) := by
  have hb := h.nonzero _ hy
  have hr' : r ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ (0:ℕ))] at hr
    exact div_ne_zero hb two_ne_zero hr.symm
  refine ⟨hr',IsIntegral.of_pow (by decide : 0 < 2) ?_⟩
  let a : ℕ := 2*d^2
  have he : ((a:ℂ) / r)^2 = ((2*a:ℕ):ℂ) * ((a:ℂ) / B.eval (-1)) := by
    rw [div_pow,hr]
    push_cast
    field_simp
  rw [he]
  exact IsIntegral.mul (isIntegral_natCast _) (h.div_integral hy)

end XXZ.Step61.Fixed.Anchor
