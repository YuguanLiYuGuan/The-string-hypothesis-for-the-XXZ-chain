import XXZ.PhaseThreePrimitiveTelescope

/-! The polynomial companion in the multiplicative variable. Recover
it from the actual second coordinate of the homogeneous Wronskian.
Use divided_spec before cancelling any factors, including at x = ±1. -/

noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Fixed.Comparison.Fused
open Step37 FcWronskian WronskianFusionEndpoint

variable {n : ℕ} {x : ℂ}

def companion (p : Line n) : ℂ[X] :=
  C (2/(p.q⁻¹-p.q)) * C ((4:ℂ)^n) * centered n (T n p.w)

private def crossArg (x : ℂ) := (x-1)^2/(4*x)

private theorem companion_eval (p : Line n) (hx : x ≠ 0) :
    (companion p).eval x = (2/(p.q⁻¹-p.q)) * (4*x)^n * (T n p.w).eval (crossArg x) := by
  have hd : (T n p.w).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => input_high n 0 _ i hi
  have he : (x+x⁻¹-2)/4 = crossArg x := by unfold crossArg; field_simp; ring
  rw [companion,eval_mul,eval_mul,eval_C,eval_C,centered_eval hd hx,he,mul_pow]
  ring

private theorem qdiff (p : Line n) : p.q⁻¹-p.q ≠ 0 := by
  intro h
  have hx : p.q*p.q = 1 := by
    calc
      _ = p.q⁻¹*p.q := congrArg (· * p.q) (sub_eq_zero.mp h).symm
      _ = _ := inv_mul_cancel₀ p.q_ne
  have hq := congrArg norm hx
  rw [norm_mul,norm_one] at hq
  have hl := mul_le_of_le_one_right (norm_nonneg p.q) p.q_lt.le
  exact (hl.trans_lt p.q_lt).ne hq

private theorem translated_site (p : Line n) (hx : x ≠ 0) :
    let v := crossArg (p.q⁻¹*x)
    let w := crossArg (p.q*x)
    (x-1)*(crossArg x)^(2*n) = (x-1)*((Q n p.w).eval v * (Q n p.w).eval w) +
      ((x+1)/(p.q⁻¹-p.q)) * ((T n p.w).eval v * (Q n p.w).eval w -
        (T n p.w).eval w * (Q n p.w).eval v) := by
  have hq := p.q_ne
  have hz : cosh p.η = (p.q+p.q⁻¹)/2 := by
    rw [Line.q,← exp_neg,neg_neg,add_comm,← two_cosh]
    ring
  have hs : (argSum (cosh p.η)).eval (crossArg x) = crossArg (p.q⁻¹*x) + crossArg (p.q*x) := by
    rw [hz,argSum,eval_add,eval_mul,eval_X,eval_C,eval_C]
    unfold crossArg
    field_simp
    ring
  have hp : (argProd (cosh p.η)).eval (crossArg x) = crossArg (p.q⁻¹*x) * crossArg (p.q*x) := by
    rw [hz,argProd,eval_pow,eval_sub,eval_X,eval_C]
    unfold crossArg
    field_simp
    ring
  have hratio : (x+1)/(p.q⁻¹-p.q) * (crossArg (p.q⁻¹*x)-crossArg (p.q*x)) = (x-1)*(1+crossArg x) := by
    rw [div_mul_eq_mul_div,div_eq_iff (qdiff p)]
    unfold crossArg
    field_simp
    ring
  have he := congrArg (eval (crossArg x)) p.site_eq
  rw [site,eval_add,product_spec hs hp,eval_mul,eval_add,eval_one,eval_X,eval_pow,eval_X] at he
  dsimp only
  rw [← divided_spec hs hp n p.w,← mul_assoc ((x+1)/_),hratio,← he,mul_add]
  rw [mul_assoc (x-1) (1+crossArg x)]
  rfl

private theorem scale (a b c u v w t s x y : ℂ) (e : a*b*s=y)
    (h : (x-1)*s=(x-1)*(u*v)+(x+1)/c*(w*v-t*u)) :
    2*y*(x-1) = (x+1)*(2/c*a*w*(b*v)-2/c*b*t*(a*u)) +
      2*(x-1)*(a*u)*(b*v) := by
  rw [← e]
  linear_combination 2*a*b*h

theorem physical_wronskian (p : Line n) :
    ClearedWronskian (2*n) p.q (FcWronskian.A n p.w) (companion p) := by
  intro x
  by_cases hx : x = 0
  · have ha := (A_leading n p.w).2.2
    rw [coeff_zero_eq_eval_zero] at ha
    rw [hx,mul_zero,mul_zero,ha]
    simp only [zero_sub,zero_add,pow_succ,pow_mul]
    ring
  have hl := mul_ne_zero (inv_ne_zero p.q_ne) hx
  have hr := mul_ne_zero p.q_ne hx
  have hscale :
      (4*(p.q⁻¹*x))^n * (4*(p.q*x))^n * (crossArg x)^(2*n) = (x-1)^(2*(2*n)) := by
    have h : (4*(p.q⁻¹*x))*(4*(p.q*x)) = (4*x)^2 := by field_simp [p.q_ne]
    rw [← mul_pow,h,← pow_mul,← mul_pow, crossArg, mul_div_cancel₀ _ (mul_ne_zero (by norm_num) hx),
      ← pow_mul]
  rw [pow_succ (x-1),← mul_assoc (2:ℂ), companion_eval p hl,companion_eval p hr,
    A_eval n p.w hl,A_eval n p.w hr]
  exact scale _ _ _ _ _ _ _ _ _ _ hscale (translated_site p hx)

theorem baxter_reciprocal (p : Line n) {z : ℂ} (hz : z ≠ 0) :
    p.baxter z = z^(2*n) * p.baxter z⁻¹ := by
  rw [Line.baxter,Line.baxter,A_centered,eval_mul,eval_C,eval_mul,eval_C,
    centered_reciprocal (FcWronskian.Q_leading n p.w).2.le hz,mul_left_comm ((4:ℂ)^n)]

end XXZ.Step61.Fixed.Comparison.Fused
