import XXZ.PhaseThreeOrbitTraceLimit

/-! Summation on the limiting orbit. We keep the square of the denominator
of the invariant rational function; this also handles common factors. -/
noncomputable section
open Polynomial Complex Finset Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step37 FcWronskian Step60.Fusion

variable {m d : ℕ} {q r F : ℕ → ℂ[X]} {Q R A B P Z : ℂ[X]} {a η v : ℂ} {e b : ℕ → ℂ}

theorem product_wr (Q R P : ℂ[X]) : wronskian (Q * P) (R * P) = wronskian Q R * P^2 := by
  simp only [wronskian,derivative_mul]
  ring

theorem composed_wr (h : R * B.comp Z = Q * A.comp Z) :
    wronskian Q R * (B.comp Z)^2 = Q^2 * (wronskian B A).comp Z * derivative Z := by
  rw [← product_wr,h]
  simp only [wronskian,derivative_mul,derivative_comp,sub_comp,mul_comp]
  ring

theorem eval_wr (hp : (m:ℂ)*η=(d:ℂ)*π*I)
    (h : R * B.comp (orbitLambda m d) = Q * A.comp (orbitLambda m d))
    (hv : Q.eval (s (v-η/2)) ≠ 0) :
    ((wronskian Q R).eval (s (v-η/2)) / Q.eval (s (v-η/2))^2 * stepSize m v η) *
      B.eval ((orbitEll m d).eval (s v)) ^ 2 =
    scale m v η * (wronskian B A).eval ((orbitEll m d).eval (s v)) := by
  have he := congrArg (eval (s (v-η/2))) (composed_wr h)
  simp only [eval_mul,eval_pow,eval_comp,(orbit_values hp v).2] at he
  rw [show derivative (orbitLambda m d) = derivative (orbitZ m) by
    simp [orbitLambda]] at he
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ hv),
    ←step_scale hp]
  linear_combination stepSize m v η * he

def avg (m : ℕ) (η v : ℂ) (P Q : ℂ[X]) :=
  ∑ j : Fin m, let u := v+(j.val:ℂ)*η
    P.eval (s u) / (Q.eval (s (u+η/2))*Q.eval (s (u-η/2))) /
      ((1+s u)*(derivative (orbitZ m)).eval (s u))

theorem test_sum (hp : (m:ℂ)*η=(d:ℂ)*π*I) (hm : 0 < m) (hv : 0 < v.re)
    (hh : η.re = 0)
    (hor : ∀ k : ℕ, 0 < k → k < m → sinh ((k:ℂ)*η) ≠ 0)
    (hz : (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1))
    (a : ℂ) (P Q : ℂ[X]) :
    ∑ j : Fin m, test η a P Q (v+(j.val:ℂ)*η) = scale m v η *
      (avg m η v P Q - a * (1/((orbitZ m).eval (s v) - (orbitZ m).eval (-1)))) := by
  have hj := orbit_nodes hh hor hv
  have hl : ∀ j : Fin m, (orbitZ m).eval (s (v+(j.val:ℂ)*η)) = (orbitZ m).eval (s v) :=
    fun _ => orbitZ_shift hp v _
  rw [← orbit_pole hm hj hl hz,avg,mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  dsimp only [test]
  rw [←scale_eq hp v j.val]
  have hd : (derivative (orbitZ m)).eval (s (v+(j.val:ℂ)*η)) ≠ 0 := derivative_ne hm hj hl j
  generalize s (v+(j.val:ℂ)*η) = y at hd ⊢
  simp only [div_eq_mul_inv,mul_inv]
  generalize (derivative (orbitZ m)).eval y = D at hd ⊢
  field_simp [hd]

theorem Along.identity (h : Along m η a P Q R e b F q r)
    (hp : (m:ℂ)*η=(d:ℂ)*π*I) (hm : 0 < m) (hv : 0 < v.re)
    (hn : sinh η ≠ 0) (hh : η.re = 0)
    (hor : ∀ k : ℕ, 0 < k → k < m → sinh ((k:ℂ)*η) ≠ 0)
    (hz : (orbitZ m).eval (s v) ≠ (orbitZ m).eval (-1))
    (hs : ∀ j : Fin m, Safe Q η (v+(j.val:ℂ)*η))
    (hAB : R * B.comp (orbitLambda m d) = Q * A.comp (orbitLambda m d)) :
    ((orbitZ m).eval (s v) - (orbitZ m).eval (-1)) * avg m η v P Q *
      B.eval ((orbitEll m d).eval (s v))^2 = a * B.eval ((orbitEll m d).eval (s v))^2 +
    ((orbitZ m).eval (s v) - (orbitZ m).eval (-1)) *
      (wronskian B A).eval ((orbitEll m d).eval (s v)) := by
  have h0 := (hs ⟨0,hm⟩).2.2
  simp only [Nat.cast_zero,zero_mul,add_zero] at h0
  have he := eval_wr hp hAB h0
  rw [← h.trace hp hs hm,test_sum hp hm hv hh hor hz,mul_assoc] at he
  have hc := mul_left_cancel₀ (scale_ne hm hn hv) he
  have ht := sub_ne_zero.mpr hz
  generalize (orbitZ m).eval (s v) - (orbitZ m).eval (-1) = t at hc ht ⊢
  field_simp [ht] at hc
  linear_combination hc

end XXZ.Step61.Orbit

