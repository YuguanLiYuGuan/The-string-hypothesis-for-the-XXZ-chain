import XXZ.PhaseThreeChartPolynomial
import XXZ.PhaseThreeChartLift

/-! Step 61 (15), with S denoting the polynomial in the actual limit
τ = R S(λ), not the rescaled representative used in the centre map. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n k p : ℕ} {R B V U : ℂ[X]}

def corr (m d : ℕ) (R B V U : ℂ[X]) :=
  R*(wronskian B V).comp (orbitLambda m d)*U

theorem small_corr (hU : U.degree < m) (hv : V.natDegree ≤ p) (R B : ℂ[X]) :
    (corr m d R B V U).degree < ↑(R.natDegree+(B.natDegree+p)*m) := by
  by_cases he : wronskian B V = 0
  · rw [corr,he,zero_comp,mul_zero,zero_mul,degree_zero];exact WithBot.bot_lt_coe _
  have ht := natDegree_wronskian_lt_add he
  have hh := Nat.mul_le_mul_right m
    (show (wronskian B V).natDegree+1 ≤ B.natDegree+p by omega)
  rw [Nat.add_mul,one_mul] at hh
  have hs := XXZ.Step61.Chart.small_mul (natDegree_mul_le (p:=R) (q:=(wronskian B V).comp (orbitLambda m d))) hU
  rw [natDegree_comp,lambda_deg] at hs
  exact hs.trans_le (WithBot.coe_le_coe.mpr (show R.natDegree +
    (wronskian B V).natDegree * m + m ≤ R.natDegree+(B.natDegree+p)*m by omega))

def base (m d : ℕ) (a : ℂ) (R B V : ℂ[X]) :=
  Limit.prodForm (cosh (angle d m)) R.natDegree R *
    (C a * (B.comp (orbitEll m d))^2 + (1+X)*orbitB m*
      (wronskian B V).comp (orbitEll m d))

theorem correct_value (hm : 0 < m) (hη : sinh (angle d m) ≠ 0)
    (hU : orbitZ m - C ((orbitZ m).eval (-1)) =
      (1+X) * orbitB m + W (angle d m) U 1)
    (a : ℂ) (R B V : ℂ[X]) :
    base m d a R B V + W (angle d m) (corr m d R B V U) R =
      Limit.prodForm (cosh (angle d m)) R.natDegree R * (rhs d a B V).comp (orbitEll m d) := by
  have hz : C ((-1:ℂ)^d) * orbitEll m d = (1+X)*orbitB m + W (angle d m) U 1 := by
    rw [orbitEll,←mul_assoc,←map_mul,←pow_add,←two_mul, pow_mul]
    norm_num
    exact hU
  rw [rhs,add_comp,mul_comp,pow_comp,C_comp,mul_comp,mul_comp,C_comp,X_comp,hz]
  unfold base
  rw [add_mul _ (W _ _ _) _, ← add_assoc, mul_add _ (_ + _)]
  congr 1
  apply positive_ext
  intro u hu
  have hs : s (u+angle d m/2)-s (u-angle d m/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  rw [W_eval,eval_mul,Limit.prod_eval (argSum_eval u (angle d m))
    (argProd_eval u (angle d m)) R rfl,eval_mul]
  simp only [corr,eval_mul,eval_comp,
    (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2]
  have hh := W_eval (angle d m) U 1 u
  rw [eval_one,eval_one] at hh
  linear_combination -(R.eval (s (u+angle d m/2))*R.eval (s (u-angle d m/2))*
    (wronskian B V).eval ((orbitEll m d).eval (s u))) * hh

theorem linear_term (hm : 0 < m) (hη : sinh (angle d m) ≠ 0) (R B V X₁ X₂ : ℂ[X]) :
    W (angle d m) X₂ (R*B.comp (orbitLambda m d)) +
      W (angle d m) (R*V.comp (orbitLambda m d)) X₁ =
    W (angle d m) (B.comp (orbitLambda m d)*X₂ - V.comp (orbitLambda m d)*X₁) R := by
  apply positive_ext
  intro u hu
  have hs : s (u+angle d m/2)-s (u-angle d m/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  rw [eval_add,mul_add,W_eval,W_eval,W_eval]
  simp only [eval_mul,eval_comp,eval_sub,
    (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2]
  ring

end XXZ.Step61.Chart

