import XXZ.PhaseThreeChartIdentity

/-! Step 61 §5.2. The divided difference is a finite sum. This is the
extension needed before turning on the transverse variables. -/
noncomputable section
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {N m d : ℕ} {R B V : ℂ[X]} {η v : ℂ}

def dq (N : ℕ) (p : ℂ[X]) (x y : ℂ) :=
  ∑ i ∈ range N, p.coeff i * ∑ j ∈ range i, x^j * y^(i-1-j)

theorem dq_mul (hp : V.natDegree < N) (x y : ℂ) :
    dq N V x y * (x-y) = V.eval x - V.eval y := by
  rw [dq,eval_eq_sum_range' hp,eval_eq_sum_range' hp,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc,geom_sum₂_mul,mul_sub]

theorem dq_diag (hp : V.natDegree < N) (x : ℂ) :
    dq N V x x = (derivative V).eval x := by
  conv_rhs => rw [V.as_sum_range_C_mul_X_pow' hp]
  simp only [dq,geom_sum₂_self,map_sum,eval_finsetSum,derivative_C_mul,
    derivative_X_pow,eval_mul,eval_C,eval_pow,eval_X]

def sec (N : ℕ) (B V : ℂ[X]) (x y : ℂ) :=
  dq N V x y * B.eval y - dq N B x y * V.eval y

theorem sec_diagonal (hB : B.natDegree < N) (hV : V.natDegree < N) (x : ℂ) :
    sec N B V x x = (wronskian B V).eval x := by
  rw [sec,dq_diag hV,dq_diag hB,wronskian,eval_sub,eval_mul,eval_mul,mul_comm _ (B.eval x)]

theorem sec_mul (hB : B.natDegree < N) (hV : V.natDegree < N) (x y : ℂ) :
    (x-y) * sec N B V x y = V.eval x * B.eval y - V.eval y * B.eval x := by
  unfold sec
  linear_combination B.eval y * dq_mul hV x y - V.eval y * dq_mul hB x y

def partialW (N m d : ℕ) (R B V : ℂ[X]) (η v : ℂ) :=
  let x := s (v+η/2)
  let y := s (v-η/2)
  R.eval x * R.eval y * ((1+s v)*(orbitB m).eval (s v)) *
    sec N B V ((orbitLambda m d).eval x) ((orbitLambda m d).eval y)

theorem partialW_origin (hm : 0 < m) (hB : B.natDegree < N) (hV : V.natDegree < N)
    (d : ℕ) (v : ℂ) :
    partialW N m d R B V (angle d m) v =
      R.eval (s (v+angle d m/2)) * R.eval (s (v-angle d m/2)) *
       ((1+s v)*(orbitB m).eval (s v)) * (wronskian B V).eval ((orbitEll m d).eval (s v)) := by
  dsimp only [partialW]
  rw [(orbit_values (angle_eq hm d) v).1,(orbit_values (angle_eq hm d) v).2,sec_diagonal hB hV]

theorem partialW_scaled (hη : sinh η ≠ 0) (hv : 0 < v.re)
    (hB : B.natDegree < N) (hV : V.natDegree < N) :
    δ m η * partialW N m d R B V η v =
      (W η (R*V.comp (orbitLambda m d)) (R*B.comp (orbitLambda m d))).eval (s v) := by
  let x := s (v+η/2)
  let y := s (v-η/2)
  let Z := orbitLambda m d
  have hs : x-y = sinh (2*v)*sinh η := by rw [two_shifts,←sinh_two_mul]
  have h : Z.eval x-Z.eval y = (x-y)*δ m η*(orbitB m).eval (s v) := by
    rw [hs]
    dsimp only [Z,x,y]
    rw [orbitLambda,eval_sub,eval_sub,eval_C,eval_C,sub_sub_sub_cancel_right,orbit_difference,δ]
    field_simp
  have ht := sec_mul hB hV (Z.eval x) (Z.eval y)
  rw [h] at ht
  apply mul_left_cancel₀ (show x-y ≠ 0 by
    rw [hs];exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hη)
  rw [show x-y = s (v+η/2) - s (v-η/2) from rfl,W_eval]
  simp only [eval_mul,eval_comp,partialW]
  unfold x y Z at ht
  linear_combination R.eval (s (v+η/2)) * R.eval (s (v-η/2)) * (1+s v) * ht

end XXZ.Step61.Chart

