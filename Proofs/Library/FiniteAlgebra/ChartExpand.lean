import XXZ.PhaseThreeChartSecant
import XXZ.PhaseThreeChartAffine

/-! Step 61 §5.2, formula (15) before and after specializing. Here
L and T already contain the orbit factors. Neither identity divides by
a root, or uses distinctness of any of the roots. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {n e N D m d : ℕ} {R B V Q T X₁ X₂ : ℂ[X]} {η v : ℂ}

def pair (η : ℂ) (q : ℂ[X]) (u : ℂ) :=
  q.eval (s (u+η/2)) * q.eval (s (u-η/2))

def linearW (η : ℂ) (T Q X₁ X₂ : ℂ[X]) := W η X₂ Q + W η T X₁

theorem shift (hη : sinh η ≠ 0) (t : ℂ) (T Q X₁ X₂ : ℂ[X]) :
    W η (T+C t * X₂) (Q+C t * X₁) = W η T Q +
      C t * linearW η T (Q+C t * X₁) X₁ X₂ := by
  apply positive_ext
  intro u hu
  have hs : s (u+η/2)-s (u-η/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) hη
  apply mul_left_cancel₀ hs
  have h := W_eval η (T+C t * X₂) (Q+C t * X₁) u
  have h' := W_eval η X₂ (Q+C t * X₁) u
  simp only [linearW,eval_add,eval_mul,eval_C] at h h' ⊢
  linear_combination h - W_eval η T Q u - t*h' - t*W_eval η T X₁ u

def normEval (N m d : ℕ) (η : ℂ) (a : ℂ) (R B V X₁ X₂ : ℂ[X]) (u : ℂ) :=
  let Q := R*B.comp (orbitLambda m d)+C (δ m η)*X₁
  let T := R*V.comp (orbitLambda m d)
  a * pair η Q u + partialW N m d R B V η u +
    (linearW η T Q X₁ X₂).eval (s u)

theorem normEval_scaled (hη : sinh η ≠ 0) (hv : 0 < v.re)
    (hB : B.natDegree < N) (hV : V.natDegree < N)
    (hq : Q = R*B.comp (orbitLambda m d)+C (δ m η)*X₁)
    (ht : T = R*V.comp (orbitLambda m d)+C (δ m η)*X₂) (a : ℂ) :
    δ m η * normEval N m d η a R B V X₁ X₂ v =
      δ m η * a * pair η Q v + (W η T Q).eval (s v) := by
  subst Q T
  dsimp only [normEval]
  rw [shift hη,eval_add,eval_mul,eval_C,mul_add,mul_add,partialW_scaled hη hv hB hV]
  ring

theorem normEval_origin (hm : 0 < m) (hB : B.natDegree < N)
    (hV : V.natDegree < N) (d : ℕ) (a : ℂ) (y : Input n e) (u : ℂ) :
    normEval N m d (angle d m) a R B V y.1.val y.2.val.val u =
      (leading m d a R B V y).eval (s u) := by
  have hδ : δ m (angle d m) = 0 := by
    rw [δ,angle_eq hm d]
    suffices hh : sinh (↑d * ↑Real.pi * I) = 0 by rw [hh,zero_div]
    simpa using alternate 0 d
  dsimp only [normEval,leading,base,pair,linearW]
  rw [hδ,map_zero,zero_mul,add_zero,partialW_origin hm hB hV]
  simp only [eval_add,eval_mul,eval_X,eval_C,eval_one,eval_pow,eval_comp,
    Limit.prod_eval (argSum_eval u (angle d m)) (argProd_eval u (angle d m)) R rfl,
    (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2]
  ring

end XXZ.Step61.Chart

