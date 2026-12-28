import XXZ.PhaseThreeOrbitAverage
import XXZ.PhaseThreeDimensionRoots
import XXZ.PhaseThreeLimitMap

/-! Step 61 §4.1. Tests on the actual fibre of the Chebyshev polynomial.
We allow critical evaluation points in the *denominator* of a perturbation,
but keep the moving interpolation nodes simple. -/
noncomputable section
open Polynomial Complex Finset Lagrange
namespace XXZ.Step61.Dimension
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d n : ℕ} {R P : ℂ[X]} {u a : ℂ}

theorem pole_at (hm : 0 < m) {x : Fin m → ℂ} {z : ℂ} (hx : Function.Injective x)
    (h : ∀ i,(orbitZ m).eval (x i) = z) (hz : z ≠ (orbitZ m).eval a) :
    ∑ i, 1 / ((x i - a) * (derivative (orbitZ m)).eval (x i)) =
      1 / (z - (orbitZ m).eval a) := by
  have hn : ∀ i ∈ univ, a ≠ x i := by
    intro i _ e
    exact hz ((h i).symm.trans (congrArg (fun v => (orbitZ m).eval v) e.symm))
  have hs : (univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,mem_univ _⟩
  have ht := eval_interpolate_not_at_node (1 : Fin m → ℂ) hn
  rw [interpolate_one hx.injOn hs,eval_one,orbit_nodal hm hx h,eval_sub,eval_C] at ht
  apply (eq_div_iff (sub_ne_zero.mpr hz)).mpr
  rw [← neg_sub, mul_neg,mul_comm,← mul_neg]
  refine Eq.trans ?_ ht.symm
  congr 1
  rw [← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [nodalWeight_eq_eval_derivative_nodal hi,orbit_nodal hm hx h,derivative_sub,
    derivative_C,sub_zero,one_div,mul_inv,show a-x i = -(x i-a) by ring,inv_neg,Pi.one_apply]
  ring

def den (m d : ℕ) (R : ℂ[X]) :=
  (1+X) * Limit.prodForm (cosh (angle d m)) R.natDegree R

theorem den_eval (u : ℂ) (m d : ℕ) (R : ℂ[X]) :
    (den m d R).eval (s u) =
     (1+s u)*(R.eval (s (u+angle d m/2))*R.eval (s (u-angle d m/2))) := by
  rw [den,eval_mul,eval_add,eval_one,eval_X,
    Limit.prod_eval (argSum_eval u (angle d m)) (argProd_eval u (angle d m)) _ rfl]

def Good (m d : ℕ) (R : ℂ[X]) (u : ℂ) : Prop :=
  0 < u.re ∧ (orbitZ m).eval (s u) ≠ (orbitZ m).eval (-1) ∧
    ∀ j : Fin m, Safe R (angle d m) (u+(j.val:ℂ)*angle d m)

def Φ (m d : ℕ) (R P : ℂ[X]) (u : ℂ) :=
  ((orbitZ m).eval (s u) - (orbitZ m).eval (-1))*avg m (angle d m) u P R

theorem avg_den (m d : ℕ) (u : ℂ) (P R : ℂ[X]) :
    avg m (angle d m) u P R =
      ∑ j : Fin m, let x := s (u+(j.val:ℂ)*angle d m)
                   P.eval x / ((den m d R).eval x*(derivative (orbitZ m)).eval x) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [den_eval]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem den_ne (h : Good m d R u) (j : Fin m) :
    (den m d R).eval (s (u+(j.val:ℂ)*angle d m)) ≠ 0 := by
  obtain ⟨h1,h2,h3⟩ := h.2.2 j
  rw [den_eval]
  exact mul_ne_zero h1 (mul_ne_zero h2 h3)

theorem pole_eval (hm : 0 < m) (hd : d.Coprime m) (h : Good m d R u)
    (he : (orbitEll m d).eval (s u) ≠ (orbitEll m d).eval a)
    (hP : den m d R = (X-C a)*P) :
    Φ m d R P u = (orbitEll m d).eval (s u) /
      ((orbitEll m d).eval (s u)-(orbitEll m d).eval a) := by
  have hε : (-1:ℂ)^d ≠ 0 := by simp
  have hz : (orbitZ m).eval (s u) ≠ (orbitZ m).eval a := by
    intro hz; apply he; simp only [orbitEll,eval_mul,eval_C,eval_sub,hz]
  have hl : ∀ j : Fin m, (orbitZ m).eval (s (u+(j.val:ℂ)*angle d m)) =
      (orbitZ m).eval (s u) := fun j => orbitZ_shift (angle_eq hm d) u _
  have hj := orbit_nodes (angle_re d m) (angle_regular hm hd) h.1
  have hc := pole_at hm hj hl hz
  have ha : avg m (angle d m) u P R =
      1 / ((orbitZ m).eval (s u)-(orbitZ m).eval a) := by
    rw [avg_den,←hc]
    refine sum_congr rfl fun j _ => ?_
    have hn := den_ne h j
    dsimp only
    rw [hP,eval_mul,eval_sub,eval_X,eval_C] at hn ⊢
    rw [mul_comm _ (P.eval _),mul_assoc,←mul_one (P.eval _),mul_one (P.eval _)]
    simpa only [mul_one] using mul_div_mul_left (1:ℂ)
      ((s (u+(j.val:ℂ)*angle d m)-a)*(derivative (orbitZ m)).eval (s (u+(j.val:ℂ)*angle d m))) (right_ne_zero_of_mul hn)
  rw [Φ,ha,orbitEll,eval_mul,eval_sub,eval_C,eval_C,eval_mul,eval_sub,eval_C,eval_C,
    ←mul_sub,sub_sub_sub_cancel_right,mul_div_mul_left _ _ hε,mul_one_div]

end XXZ.Step61.Dimension

