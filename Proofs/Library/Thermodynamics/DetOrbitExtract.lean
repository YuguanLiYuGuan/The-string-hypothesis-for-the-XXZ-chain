import XXZ.PhaseFourDetOrbitCenter
import XXZ.PhaseFourDetOrbitDistance

/-! Step 65 orbit §2 (3). Use the centre identity before estimating
coefficients. Extract all factors Rᵢ(ℓ) as polynomial identities, so
coinciding shifts cause no exceptional case. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {n m d M : ℕ} {A B : ℂ → ℂ[X]} {U V R P T : ℂ[X]} {r : Rows m}

theorem center_reduced (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : RegularPair n m d A B)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V) :
    ∃ H : ℂ[X], C (deriv (δ m) (angle d m)) * X^(2*n) =
      Step61.Limit.prodForm (cosh (angle d m)) R.natDegree R * H +
      W (angle d m) (P.comp (orbitLambda m d)*V - T.comp (orbitLambda m d)*U) R := by
  have he := center_equation hm hd h ha hb hu hv
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  rw [ha,hb,linearW,linear_term hm' hs,base,mul_sub,mul_left_comm (C _)
    (Step61.Limit.prodForm _ _ _)] at he
  exact ⟨_,sub_eq_iff_eq_add'.mp he⟩

theorem extract (hm : 2 ≤ m) (hd : d.Coprime m)
    (he : Expanded (orbitLambda m d) R r M) (D : ℂ[X]) :
    W (angle d m) D R =
      ∑ i, (r i).comp (orbitEll m d) * W (angle d m) D (X^i.val) := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  apply positive_ext
  intro v hv
  have hn : s (v+angle d m/2)-s (v-angle d m/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
  apply mul_left_cancel₀ hn
  rw [W_eval,he.eq]
  simp only [eval_finsetSum,eval_mul,eval_comp,(orbit_values (angle_eq hm' d) v).1,
    (orbit_values (angle_eq hm' d) v).2,Finset.mul_sum,←Finset.sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  linear_combination -((r i).eval ((orbitEll m d).eval (s v))) *
    W_eval (angle d m) D (X^i.val) v

end XXZ.Step65.Orbits.Annulus
