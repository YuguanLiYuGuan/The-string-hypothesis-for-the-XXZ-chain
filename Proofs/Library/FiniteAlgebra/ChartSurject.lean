import XXZ.PhaseThreeChartLift

/-! Rank and full image of the differential in (12), including the
normalization coefficient for unequal degrees. -/
noncomputable section
open Polynomial Module
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit
variable {m d a b e p : ℕ} {R P S B V Z : ℂ[X]}

theorem image_eq (hm : 0 < m) (h : Size R (B.comp (orbitLambda m d)) S a e b)
    (hc : IsCoprime (B.comp (orbitLambda m d)) S) :
    LinearMap.range ((bracket (angle d m) R b).comp (differential h)) =
    LinearMap.range (bracket (angle d m) R b) := by
  refine le_antisymm (LinearMap.range_comp_le_range _ _) ?_
  rintro _ ⟨H,rfl⟩
  obtain ⟨x,z,hx⟩ := h.lift hc H
  refine ⟨x,?_⟩
  funext u
  rw [LinearMap.comp_apply]
  simp only [bracket,LinearMap.coe_mk,AddHom.coe_mk]
  simp only [hx,eval_sub,eval_mul,eval_pow,eval_comp,eval_C,
    (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2]
  ring

theorem actual_size (hm : 0 < m) (d : ℕ) (hr : R.Monic) (hb : B.Monic)
    (hle : B.natDegree ≤ p) (hv : V.natDegree ≤ p) :
    Size R (B.comp (orbitLambda m d)) (V.comp (orbitLambda m d))
      (R.natDegree+B.natDegree*m) (R.natDegree+p*m)
      (R.natDegree+(B.natDegree+p)*m) := by
  have hZ : IsMonicOfDegree (orbitLambda m d) m := by
    refine ⟨lambda_deg m d,?_⟩
    refine (orbitZ_monic hm).1.sub_of_left ?_
    rw [degree_eq_natDegree (orbitZ_monic hm).1.ne_zero,(orbitZ_monic hm).2]
    exact lt_of_le_of_lt degree_C_le (by exact_mod_cast hm)
  refine ⟨hr,(IsMonicOfDegree.comp hm.ne' ⟨rfl,hb⟩ hZ).monic,?_,?_,?_,?_⟩
  · rw [natDegree_comp,lambda_deg]
  · rw [natDegree_comp,lambda_deg,add_mul];omega
  · rw [natDegree_comp,lambda_deg,add_mul]
    have := Nat.mul_le_mul_right m hv
    omega
  · exact Nat.add_le_add_left (Nat.mul_le_mul_right m hle) _

theorem full_rank (hm : 0 < m) (hd : d.Coprime m)
    (hr : R.Monic) (ho : NoOrbit (orbitLambda m d) R)
    (hb : B.Monic) (hc : IsCoprime B V)
    (hle : B.natDegree ≤ p) (hv : V.natDegree ≤ p) :
    finrank ℂ (LinearMap.range ((bracket (angle d m) R _).comp
      (differential (actual_size hm d hr hb hle hv)))) + (B.natDegree+p) =
      R.natDegree+(B.natDegree+p)*m := by
  rw [image_eq hm (actual_size hm d hr hb hle hv) (hc.map (compRingHom (orbitLambda m d)))]
  exact bracket_rank hm hd hr.ne_zero ho _

end XXZ.Step61.Chart

