import XXZ.PhaseThreeOrbitExtension
import XXZ.PhaseThreeOrbitRepr

/-! Step 61 (9)–(10) including the degrees of P and S in the reduced
equation, with an explicit preimage of the center map. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology Real
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {m d r D : ℕ} {P Q T R V B : ℂ[X]} {a : ℂ}

theorem lambda_lead (hm : 0 < m) (d : ℕ) :
    (orbitLambda m d).Monic ∧ (orbitLambda m d).natDegree = m := by
  obtain ⟨h₁,h₂⟩ := orbitZ_monic hm
  refine ⟨h₁.sub_of_left (degree_C_le.trans_lt ?_), natDegree_sub_C.trans h₂⟩
  rw [degree_eq_natDegree h₁.ne_zero,h₂]
  exact_mod_cast hm

theorem AtAngle.coeffs (h : AtAngle D m d r a P Q T) (hm : 0 < m)
    (hr : R.Monic) (hT : T = R * V.comp (orbitLambda m d))
    (hD : D = R.natDegree + B.natDegree * m) :
    V.natDegree ≤ B.natDegree+2*r ∧
    (0 < r → 2*r*V.coeff (B.natDegree+2*r) = (-1:ℂ)^d) := by
  obtain ⟨hz,hl⟩ := lambda_lead hm d
  have hl' : 0 < (orbitLambda m d).natDegree := hl.symm ▸ hm
  have hu : T.natDegree ≤ D+2*r*m := h.upper
  have he : D+2*r*m = R.natDegree+(B.natDegree+2*r)*m := by rw [hD];ring
  by_cases hv : V = 0
  · refine ⟨by simp [hv],fun h0 => ?_⟩
    have hh := h.lead h0
    rw [hT,hv,zero_comp,mul_zero,coeff_zero] at hh
    simpa only [hv,coeff_zero] using hh
  have ht : T.natDegree = R.natDegree + V.natDegree*m := by
    rw [hT,natDegree_mul hr.ne_zero (comp_ne hl' hv),natDegree_comp,hl]
  have hle := Nat.le_of_mul_le_mul_right
    (Nat.le_of_add_le_add_left (show R.natDegree + V.natDegree*m ≤ R.natDegree +
      (B.natDegree+2*r)*m by rw [←ht,←he];exact hu)) hm
  refine ⟨hle,fun h0 => ?_⟩
  have hlc := h.lead h0
  have hn : T.coeff (D+2*r*m) ≠ 0 :=
    right_ne_zero_of_mul (hlc.trans_ne (pow_ne_zero d (by norm_num)))
  have ht' := natDegree_eq_of_le_of_coeff_ne_zero hu hn
  have hd : V.natDegree = B.natDegree+2*r := by
    apply Nat.eq_of_mul_eq_mul_right hm
    exact Nat.add_left_cancel (ht.symm.trans (ht'.trans he))
  rw [←ht',coeff_natDegree,hT,leadingCoeff_mul,hr.leadingCoeff,leadingCoeff_comp hl'.ne',
    hz.leadingCoeff,one_pow,one_mul,mul_one] at hlc
  rw [←hd,coeff_natDegree]
  exact hlc

open Auxiliary

theorem AtAngle.factorization (h : AtAngle D m d r a P Q T) (hm : 2 ≤ m)
    (hd : d.Coprime m) :
    ∃ R B V : ℂ[X], R.Monic ∧ B.Monic ∧ NoOrbit (orbitLambda m d) R ∧
      Q = R * B.comp (orbitLambda m d) ∧ T = R * V.comp (orbitLambda m d) ∧
      D = R.natDegree + B.natDegree*m ∧
      V.natDegree ≤ B.natDegree+2*r ∧
      (0 < r → 2*r*V.coeff (B.natDegree+2*r) = (-1:ℂ)^d) ∧
      TraceAt m d P R (rhs d a B V) ∧
      (rhs d a B V).Monic ∧ (rhs d a B V).natDegree = 2*(B.natDegree+r) ∧
      rhs d a B V = centerPolynomial
        (coord B.natDegree (B.natDegree+2*r) a B (canonical d B.natDegree B V)) := by
  have hm' : 0 < m := by omega
  have he : EqualShifts T Q (angle d m) := by
    obtain ⟨_,_,_,_,_,hu⟩ := h.realizes
    exact hu.equal_shifts (angle_eq hm' d) (by simpa using angle_regular hm' hd 1 (by omega) hm)
  obtain ⟨R,B,V,hr,hb,hno,hQ,hT,hD⟩ :=
    complete_orbits hm' hd he h.monic ((-1:ℂ)^d * (orbitZ m).eval (-1))
  rw [h.degree] at hD
  obtain ⟨hv,hc⟩ := h.coeffs hm' hr hT hD
  have hrep := coord_eq (p := B.natDegree) (b := B.natDegree+2*r)
    (d := d) (a := a) (by omega) hb rfl hv (fun h0 => h.scalar (by omega))
    (fun h0 => by rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,add_sub_cancel_left]; exact hc (by omega))
  refine ⟨R,B,V,hr,hb,hno,hQ,hT,hD,hv,hc,h.trace hm hd hQ hT,?_,?_,hrep.symm⟩
  · rw [←hrep]; exact (coord_top (by omega)).1
  · rw [←hrep,(coord_top (by omega)).2]
    omega

end XXZ.Step61.Orbit

