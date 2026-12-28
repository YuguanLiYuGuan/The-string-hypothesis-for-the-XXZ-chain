import XXZ.PhaseThreeOrbitRoots
import Mathlib.RingTheory.EuclideanDomain
section
-- PhaseThreeOrbitDivisor

/-! Step 61, (9). Removing all complete orbits before solving the
limiting divided-difference equation. This works with repeated roots. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {Z R P S Q A B V W T : ℂ[X]}

def NoOrbit (Z R : ℂ[X]) := ∀ c : ℂ, ¬ (Z-C c) ∣ R

theorem comp_ne (hZ : 0 < Z.natDegree) (hP : P ≠ 0) : P.comp Z ≠ 0 := by
  intro hz
  have h := ((comp_eq_zero_iff.mp hz).resolve_left hP).2
  have he := congrArg natDegree h
  simp only [natDegree_C] at he
  omega

theorem comp_inj (hZ : 0 < Z.natDegree) (h : P.comp Z = S.comp Z) : P = S := by
  by_contra hne
  apply comp_ne hZ (sub_ne_zero.mpr hne)
  rw [sub_comp, h, sub_self]

theorem NoOrbit.const (h : NoOrbit Z R) (hb : B ≠ 0) (hd : B.comp Z ∣ R) :
    B.natDegree = 0 := by
  by_contra hn
  have hbd : B.degree ≠ 0 := by
    rw [degree_eq_natDegree hb]; exact_mod_cast hn
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root B hbd
  obtain ⟨b,hh⟩ := dvd_iff_isRoot.mpr hy
  apply h y
  refine dvd_trans ?_ hd
  rw [hh,mul_comp,sub_comp,X_comp,C_comp]
  exact dvd_mul_right _ _

theorem reduce_fraction (hZ : 0 < Z.natDegree) (hb : B ≠ 0)
    (he : T * B.comp Z = R * A.comp Z) :
    ∃ a b : ℂ[X], b ≠ 0 ∧ IsCoprime a b ∧ T*b.comp Z = R*a.comp Z := by
  let g := GCDMonoid.gcd A B
  have hg : g ≠ 0 := gcd_ne_zero_of_right hb
  refine ⟨A/g,B/g,right_div_gcd_ne_zero hb,isCoprime_div_gcd_div_gcd hb,?_⟩
  apply mul_right_cancel₀ (comp_ne hZ hg)
  rw [mul_assoc,mul_assoc,←mul_comp,←mul_comp,
    mul_comm (B/g),mul_comm (A/g),
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_right A B),
    EuclideanDomain.mul_div_cancel' hg (GCDMonoid.gcd_dvd_left A B)]
  exact he

theorem NoOrbit.solve (hr : NoOrbit Z R) (hZ : 0 < Z.natDegree) (hb : B ≠ 0)
    (he : T * B.comp Z = R * A.comp Z) : ∃ S : ℂ[X], T = R * S.comp Z := by
  obtain ⟨a,b,hb',hc,hq⟩ := reduce_fraction hZ hb he
  have hc' : IsCoprime (b.comp Z) (a.comp Z) := hc.symm.map (compRingHom Z)
  have hdiv : b.comp Z ∣ R := hc'.dvd_of_dvd_mul_right (by rw [←hq]; exact dvd_mul_left _ _)
  have h := eq_C_of_natDegree_eq_zero (hr.const hb' hdiv)
  have hb0 : b.coeff 0 ≠ 0 := by intro hz; apply hb'; rw [h,hz,C_0]
  refine ⟨a * C (b.coeff 0)⁻¹,?_⟩
  rw [h,C_comp] at hq
  rw [mul_comp,C_comp,←mul_assoc,←hq,mul_assoc,←C_mul,mul_inv_cancel₀ hb0,C_1,mul_one]

end XXZ.Step61.Orbit

end
end
section
-- PhaseThreeOrbitMonic

/-! Canonical decomposition in step61_count §3, including s=2. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {Z R P S Q A B V W T : ℂ[X]}

theorem split (hZ : Z.Monic) (hd : 0 < Z.natDegree) (hQ : Q.Monic) :
    ∃ R P : ℂ[X], R.Monic ∧ P.Monic ∧ NoOrbit Z R ∧ Q = R * P.comp Z := by
  suffices ∀ n : ℕ, ∀ q : ℂ[X], q.Monic → q.natDegree ≤ n →
      ∃ R P : ℂ[X], R.Monic ∧ P.Monic ∧ NoOrbit Z R ∧ q = R * P.comp Z from
    this _ Q hQ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro q hq hn
    by_cases hr : NoOrbit Z q
    · exact ⟨q,1,hq,monic_one,hr,by rw [one_comp,mul_one]⟩
    unfold NoOrbit at hr
    push Not at hr
    obtain ⟨c,B,hb⟩ := hr
    have hm : (Z-C c).Monic := hZ.sub_of_left (degree_C_le.trans_lt
      (by rw [degree_eq_natDegree hZ.ne_zero]; exact_mod_cast hd))
    have hb' := hm.of_mul_monic_left (hb ▸ hq)
    rw [hb,natDegree_mul hm.ne_zero hb'.ne_zero,natDegree_sub_C] at hn
    obtain ⟨R,P,hR,hP,hr',h⟩ := ih _ (by exact show B.natDegree < n by omega) B hb' le_rfl
    refine ⟨R,(X-C c)*P,hR,(monic_X_sub_C c).mul hP,hr',?_⟩
    rw [hb,h,mul_comp,sub_comp,X_comp,C_comp];ring

theorem split_pair (hZ : Z.Monic) (hd : 0 < Z.natDegree) (hQ : Q.Monic)
    (hb : B ≠ 0) (he : T * B.comp Z = Q * A.comp Z) :
    ∃ R P S : ℂ[X], R.Monic ∧ P.Monic ∧ NoOrbit Z R ∧
      Q = R * P.comp Z ∧ T = R * S.comp Z := by
  obtain ⟨R,P,hr,hp,h,h'⟩ := split hZ hd hQ
  rw [h',mul_assoc,←mul_comp] at he
  obtain ⟨S,hS⟩ := h.solve hd hb he
  exact ⟨R,P,S,hr,hp,h,h',hS⟩

theorem NoOrbit.unique (hd : 0 < Z.natDegree) (hr : NoOrbit Z R) (hq : NoOrbit Z Q)
    (mr : R.Monic) (mq : Q.Monic) (hp : P ≠ 0) (hs : S ≠ 0)
    (he : R * P.comp Z = Q * S.comp Z) : R = Q ∧ P = S := by
  have hqr : Q ∣ R := by obtain ⟨a,h⟩ := hq.solve hd hp he; exact ⟨_,h⟩
  have hrq : R ∣ Q := by obtain ⟨a,h⟩ := hr.solve hd hs he.symm; exact ⟨_,h⟩
  have hh := eq_of_monic_of_associated mr mq (associated_of_dvd_dvd hrq hqr)
  subst Q
  exact ⟨rfl,comp_inj hd (mul_left_cancel₀ mr.ne_zero he)⟩

theorem split_degree (hr : R.Monic) (hp : P.Monic) (hd : 0 < Z.natDegree)
    (he : Q = R * P.comp Z) :
    Q.natDegree = R.natDegree + P.natDegree * Z.natDegree := by
  rw [he,natDegree_mul hr.ne_zero (comp_ne hd hp.ne_zero),natDegree_comp]

end XXZ.Step61.Orbit

end
end
section
-- PhaseThreeOrbitSplit

/-! The shift in λ can be any complex constant. In (9) it is ε·Z(-1).
Here S retains the overall factor −ε used for τ. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {Z R P S Q A B V W T : ℂ[X]}

variable {s d : ℕ}

theorem translate (P Z : ℂ[X]) (c : ℂ) :
    (P.comp (X+C c)).comp (Z-C c) = P.comp Z := by
  rw [comp_assoc,add_comp,X_comp,C_comp,sub_add_cancel]

theorem complete_orbits (hs : 0 < s) (hd : d.Coprime s)
    (h : EqualShifts T Q (angle d s)) (hQ : Q.Monic) (c : ℂ) :
    let Z := orbitZ s - C c
    ∃ R P S : ℂ[X], R.Monic ∧ P.Monic ∧ NoOrbit Z R ∧
      Q = R * P.comp Z ∧ T = R * S.comp Z ∧
      Q.natDegree = R.natDegree + P.natDegree * s := by
  let Z := orbitZ s - C c
  obtain ⟨hm,hn⟩ := orbitZ_monic hs
  have hz : Z.Monic := hm.sub_of_left (degree_C_le.trans_lt
    (by rw [degree_eq_natDegree hm.ne_zero,hn]; exact_mod_cast hs))
  have hz' : Z.natDegree = s := natDegree_sub_C.trans hn
  have hz0 : 0 < Z.natDegree := hz'.symm ▸ hs
  obtain ⟨A,B,hB,hAB⟩ := h.ratio hQ.ne_zero hs (angle_re d s) (angle_eq hs d)
    (angle_regular hs hd)
  have hB' : B.comp (X+C c) ≠ 0 := comp_ne (by simp) hB
  rw [← translate B _ c,← translate A (orbitZ s) c] at hAB
  obtain ⟨R,P,S,hr,hp,ho,h1,h2⟩ := split_pair hz hz0 hQ hB' hAB
  exact ⟨R,P,S,hr,hp,ho,h1,h2,by
    have h3 := split_degree hr hp hz0 h1
    rw [hz'] at h3
    exact h3⟩

theorem baxter_orbits {n : ℕ} {τ : ℂ → ℂ}
    (hs : 2 ≤ s) (hd : d.Coprime s) (hT : solves n (angle d s) τ T)
    (hQ : solves n (angle d s) τ Q) (hq : Q.Monic)
    (hlt : T.natDegree + Q.natDegree < 2 * n) (c : ℂ) :
    let Z := orbitZ s - C c
    ∃ R P S : ℂ[X], R.Monic ∧ P.Monic ∧ NoOrbit Z R ∧
      Q = R * P.comp Z ∧ T = R * S.comp Z ∧
      Q.natDegree = R.natDegree + P.natDegree * s := by
  have hn : Complex.sinh (angle d s) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < s) hd 1 (by omega) (by omega)
  exact complete_orbits (by omega) hd (solves.equal_shifts hn hT hQ hlt) hq c

end XXZ.Step61.Orbit

end
end
section
-- PhaseThreeOrbitTangent

/-! The kernel in step61_count §5.1. In place of expanding both
quotients in the basis over ℂ[Z], first solve for the unique remainder
G in ℂ[X] modulo P. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {Z R P S Q A B V W T : ℂ[X]}

theorem affine_solution (hp : P.Monic) (hc : IsCoprime P S) (T : ℂ[X]) :
    ∃ G J : ℂ[X], G.degree < P.degree ∧ P*J-S*G = T := by
  obtain ⟨a,b,hab⟩ := hc
  have hi : P ∣ (-b*T) %ₘ P - (-b*T) := dvd_modByMonic_sub _ _
  obtain ⟨j,hj⟩ := hi
  refine ⟨(-b*T) %ₘ P,a*T + S*j,degree_modByMonic_lt _ hp,?_⟩
  linear_combination T * hab - S * hj

theorem unique_division (hc : IsCoprime P S)
    (h : P*W = S*V) : ∃ D : ℂ[X], V = P * D ∧ W = S * D := by
  obtain ⟨a,b,hab⟩ := hc
  refine ⟨a*V+b*W,?_,?_⟩
  · linear_combination -V*hab - b*h
  · linear_combination -W*hab + a*h

theorem comp_lt (hz : 0 < Z.natDegree) (h : A.degree < B.degree) :
    (A.comp Z).degree < (B.comp Z).degree := by
  have hb : B ≠ 0 := by intro he;rw [he,degree_zero] at h;exact not_lt_bot h
  by_cases ha : A = 0
  · rw [ha,zero_comp,degree_zero,degree_eq_natDegree (comp_ne hz hb)]
    exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree ha,degree_eq_natDegree hb] at h
  apply degree_lt_degree
  rw [natDegree_comp,natDegree_comp]
  exact Nat.mul_lt_mul_of_pos_right (by exact_mod_cast h) hz

theorem mul_lt (hr : R ≠ 0) (h : A.degree < B.degree) : (R*A).degree < (R*B).degree := by
  have hb : B ≠ 0 := by intro he;rw [he,degree_zero] at h;exact not_lt_bot h
  by_cases ha : A = 0
  · rw [ha,mul_zero,degree_zero,degree_eq_natDegree (mul_ne_zero hr hb)]
    exact WithBot.bot_lt_coe _
  rw [degree_eq_natDegree ha,degree_eq_natDegree hb] at h
  apply degree_lt_degree
  rw [natDegree_mul hr ha,natDegree_mul hr hb]
  exact Nat.add_lt_add_left (by exact_mod_cast h) _

theorem degree_bound (hp : P ≠ 0) (hr : R ≠ 0)
    (hv : V.degree < (R*P).degree) (hg : A.degree < P.degree)
    (he : V = P*T + R*A) : T.degree < R.degree := by
  have h : (P*T).degree < (R*P).degree := by
    rw [show P*T = V - R*A by rw [he];ring]
    exact (degree_sub_le _ _).trans_lt (max_lt hv (mul_lt hr hg))
  by_contra! hh
  have ht : T ≠ 0 := by
    intro h0; rw [h0,degree_zero,degree_eq_natDegree hr] at hh
    exact (WithBot.bot_lt_coe _).not_ge hh
  rw [degree_eq_natDegree hr,degree_eq_natDegree ht] at hh
  rw [degree_eq_natDegree (mul_ne_zero hp ht),degree_eq_natDegree (mul_ne_zero hr hp),
    natDegree_mul hp ht,natDegree_mul hr hp,add_comm] at h
  exact (Nat.add_le_add_right (show R.natDegree ≤ T.natDegree by exact_mod_cast hh)
    P.natDegree).not_gt (by exact_mod_cast h)

theorem tangent (hz : 0 < Z.natDegree) (hr : R ≠ 0) (hp : P.Monic)
    (hc : IsCoprime P S) (hv : V.degree < (R * P.comp Z).degree)
    (he : P.comp Z * W - S.comp Z * V = R * T.comp Z) :
    ∃ D G J : ℂ[X], D.degree < R.degree ∧ G.degree < P.degree ∧
      V = P.comp Z*D + R*G.comp Z ∧ W = S.comp Z*D + R*J.comp Z ∧ P*J-S*G=T := by
  obtain ⟨G,J,hg,hj⟩ := affine_solution hp hc T
  rw [←hj,sub_comp,mul_comp,mul_comp] at he
  have hcc : IsCoprime (P.comp Z) (S.comp Z) := hc.map (compRingHom Z)
  obtain ⟨D,hd,hw⟩ := unique_division (V:=V-R*G.comp Z) (W:=W-R*J.comp Z) hcc
    (by linear_combination he)
  have h := sub_eq_iff_eq_add.mp hd
  exact ⟨D,G,J,degree_bound (comp_ne hz hp.ne_zero) hr hv (comp_lt hz hg) h,
    hg,h,sub_eq_iff_eq_add.mp hw,hj⟩

end XXZ.Step61.Orbit

end
end
section
-- PhaseThreeOrbitRecover

/-! Step 61 (12). Recover the three parameter differentials,
without dividing by values at any of the orbit points. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Orbit
open Step60.Fusion
variable {Z R P S Q A B V W T : ℂ[X]}

variable {d s : ℕ}

theorem tangent_injective {D D' G G' J J' : ℂ[X]}
    (hz : 0 < Z.natDegree) (hr : R ≠ 0) (hc : IsCoprime P S)
    (hD : D.degree < R.degree) (hD' : D'.degree < R.degree)
    (he : P.comp Z * D + R * G.comp Z = P.comp Z * D' + R * G'.comp Z)
    (hf : S.comp Z * D + R * J.comp Z = S.comp Z * D' + R * J'.comp Z) :
    D = D' ∧ G = G' ∧ J = J' := by
  obtain ⟨a,b,hab⟩ : IsCoprime (P.comp Z) (S.comp Z) := hc.map (compRingHom Z)
  have hu : R ∣ D-D' := by
    refine ⟨a*(G'.comp Z-G.comp Z)+b*(J'.comp Z-J.comp Z),?_⟩
    linear_combination a*he + b*hf - (D-D')*hab
  have hh := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt hu
    ((degree_sub_le _ _).trans_lt (max_lt hD hD')))
  subst D'
  exact ⟨rfl,comp_inj hz (mul_left_cancel₀ hr (add_left_cancel he)),
    comp_inj hz (mul_left_cancel₀ hr (add_left_cancel hf))⟩

theorem tangent_shifts {c : ℂ} (hs : 0 < s) (hd : d.Coprime s)
    (hr : R ≠ 0) (ho : NoOrbit (orbitZ s - C c) R) (hp : P.Monic)
    (hc : IsCoprime P S)
    (hv : V.degree < (R * P.comp (orbitZ s - C c)).degree)
    (he : EqualShifts (P.comp (orbitZ s - C c)*W - S.comp (orbitZ s - C c)*V)
      R (angle d s)) :
    let Z := orbitZ s - C c
    ∃ D G J : ℂ[X], D.degree < R.degree ∧ G.degree < P.degree ∧
      V = P.comp Z*D + R*G.comp Z ∧ W = S.comp Z*D + R*J.comp Z := by
  have hz : 0 < (orbitZ s - C c).natDegree := by
    rw [natDegree_sub_C,(orbitZ_monic hs).2];exact hs
  obtain ⟨A,B,hB,h⟩ := he.ratio hr hs (angle_re d s) (angle_eq hs d) (angle_regular hs hd)
  rw [←translate B (orbitZ s) c,←translate A (orbitZ s) c] at h
  obtain ⟨T,ht⟩ := ho.solve hz (comp_ne (by simp) hB) h
  obtain ⟨D,G,J,hd',hg,hv',hw',-⟩ := tangent hz hr hp hc hv ht
  exact ⟨D,G,J,hd',hg,hv',hw'⟩

end XXZ.Step61.Orbit

end
end
