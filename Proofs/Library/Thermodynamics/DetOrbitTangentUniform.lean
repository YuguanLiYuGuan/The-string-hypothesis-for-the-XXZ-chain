import XXZ.PhaseFourDetOrbitPreimage

/-! Step 63 resonance §4 in the coordinates of Step 61 (14).
Restrict equation (8) to degree < deg p. In that degree range
the Bézout solution is unique, including when p is constant. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Annulus
variable {n c : ℕ} {p q u v U V : ℂ[X]} {A : ℝ}

theorem sum_of_coeff (hp : p.natDegree ≤ n) (h : ∀ j, ‖p.coeff j‖ ≤ A) :
    coeffSum p ≤ (n+1:ℝ)*A := by
  change p.sum (fun _ z => ‖z‖) ≤ _
  rw [sum_over_range' _ (by simp) (n+1) (Nat.lt_succ_of_le hp)]
  apply le_trans (b:=∑ _ ∈ range (n+1), A)
  · exact sum_le_sum fun j _ => h j
  simp

theorem short_unique (hp : p ≠ 0) (h : IsCoprime p q)
    (hu : u.degree < p.natDegree) (hU : U.degree < p.natDegree)
    (he : p*V-q*U=p*v-q*u) : u=U ∧ v=V := by
  have hl : p ∣ u-U :=
    h.dvd_of_dvd_mul_left ⟨v-V,by linear_combination he⟩
  have hz : u=U := by
    by_contra hn
    have h₀ := sub_ne_zero.mpr hn
    have hh := (degree_sub_le _ _).trans_lt (max_lt hu hU)
    exact (not_le.mpr ((natDegree_lt_iff_degree_lt h₀).mpr hh)) (natDegree_le_of_dvd hl h₀)
  rw [hz] at he
  refine ⟨hz,mul_left_cancel₀ hp ?_⟩
  linear_combination -he

namespace Centre
variable (x : Centre)

def tangentLoss := pairLoss 0 x.c (x.c-1) x.pairSize x.separationPrice

theorem tangent_control : Controlled scale tangentLoss := by
  have ha : LinearSize scale (fun _ => 0) := c_size.of_le fun _ => Nat.zero_le _
  have hn : LinearSize scale (fun y => y.c-1) := c_size.of_le fun _ => Nat.sub_le _ _
  exact pairLoss_control ha c_size hn pairSize_control pair_price

theorem short (hu : u.degree < x.c) (hv : v.degree < x.c) :
    (∀ j, ‖u.coeff j‖ ≤ x.tangentLoss*coeffSum (x.p*v-x.q*u)) ∧
    (∀ j, ‖v.coeff j‖ ≤ x.tangentLoss*coeffSum (x.p*v-x.q*u)) := by
  rcases Nat.eq_zero_or_pos x.c with h|h
  · rw [h] at hu hv
    have h₁ : u=0 := by
      by_contra hn
      exact (Nat.not_lt_zero _) ((natDegree_lt_iff_degree_lt hn).mpr hu)
    have h₂ : v=0 := by
      by_contra hn
      exact (Nat.not_lt_zero _) ((natDegree_lt_iff_degree_lt hn).mpr hv)
    rw [h₁,h₂]
    simp [coeffSum]
  have hg : (x.p*v-x.q*u).degree < ↑(x.c+x.c) :=
    (degree_sub_le _ _).trans_lt (max_lt (Step61.Chart.small_mul (P:=x.p) le_rfl hv)
      (Step61.Chart.small_mul x.reduced.bp hu))
  obtain ⟨U,V,hU,hV,he,h₁,h₂⟩ := bezout h x.monic_p x.reduced.cop
    (show x.p.natDegree=x.c from rfl) x.reduced.bp le_rfl
    (pairSize_control.nonneg x) (pair_price.nonneg x)
    (le_add_of_nonneg_right (coeffSum_nonneg x.q))
    (le_add_of_nonneg_left (coeffSum_nonneg x.p)) x.lower hg
  obtain ⟨rfl,rfl⟩ := short_unique x.monic_p.ne_zero x.reduced.cop hu hU he
  rw [Nat.sub_self] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem short_sum (hu : u.degree < x.c) (hv : v.degree < x.c) :
    coeffSum u ≤ (x.c+1:ℝ)*(x.tangentLoss*coeffSum (x.p*v-x.q*u)) ∧
    coeffSum v ≤ (x.c+1:ℝ)*(x.tangentLoss*coeffSum (x.p*v-x.q*u)) :=
  ⟨sum_of_coeff (natDegree_le_of_degree_le hu.le) (x.short hu hv).1,
    sum_of_coeff (natDegree_le_of_degree_le hv.le) (x.short hu hv).2⟩

end Centre
end XXZ.Step65.Orbits.Annulus

end

/-! Step 63 resonance §4 in Step 61 coordinates. Quantitative
inverse of the differential of the centre family. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Annulus.Centre
open Step60.Fusion
variable (x : Centre) {u v r F G : ℂ[X]}

def commonPrice := (x.c+1:ℝ) *
  (x.tangentLoss * (2^(x.c+x.c) * ((x.N+1:ℝ)*x.pairSize)))
def residualPrice := 2^x.M*((x.n+1:ℝ)*(1+coeffSum x.R*x.commonPrice))

theorem common_control : Controlled scale commonPrice := by
  have ha := (N_size.cast.add one scale_one).mul pairSize_control
  have hb := ((c_size.add c_size).power 2 (by norm_num)).mul ha
  exact (c_size.cast.add one scale_one).mul (tangent_control.mul hb)

theorem residual_control : Controlled scale residualPrice :=
  (M_size.power 2 (by norm_num)).mul ((n_size.cast.add one scale_one).mul
    (one.add (R_control.mul common_control) scale_one))

theorem source_size (hu : u.natDegree ≤ x.n) (hv : v.natDegree ≤ x.n) :
    coeffSum (x.p*v-x.q*u) ≤ (x.N+1:ℝ)*x.pairSize*(coeffSum u+coeffSum v) := by
  have hp : x.p.natDegree+v.natDegree ≤ x.N := by
    rw [x.size_N,add_comm x.n x.c]
    exact Nat.add_le_add le_rfl hv
  have hq : x.q.natDegree+u.natDegree ≤ x.N := by
    rw [x.size_N,add_comm x.n x.c]
    exact Nat.add_le_add x.reduced.bp hu
  apply (products hp hq).trans
  rw [mul_assoc (x.N+1:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold pairSize
  linarith only [mul_nonneg (coeffSum_nonneg x.p) (coeffSum_nonneg u),
    mul_nonneg (coeffSum_nonneg x.q) (coeffSum_nonneg v)]

theorem tangent_pair (hu : u.natDegree ≤ x.n) (hv : v.natDegree ≤ x.n)
    (hF : F.degree < x.c) (hG : G.degree < x.c)
    (he : u=r*x.p+x.R*F) (he' : v=r*x.q+x.R*G) :
    coeffSum F ≤ x.commonPrice*(coeffSum u+coeffSum v) ∧
    coeffSum G ≤ x.commonPrice*(coeffSum u+coeffSum v) := by
  have hd : (x.p*G-x.q*F).natDegree ≤ x.c+x.c := by
    apply (natDegree_sub_le _ _).trans
    exact max_le (natDegree_mul_le.trans (Nat.add_le_add le_rfl (natDegree_le_of_degree_le hG.le)))
      (natDegree_mul_le.trans (Nat.add_le_add x.reduced.bp (natDegree_le_of_degree_le hF.le)))
  have hh : (x.p*G-x.q*F)*x.R=x.p*v-x.q*u := by rw [he,he'];ring
  have h := mignotte x.monic (x.p*G-x.q*F)
  rw [hh] at h
  have ht := h.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd)
    (x.source_size hu hv) (coeffSum_nonneg _) (by positivity))
  have hx := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht
    (tangent_control.nonneg x)) (by positivity : 0 ≤ (x.c+1:ℝ))
  have hy := x.short_sum hF hG
  refine ⟨hy.1.trans (hx.trans_eq ?_),hy.2.trans (hx.trans_eq ?_)⟩ <;> unfold commonPrice <;> ring

theorem tangent_R (hu : u.natDegree ≤ x.n) (hv : v.natDegree ≤ x.n)
    (hF : F.degree < x.c) (hG : G.degree < x.c) (hr : r.natDegree ≤ x.M)
    (he : u=r*x.p+x.R*F) (he' : v=r*x.q+x.R*G) :
    coeffSum r ≤ x.residualPrice*(coeffSum u+coeffSum v) := by
  have ht := (x.tangent_pair hu hv hF hG he he').1
  have h := mignotte x.monic_p r
  have h₀ : r*x.p = u*1-x.R*F := by rw [he];ring
  have h₁ : u.natDegree+(1:ℂ[X]).natDegree ≤ x.n := by simpa using hu
  have h₂ : x.R.natDegree+F.natDegree ≤ x.n :=
    (Nat.add_le_add le_rfl (natDegree_le_of_degree_le hF.le)).trans_eq x.size
  rw [h₀] at h
  apply h.trans
  apply (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hr)
    (products h₁ h₂) (coeffSum_nonneg _) (by positivity)).trans
  have h₃ : coeffSum 1 = 1 := by
    simpa only [pow_zero] using (show coeffSum (X^0) = 1 by rw [coeffSum,support_X_pow,Finset.sum_singleton,coeff_X_pow_self,norm_one])
  rw [h₃,mul_one]
  have hy := add_le_add (le_add_of_nonneg_right (coeffSum_nonneg v) : coeffSum u ≤ _)
    (mul_le_mul_of_nonneg_left ht (coeffSum_nonneg x.R))
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy
    (by positivity : 0 ≤ (x.n+1:ℝ))) (by positivity : 0 ≤ (2:ℝ)^x.M)).trans
  exact le_of_eq (by unfold residualPrice;ring)

end XXZ.Step65.Orbits.Annulus.Centre

end

/-! Step 63 resonance §4. Recover the ordinary coefficients from
the two tangent polynomials in the orbit variable. This last step
costs at most 2^(m*k) before extracting each coefficient. -/
noncomputable section
open Polynomial
namespace XXZ.Step65.Orbits.Annulus
open Step60.Fusion
variable {m d c : ℕ} {P L : ℂ[X]}

theorem recover (hm : 0 < m) (hL : Disc L m)
    (hd : (P.comp L).natDegree ≤ c) (j : ℕ) :
    ‖P.coeff j‖ ≤ 2^c*coeffSum (P.comp L) := by
  apply (coeff_euclidean _ _).trans
  rw [mul_comm]
  apply euclidean_le (mul_nonneg (coeffSum_nonneg _) (by positivity))
  intro z hz
  obtain ⟨u,hu,rfl⟩ := hL.preimage hm hz
  rw [←eval_comp]
  exact eval_growth hd (by norm_num) hu

theorem comp_short {k : ℕ} (hm : 0 < m) (hP : P.degree < k) (d : ℕ) :
    (P.comp (orbitLambda m d)).degree < ↑(k*m) := by
  by_cases h : P=0
  · rw [h,zero_comp,degree_zero];exact WithBot.bot_lt_coe _
  apply lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr _)
  rw [natDegree_comp,(disc hm d).degree]
  exact Nat.mul_lt_mul_of_pos_right ((natDegree_lt_iff_degree_lt h).mpr hP) hm

namespace Centre

def tangentPrice (x : Centre) := x.residualPrice + 2^x.c*x.commonPrice

theorem tangent_uniform : Controlled scale tangentPrice :=
  residual_control.add ((c_size.power 2 (by norm_num)).mul common_control) scale_one

theorem uniform_tangent : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Centre) (u v r F G : ℂ[X]),
    u.natDegree ≤ x.n → v.natDegree ≤ x.n → r.natDegree ≤ x.M →
    F.degree < x.P.natDegree → G.degree < x.P.natDegree →
    u=r*x.p+x.R*F.comp (orbitLambda x.m x.d) →
    v=r*x.q+x.R*G.comp (orbitLambda x.m x.d) →
    ∀ j, ‖r.coeff j‖ ≤ Real.exp (C*x.scale)*(coeffSum u+coeffSum v) ∧
      ‖F.coeff j‖ ≤ Real.exp (C*x.scale)*(coeffSum u+coeffSum v) ∧
      ‖G.coeff j‖ ≤ Real.exp (C*x.scale)*(coeffSum u+coeffSum v) := by
  obtain ⟨C,hC,h⟩ := tangent_uniform
  refine ⟨C,hC,fun x u v r F G hu hv hr hF hG he he' j => ?_⟩
  have hm : 0 < x.m := le_trans (by decide : 1≤2) x.hm
  have hf := comp_short hm hF x.d
  have hg := comp_short hm hG x.d
  rw [←x.quota] at hf hg
  have hs := add_nonneg (coeffSum_nonneg u) (coeffSum_nonneg v)
  have h₁ : x.residualPrice ≤ Real.exp (C*x.scale) :=
    (le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) x.c)
      (common_control.nonneg x))).trans (h x).2
  have h₂ : 2^x.c*x.commonPrice ≤ Real.exp (C*x.scale) :=
    (le_add_of_nonneg_left (residual_control.nonneg x)).trans (h x).2
  have hx := x.tangent_R hu hv hf hg hr he he'
  have hy := x.tangent_pair hu hv hf hg he he'
  have hl {P : ℂ[X]} (hp : (P.comp (orbitLambda x.m x.d)).degree < x.c)
      (hh : coeffSum (P.comp (orbitLambda x.m x.d)) ≤ x.commonPrice*(coeffSum u+coeffSum v)) :
      ‖P.coeff j‖ ≤ Real.exp (C*x.scale)*(coeffSum u+coeffSum v) := by
    apply (recover hm (disc hm x.d) (natDegree_le_of_degree_le hp.le) j).trans
    apply (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (2:ℝ)^x.c)).trans
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₂ hs
  have hj : ‖r.coeff j‖ ≤ coeffSum r :=
    (coeff_euclidean _ _).trans (euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _)
  exact ⟨hj.trans (hx.trans (mul_le_mul_of_nonneg_right h₁ hs)),hl hf hy.1,hl hg hy.2⟩

end Centre
end XXZ.Step65.Orbits.Annulus
