import XXZ.Paper93BGBOrbit

/-! Appendix A.1, last paragraph. Apply the Mahler measure estimate to
the scaled polynomial on the unit circle. This avoids estimating all
the coefficients of the lifted polynomial individually. -/
noncomputable section
open Polynomial
namespace XXZ.Paper93B.GB
open Step65.Orbits.Annulus

theorem monic_root_circle {P : ℂ[X]} (hp : P.Monic) {t A : ℝ}
    (ht : 0 < t) (ha : 0 ≤ A)
    (h : ∀ z : ℂ, ‖z‖=t → ‖P.eval z‖ ≤ A*t^P.natDegree)
    {w : ℂ} (hw : P.IsRoot w) : ‖w‖ ≤ A*t := by
  let U := P.comp (C (t:ℂ)*X)
  have ht' : (t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hn : ‖(t:ℂ)‖ = t := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
  have hU : U.IsRoot (w/t) := by
    unfold U
    rw [IsRoot,eval_comp,eval_mul,eval_C,eval_X,mul_div_cancel₀ _ ht']
    exact hw
  have he : ‖U.leadingCoeff‖ = t^P.natDegree := by
    unfold U
    rw [leadingCoeff_comp (by rw [natDegree_C_mul_X _ ht'];decide),
      hp.leadingCoeff,one_mul,leadingCoeff_C_mul_X,norm_pow,hn]
  have hh : U.mahlerMeasure ≤ A*t^P.natDegree := by
    refine U.mahlerMeasure_le_sqrt_sum_sq_norm_coeff.trans (euclidean_le (by positivity) ?_)
    intro z hz
    unfold U
    rw [eval_comp,eval_mul,eval_C,eval_X]
    exact h _ (by rw [norm_mul,hn,hz,mul_one])
  obtain ⟨V,hV⟩ := dvd_iff_isRoot.mpr hU
  rw [hV,leadingCoeff_mul,(monic_X_sub_C _).leadingCoeff,one_mul] at he
  rw [hV,mahlerMeasure_mul,mahlerMeasure_X_sub_C,norm_div,hn] at hh
  have hl : ‖w‖/t*t^P.natDegree ≤ A*t^P.natDegree :=
    (mul_le_mul (le_max_right _ _) (he.symm.le.trans V.leadingCoeff_le_mahlerMeasure)
      (by positivity) (le_max_of_le_left zero_le_one)).trans hh
  exact (div_le_iff₀ ht).mp (le_of_mul_le_mul_right hl (by positivity))

theorem lift_degree (u : Multiset ℂ) :
    (u.map Step65.Orbits.Annulus.factor).prod.natDegree = 2*u.card := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons a u ih =>
    have hm := monic_multiset_prod_of_monic u Step65.Orbits.Annulus.factor
      (fun i _ => factor_monic i)
    rw [Multiset.map_cons,Multiset.prod_cons,natDegree_mul (factor_monic a).ne_zero hm.ne_zero,
      ih,Multiset.card_cons,Step65.Orbits.Annulus.factor,natDegree_quadratic (by norm_num)]
    omega

theorem root_chi {Q : ℂ[X]} (hq : Q.Monic) {t A : ℝ} (ht : 0<t) (ha : 0 ≤ A)
    (h : ∀ z : ℂ, ‖z‖ = t → ‖Q.eval (x z)‖ ≤ A*(t/4)^Q.natDegree)
    {r : ℂ} (hr : Q.IsRoot r) : ‖r‖ ≤ A*t := by
  have hpre : ∃ w, 1 ≤ ‖w‖ ∧ x w = r := by
    obtain ⟨w,hw,he⟩ := x_preimage r
    rcases le_total 1 ‖w‖ with h₁|h₁
    · exact ⟨w,h₁,he⟩
    exact ⟨w⁻¹,by rw [norm_inv];exact (one_le_inv₀ (norm_pos_iff.mpr hw)).mpr h₁,
      by rw [x_inv,he]⟩
  obtain ⟨w,hw,hx⟩ := hpre
  have hn : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans_le hw)
  let U := (Q.roots.map Step65.Orbits.Annulus.factor).prod
  have hm : U.Monic := monic_multiset_prod_of_monic Q.roots Step65.Orbits.Annulus.factor
    (fun i _ => factor_monic i)
  have hs := IsAlgClosed.splits Q
  have hu : U.IsRoot w := by
    unfold U
    rw [IsRoot,lift_eval _ hn,←hs.eval_eq_prod_roots_of_monic hq,hx,
      show Q.eval r = 0 from hr,mul_zero]
  have hi : ‖w⁻¹‖ ≤ 1 := by rw [norm_inv];exact inv_le_one_of_one_le₀ hw
  have hle : ‖r‖ ≤ ‖w‖ := by
    rw [←hx,x,norm_div]
    norm_num
    linarith [norm_sub_le (w+w⁻¹) (2:ℂ),norm_add_le w w⁻¹,show ‖(2:ℂ)‖=2 by norm_num]
  refine hle.trans (monic_root_circle hm ht ha ?_ hu)
  intro z hz
  have hz' : z ≠ 0 := norm_pos_iff.mp (hz.trans_gt ht)
  unfold U
  rw [lift_degree,lift_eval _ hz',←hs.natDegree_eq_card_roots,
    ←hs.eval_eq_prod_roots_of_monic hq,norm_mul,norm_pow,norm_mul,hz]
  refine (mul_le_mul_of_nonneg_left (h z hz) (by positivity)).trans_eq ?_
  rw [mul_left_comm,←mul_pow,show ‖(4:ℂ)‖*t*(t/4)=t^2 by norm_num;ring,pow_mul]

theorem quadratic_root {Q : ℂ[X]} (hq : Q.Monic) {n : ℕ} (hn : 1 ≤ n) (hd : Q.natDegree=n)
    {A : ℝ} (ha : 0 ≤ A)
    (h : ∀ z : ℂ, ‖z‖=(4*(n:ℝ))^2 → ‖Q.eval (x z)‖ ≤ A*((4*(n:ℝ))^2/4)^n)
    {r : ℂ} (hr : Q.IsRoot r) : ‖r‖ ≤ (16*A)*(n:ℝ)^2 := by
  have ht : 0 < (4*(n:ℝ))^2 := by positivity
  exact (root_chi hq ht ha (by rw [hd];exact h) hr).trans_eq (by ring)

end XXZ.Paper93B.GB
