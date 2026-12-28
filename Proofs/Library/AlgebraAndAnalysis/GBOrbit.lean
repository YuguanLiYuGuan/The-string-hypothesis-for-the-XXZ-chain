import XXZ.PhaseFourDetOrbitPreimage

/-! Appendix A.4. Remove the factor 1+y in the older Wronskian
and estimate the sum of the two Euclidean norms with a common constant. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Paper93B.GB
open Step37.FcWronskian Step60.Fusion Step61.Auxiliary Step65.Orbits.Annulus

def bracket (η : ℂ) (G R : ℂ[X]) := W η G R /ₘ (X - C (-1))

theorem bracket_factor (η : ℂ) (G R : ℂ[X]) :
    (1+X) * bracket η G R = W η G R := by
  have hv (d : ℕ) : (Step61.Auxiliary.neg (cosh η) d).eval (-1) = 0 := by
    unfold Step61.Auxiliary.neg
    induction d using Nat.twoStepInduction with
    | zero => simp [lucas]
    | one => simp [lucas]
    | more d h₀ h₁ => simp [lucas,h₀,h₁]
  rw [show (1+X : ℂ[X]) = X-C (-1) by simp [add_comm], bracket,
    mul_divByMonic_eq_iff_isRoot, IsRoot]
  simp only [W, eval_finsetSum, eval_mul]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  unfold diffK
  split <;> simp [hv]

theorem bracket_eval (η : ℂ) (G R : ℂ[X]) (u : ℂ) (hu : 1+s u ≠ 0) :
    (s (u+η/2)-s (u-η/2)) * (bracket η G R).eval (s u) =
      G.eval (s (u+η/2))*R.eval (s (u-η/2)) -
      G.eval (s (u-η/2))*R.eval (s (u+η/2)) := by
  have h := W_eval η G R u
  rw [←bracket_factor,eval_mul,eval_add,eval_one,eval_X,mul_left_comm] at h
  exact mul_left_cancel₀ hu h

theorem norm_from_coeff {P : ℂ[X]} {n : ℕ} {D : ℝ}
    (hn : P.natDegree ≤ n) (h : ∀ j, ‖P.coeff j‖ ≤ D) :
    euclidean P ≤ (n+1:ℝ)*D := by
  refine (euclidean_le (coeffSum_nonneg P) (fun _ hz => value_unit hz P)).trans ?_
  change P.sum (fun _ c => ‖c‖) ≤ _
  rw [sum_over_range' _ (by simp) (n+1) (Nat.lt_succ_of_le hn)]
  apply le_trans (b:=∑ _ ∈ range (n+1), D)
  · exact sum_le_sum fun i _ => h i
  simp

theorem bracket_norm (x : Centre) (G : ℂ[X]) (hg : G.degree < x.N) :
    euclidean (W x.α G x.R) ≤
      (2*((x.N:ℝ)+x.M+1))*euclidean (bracket x.α G x.R) := by
  have hb : (bracket x.α G x.R).natDegree ≤ x.N+x.M := by
    rw [bracket, natDegree_divByMonic _ (monic_X_sub_C _)]
    exact (Nat.sub_le _ _).trans ((W_le x.regular_angle G x.R).trans
      (Nat.add_le_add (natDegree_le_of_degree_le hg.le) le_rfl))
  have hn : 0 ≤ euclidean (bracket x.α G x.R) := Real.sqrt_nonneg _
  apply euclidean_le (by positivity)
  intro z hz
  rw [←bracket_factor,eval_mul,norm_mul,eval_add,eval_one,eval_X,mul_assoc]
  have h₀ : ‖1+z‖ ≤ 2 := (norm_add_le 1 z).trans (by rw [hz,norm_one];norm_num)
  refine mul_le_mul h₀ ((value_unit hz _).trans ?_) (norm_nonneg _) (by norm_num)
  simpa only [Nat.cast_add] using coeffSum_le hb

def factor (x : Centre) := x.price * (2*((x.N:ℝ)+x.M+1)) +
  x.separationPrice + 2*((x.n:ℝ)+1)*x.liftPrice

theorem factor_control : Controlled Centre.scale factor := by
  open Centre in
    have ht := scale_one.const 2 (by norm_num)
    have hh := ht.mul (((N_size.cast.add M_size.cast scale_one).add one scale_one))
    exact (((price_control.mul hh).add pair_price scale_one).add
      ((ht.mul (n_size.cast.add one scale_one)).mul lift_control) scale_one)

theorem pair_bound (x : Centre) {K : ℝ} (hK : 1 ≤ K) (hp : x.separationPrice ≤ K)
    (z : ℂ) :
    K⁻¹ * (max 1 ‖z‖)^x.c ≤ ‖x.p.eval z‖ + ‖(-x.q).eval z‖ := by
  have hk := zero_lt_one.trans_le hK
  rw [eval_neg,norm_neg,inv_mul_le_iff₀ hk]
  have hz : max 1 ‖z‖ ≤ b 1 z :=
    max_le (one_b _ _) (by simpa using norm_le_power (s:=1) (by decide) z)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hz x.c) 2).trans
    ((x.lower z).trans ?_)
  have hs := norm_nonneg (x.p.eval z)
  have ht := norm_nonneg (x.q.eval z)
  exact mul_le_mul (hp.trans (by nlinarith)) (by nlinarith) (by positivity) (sq_nonneg _)

/-- A witness for the distance bound, a pointwise estimate throughout the
plane, and a polynomial lift. With k=0 the witness has degree below zero. -/
def OrbitBounds (n s p : ℕ) (R P T : ℂ[X]) (K : ℝ) : Prop :=
  let L := orbitLambda s p
  let p₁ := P.comp L
  let q₁ := -T.comp L
  (∀ z : ℂ, K⁻¹ * (max 1 ‖z‖)^(s*P.natDegree) ≤ ‖p₁.eval z‖ + ‖q₁.eval z‖) ∧
  ∀ G : ℂ[X], G.degree < ↑(R.natDegree+2*s*P.natDegree) →
    (∃ F : ℂ[X], F.degree < ↑(2*P.natDegree) ∧
      euclidean (G-R*F.comp L) ≤ K*euclidean (bracket (angle p s) G R)) ∧
    ∃ V W₁ : ℂ[X], V.degree < n ∧ W₁.degree < n ∧ p₁*W₁+q₁*V=G ∧
      euclidean V + euclidean W₁ ≤ K*euclidean G

theorem orbit_bounds (x : Centre) {K : ℝ} (hk : 1 ≤ K) (hc : factor x ≤ K) :
    OrbitBounds x.n x.m x.d x.R x.P x.T K := by
  have ha := Centre.price_control.nonneg x
  have hb := Centre.lift_control.nonneg x
  have hd := Centre.pair_price.nonneg x
  have h₁ : 0 ≤ x.price*(2*((x.N:ℝ)+x.M+1)) := by positivity
  have h₂ : 0 ≤ 2*((x.n:ℝ)+1)*x.liftPrice := by positivity
  unfold factor at hc
  constructor
  · intro z
    rw [Nat.mul_comm,←x.quota]
    exact pair_bound x hk (by linarith) z
  intro G hg
  have he : x.R.natDegree+2*x.m*x.P.natDegree=x.N := by
    rw [Nat.mul_assoc,Nat.mul_comm x.m,←x.quota, x.size_N]
    change x.M+2*x.c=_
    have := x.size
    omega
  rw [he] at hg
  constructor
  · obtain ⟨F,hF,h⟩ := x.estimate G hg
    refine ⟨F,hF,?_⟩
    rw [mul_comm x.R]
    have hh := h.trans (mul_le_mul_of_nonneg_left (bracket_norm x G hg) ha)
    rw [←mul_assoc] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _))
  obtain ⟨U,V,hU,hV,hG,h₃,h₄⟩ := x.lift hg
  refine ⟨U,V,hU,hV,?_,?_⟩
  · rw [neg_mul,←sub_eq_add_neg]
    exact hG
  have h := add_le_add (norm_from_coeff (natDegree_le_of_degree_le hU.le) h₃)
    (norm_from_coeff (natDegree_le_of_degree_le hV.le) h₄)
  apply h.trans
  rw [←two_mul,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

end XXZ.Paper93B.GB
