import XXZ.Paper93BHTransfer
/-! Appendix A.2 of the frozen 93B manuscript. Ordered complex sites.
The proof adapts the homogeneous calculation of PhaseFourSiteNodeRapid
and PhaseFourSiteNodeBounds in this project. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Site.Node
open Step61.Site.Fusion Step61.Orbit Step61.Chart
set_option maxHeartbeats 1300000
variable {I : Type} [DecidableEq I] {n : ℕ} {z u r : ℂ} {P : Formula n}

def siteShift (θ : FcSite n) (z r : ℂ) := ∏ i, (Node.a z r ^ 2 - r^2*s (θ i))

theorem site_value (θ : FcSite n) (hr : r=2*exp (-u)) (z : ℂ) :
    siteShift θ z r = r^(2*(2*n))*sitePower θ (u+z) := by
  unfold siteShift sitePower
  rw [pow_mul]
  simp only [a_value hr,s,mul_pow,← mul_sub,prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]
 
theorem site_zero (θ : FcSite n) (z : ℂ) :
    siteShift θ z 0 = exp z ^ (2*(2*n)) := by
  simp [siteShift,Node.a,pow_mul]

lemma site_diff (θ : FcSite n) (z : ℂ) :
    Differentiable ℂ (siteShift θ z) := by unfold siteShift Node.a;fun_prop

lemma site_bound {θ : FcSite n} (ht : ∀ i, ‖θ i‖ ≤ 1/8)
    (hz : |z.re| ≤ 1) (hr : ‖r‖=1) :
    ‖siteShift θ z r‖ ≤ 10^(2*(2*n)) := by
  unfold siteShift
  rw [Complex.norm_prod]
  calc
    _ ≤ ∏ _i : Fin (2*n), (10:ℝ)^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      intro i _
      apply (norm_sub_le _ _).trans
      rw [norm_pow,norm_mul,norm_pow,hr,s,norm_pow]
      have hh := sinh_bound (z:=θ i) (by linarith [abs_re_le_norm (θ i), ht i])
      nlinarith [norm_nonneg (sinh (θ i)), norm_nonneg (Node.a z r), (a_bound hz hr.le).1]
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin,←pow_mul]

variable {θ : FcSite n}
def QopSite (θ : FcSite n) (z r : ℂ) (U : ℕ → FcMat n) (j : ℕ) : FcMat n :=
  b z r • (transfer θ z r * L U (z/2) r j) -
    (Node.a z r*h 0 r*siteShift θ z r) • L U (-(z/2)) r j -
    (Node.a 0 r*h z r*siteShift θ 0 r) • L U (3*z/2) r j

def constantSite (θ : FcSite n) (z r : ℂ) (U : ℕ → FcMat n) : FcMat n :=
  (2*sinh z*Node.a 0 r) • (siteShift θ 0 r • (1 : FcMat n) -
    L U (z/2) r n * L U (-(z/2)) r n)

def firstSite (P : Formula n) (θ : FcSite n) (z : ℂ) := Node.sequence 1 (recovered P (z,θ) ∘ Sum.inl)
def secondSite (P : Formula n) (θ : FcSite n) (z : ℂ) := Node.sequence 0 (recovered P (z,θ) ∘ Sum.inr)

theorem Qop_diffSite {θ : FcSite n} (z : ℂ) (U : ℕ → FcMat n) (j : ℕ) (i k : Word n) :
    Differentiable ℂ (fun r => QopSite θ z r U j i k) := by
  simp only [QopSite,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Node.a,h,b]
  have h₁ := transfer_diff θ
  have h₃ := site_diff θ
  have h₂ := L_diff (n:=n)
  fun_prop

set_option maxHeartbeats 850000 in
theorem Qop_eqSite {P : Formula n} (hP : UnscaledRead P) (he : Eligible P z θ)
    (hr : r=2*exp (-u)) : QopSite θ z r (firstSite P θ z) n = 0 := by
  have H := baxter hP he u
  simp only [Qmat,xi,shift_succ,Fusion.shift_zero,normDen,numeratorA,numeratorD,
    show u+z-z/2=u+z/2 by ring,show u+z+z-z/2=u+3*z/2 by ring] at H
  rw [QopSite,firstSite,transfer_value θ hr he.1,L_eval hr,L_eval hr,L_eval hr,
    b_value hr,site_value θ hr,site_value θ hr,a_value hr,h_value hr,h_value hr,a_value hr,add_zero u,←sub_eq_add_neg u]
  simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  have h0 := congrArg (fun A : FcMat n => (r^2/2 * r^(2*(2*n))*r^(2*n)) • A) H
  simp only [smul_add,smul_smul] at h0
  rw [sub_sub,sub_eq_zero]
  rw [show r^2/2*sinh (2*u+z)*(r^(2*n)*(r*sinh z)^(2*(2*n))) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(sinh (2*u+z)*sinh z^(2*(2*n))) by rw [mul_pow];ring,
    show r*sinh (u+z)*(r*cosh u)*(r^(2*(2*n))*sitePower θ (u+z))*r^(2*n) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(2*sinh (u+z)*cosh u*sitePower θ (u+z)) by ring,
    show r*sinh u*(r*cosh (u+z))*(r^(2*(2*n))*sitePower θ u)*r^(2*n) =
      r^2/2*r^(2*(2*n))*r^(2*n)*(2*sinh u*cosh (u+z)*sitePower θ u) by ring]
  exact h0

set_option maxHeartbeats 850000 in
theorem Top_eqSite {P : Formula n} (hP : UnscaledRead P) (he : Eligible P z θ)
    (hu : 0 < u.re) (hr : r=2*exp (-u)) : Node.Top z r (firstSite P θ z) (secondSite P θ z) n = constantSite θ z r (firstSite P θ z) := by
  have H := wronskian hP he hu
  simp only [Qmat,Tmat,xi,shift_succ,Fusion.shift_zero,show u+z-z/2=u+z/2 by ring] at H
  simp only [Node.Top,constantSite,firstSite,secondSite,L_eval hr,site_value θ hr,a_value hr,h_value hr,add_zero,←sub_eq_add_neg,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul]
  have h0 := congrArg (fun A : FcMat n => (r*r^(2*(2*n))) • A) H
  simp only [smul_sub,smul_smul] at h0
  have hr₂ : r^(2*(2*n)) = r^(2*n)*r^(2*n) := by rw [←pow_add,two_mul (2*n)]
  rw [show r*cosh u*(r^(2*n)*r^(2*n))= r*r^(2*(2*n))*cosh u by rw [hr₂];ring,
    show 2*sinh z*(r*sinh u)*(r^(2*(2*n))*sitePower θ u) =
      r*r^(2*(2*n))*(2*sinh z*sinh u*sitePower θ u) by ring,
    show 2*sinh z*(r*sinh u)*(r^(2*n)*r^(2*n)) =
      r*r^(2*(2*n))*(2*sinh z*sinh u) by rw [hr₂];ring]
  exact h0

theorem Qop_fullSite (hP : UnscaledRead P) (he : Eligible P z θ) (r : ℂ) :
    QopSite θ z r (firstSite P θ z) n = 0 := by
  by_cases hr : r=0
  · subst r
    ext i j
    have hc := (Qop_diffSite (θ:=θ) z (firstSite P θ z) n i j).continuous.continuousAt (x:=0)
    exact tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ)))
      (tendsto_const_nhds.congr' (by
        filter_upwards [self_mem_nhdsWithin] with y hy
        rw [Qop_eqSite hP he (parameter hy)]))
  exact Qop_eqSite hP he (parameter hr)

theorem Top_fullSite (hP : UnscaledRead P) (he : Eligible P z θ) (hr : ‖r‖=1) :
    Node.Top z r (firstSite P θ z) (secondSite P θ z) n = constantSite θ z r (firstSite P θ z) := by
  apply Top_eqSite hP he _ (parameter (norm_ne_zero_iff.mp (by rw [hr];exact one_ne_zero)))
  rw [neg_re,neg_pos,log_re,norm_div,hr,norm_ofNat]
  exact Real.log_neg (by norm_num) (by norm_num)

theorem first_topSite (P : Formula n) (θ : FcSite n) (z : ℂ) : firstSite P θ z n = 1 := by simp [firstSite,Node.sequence]
theorem second_topSite (P : Formula n) (θ : FcSite n) (z : ℂ) : secondSite P θ z n = 0 := by simp [secondSite,Node.sequence]

theorem Qop_zeroSite {θ : FcSite n} (z : ℂ) (U : ℕ → FcMat n) (j : ℕ) :
    QopSite θ z 0 U j =
      (exp z * exp z^j) • (transfer θ z 0 * U j) -
      (exp z * (exp z ^ n)^4 * (exp z ^ j)⁻¹) • U j -
      (exp z * (exp z ^ j)^3) • U j := by
  have hb : b z 0 = exp z := by simp [b,Node.a]
  have ha (z : ℂ) : Node.a z 0 = exp z := by simp [Node.a]
  have hh (z : ℂ) : h z 0 = exp z := by simp [h]
  simp only [QopSite,L_zero,site_zero,hb,ha,hh,exp_zero,one_pow,one_mul,mul_one,exp_pos_shift z,exp_neg_shift,
    exp_far_shift,Matrix.mul_smul,smul_smul,show exp z^(2*(2*n))=(exp z^n)^4 by rw [←pow_mul];congr 1;omega]

theorem tr_zeroSite (hP : UnscaledRead P) (he : Eligible P z θ) :
    transfer θ z 0 = (2*(exp z ^ n)^2) • (1 : FcMat n) := by
  have H := Qop_fullSite hP he 0
  rw [Qop_zeroSite,first_topSite,mul_one,sub_sub,sub_eq_zero,←add_smul] at H
  apply smul_right_injective (FcMat n) (mul_ne_zero (exp_ne_zero z) (pow_ne_zero n (exp_ne_zero z)))
  dsimp only
  rw [H,smul_smul]
  congr 1
  field_simp
  ring

theorem Qop_pivotSite (hP : UnscaledRead P) (he : Eligible P z θ) (j : ℕ) (hj : j < n) :
    QopSite θ z 0 (firstSite P θ z) j =
      (-(exp z * (exp z ^ n)^2 * exp z^j) * (2*sinh ((n-j:ℕ)*z))^2) • firstSite P θ z j := by
  rw [Qop_zeroSite,tr_zeroSite hP he,Matrix.smul_mul,one_mul,smul_smul,←sub_smul,←sub_smul,two_sinh,
    exp_neg,exp_nat_mul]
  congr 1
  have hh : exp z ^ n = exp z^(n-j) * exp z^j := by rw [←pow_add,Nat.sub_add_cancel hj.le]
  rw [hh]
  field_simp
  ring

theorem Top_pivotSite (P : Formula n) (θ : FcSite n) (z : ℂ) (j : ℕ) (hj : j < n) :
    Node.Top z 0 (firstSite P θ z) (secondSite P θ z) j =
      (-(2*sinh ((n-j:ℕ)*z))) • secondSite P θ z j := by
  have hh : h 0 0 = 1 := by simp [h]
  rw [Node.Top,hh,one_smul]
  simp only [L_zero,first_topSite,exp_pos_shift,exp_neg_shift,Matrix.smul_mul,
    Matrix.mul_smul,one_mul,mul_one,smul_smul,←sub_smul]
  rw [two_sinh,exp_neg,exp_nat_mul]
  congr 1
  have hu : exp z ^ n = exp z^(n-j) * exp z^j := by rw [←pow_add,Nat.sub_add_cancel hj.le]
  rw [hu]
  field_simp
  ring


end XXZ.Paper93B.H
end
