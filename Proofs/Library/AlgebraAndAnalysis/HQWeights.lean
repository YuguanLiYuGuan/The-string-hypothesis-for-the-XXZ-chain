import XXZ.PhaseFourSiteStripFinite

/-! Elementary bounds for the homogeneous chain on exp(Re u) = 4 n. -/
noncomputable section
open Complex Finset
namespace XXZ.Paper93B.HQ
open Step61.Site.Fusion

variable {η u : ℂ} {R : ℝ} {n : ℕ}

theorem shifted (hi : η.re = 0) (hu : ‖exp u‖ = R) (j : ℕ) :
    ‖exp (u+j*η)‖ = R := by
  rw [exp_add,norm_mul,pure_pow hi,mul_one,hu]

theorem hyper (hu : ‖exp u‖ = R) (hr : 4 ≤ R) :
    (R-1)/2 ≤ ‖cosh u‖ ∧ ‖cosh u‖ ≤ (R+1)/2 ∧ ‖sinh u‖ ≤ (R+1)/2 := by
  have ha : ‖exp (-u)‖ ≤ 1 := by
    rw [exp_neg,norm_inv,hu]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hb := norm_sub_norm_le (exp u) (-exp (-u))
  rw [norm_neg,sub_neg_eq_add] at hb
  rw [cosh,sinh,norm_div,norm_div,norm_ofNat]
  constructor
  · linarith
  constructor
  · linarith [norm_add_le (exp u) (exp (-u))]
  linarith [norm_sub_le (exp u) (exp (-u))]

theorem ratios (hn : 1 ≤ n) (hi : η.re = 0) (hu : ‖exp u‖ = 4*n) (M : ℕ) :
    Ratios (cshift η u) M (1+1/(n:ℝ)) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by linarith
  have hb (j : ℕ) := hyper (shifted hi hu j) (by linarith)
  have hc (j : ℕ) : 0 < ‖cshift η u j‖ := by
    unfold cshift shift
    linarith [(hb j).1]
  refine ⟨by linarith [one_div_pos.mpr hp],fun j _ => norm_pos_iff.mp (hc j),?_⟩
  intro i _ j _
  rw [norm_div,div_le_iff₀ (hc j)]
  have hg : (4*(n:ℝ)+1)/2 ≤ (1+1/(n:ℝ))*((4*n-1)/2) := by
    field_simp
    linarith
  exact (hb i).2.1.trans (hg.trans (mul_le_mul_of_nonneg_left (hb j).1 (by positivity)))

theorem head (hi : η.re = 0) (hu : ‖exp u‖ = R) (hr : 4 ≤ R) (M : ℕ) :
    ‖sinh (2*u+M*η) / (2*cosh u*cshift η u M)‖ ≤ 8 := by
  have hx : ‖exp (2*u)‖ = R*R := by rw [two_mul,exp_add,norm_mul,hu]
  have hh := (hyper (shifted hi hx M) (by nlinarith)).2.2
  have ha : R/4 ≤ ‖cosh u‖ := by linarith [(hyper hu hr).1]
  have hb : R/4 ≤ ‖cshift η u M‖ := by
    unfold cshift shift
    linarith [(hyper (shifted hi hu M) hr).1]
  have hc := mul_le_mul ha hb (by linarith) (norm_nonneg _)
  rw [norm_div,norm_mul,norm_mul,norm_ofNat,div_le_iff₀ (by nlinarith :
    0 < 2*‖cosh u‖*‖cshift η u M‖)]
  nlinarith

theorem weight_error (hu : ‖exp u‖ = R) (hr : 4 ≤ R) (η : ℂ) :
    ‖weight η u - 2*sinh η‖ ≤ ‖sinh η‖ := by
  have hc : 0 < ‖cosh u‖ := by linarith [(hyper hu hr).1]
  have hb : 2*R⁻¹ ≤ ‖cosh u‖ := by
    have ha : R⁻¹ ≤ 1/4 := by rw [←one_div]; gcongr
    linarith [(hyper hu hr).1]
  have hd : ‖sinh u-cosh u‖ = R⁻¹ := by
    rw [sinh,cosh,show (exp u-exp (-u))/2-(exp u+exp (-u))/2 = -exp (-u) by ring,
      norm_neg,exp_neg,norm_inv,hu]
  have he : weight η u-2*sinh η = 2*sinh η*(sinh u-cosh u)/cosh u := by
    have := norm_pos_iff.mp hc
    rw [weight]
    field_simp
  rw [he,norm_div,norm_mul,hd,norm_mul,norm_ofNat,div_le_iff₀ hc]
  linarith [mul_le_mul_of_nonneg_left hb (norm_nonneg (sinh η))]

theorem lower (hi : η.re = 0) (hu : ‖exp u‖ = R) (hr : 4 ≤ R) (j : ℕ) :
    j*‖sinh η‖ ≤ ‖total η u j‖ := by
  have hd : ‖total η u j - j*(2*sinh η)‖ ≤ j*‖sinh η‖ := by
    have he : (j:ℂ)*(2*sinh η) = ∑ _k ∈ range j, (2*sinh η) := by simp
    rw [total,he,←sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((sum_le_sum
      (fun k (_ : k ∈ range j) => weight_error (shifted hi hu k) hr η)).trans_eq ?_)
    simp
  have h := norm_sub_norm_le (j*(2*sinh η)) (total η u j)
  rw [norm_sub_rev,norm_mul,norm_natCast,norm_mul,norm_ofNat] at h
  linarith

end XXZ.Paper93B.HQ

/-! Consecutive members of a converging subsequence of powers
give a return to the starting rapidity. The TQ−QT term tends to
zero there, even if the return times stay bounded. -/
open Filter Polynomial
open scoped Topology
namespace XXZ.Paper93B.HQ
open Step37 Step37.FcWronskian Step61.Site.Fusion
variable {η u : ℂ} {R C : ℝ} {n : ℕ} {w : Index n → ℂ}

theorem return_times (hi : η.re = 0) (u : ℂ) :
    ∃ d : ℕ → ℕ, (∀ k, 1 ≤ d k) ∧
      Tendsto (fun k => xi η u (d k)) atTop (𝓝 (xi η u 0)) := by
  have ha : ∀ k : ℕ, rotation η ^ k ∈ Metric.sphere (0:ℂ) 1 := by
    intro k
    rw [Metric.mem_sphere,dist_zero_right,norm_pow,rotation_abs hi,one_pow]
  obtain ⟨y,hy,f,hf,ht⟩ := (isCompact_sphere _ _).tendsto_subseq ha
  have hy' : y ≠ 0 := fun h => by simp [h] at hy
  let d := fun k => f (k+1) - f k
  have hp (k : ℕ) : f k < f (k+1) := hf (Nat.lt_succ_self k)
  refine ⟨d,fun k => Nat.sub_pos_of_lt (hp k),?_⟩
  have hr : Tendsto (fun k => rotation η ^ d k) atTop (𝓝 1) := by
    have he := (ht.comp (tendsto_add_atTop_nat 1)).mul (ht.inv₀ hy')
    rw [mul_inv_cancel₀ hy'] at he
    apply he.congr'
    exact Eventually.of_forall fun k => (pow_sub₀ _ (exp_ne_zero (2*η)) (hp k).le).symm
  have hs : start η u ≠ 0 := exp_ne_zero _
  have hg := (tendsto_const_nhds (x:=start η u)).mul hr
  rw [mul_one] at hg
  simp_rw [xi_circle,pow_zero,mul_one]
  exact ((hg.add (hg.inv₀ hs)).sub tendsto_const_nhds).div_const 4

theorem returned (hi : η.re = 0) (hs : sinh η ≠ 0)
    (hu : ‖exp u‖ = R) (hr : 4 ≤ R)
    (h : ∀ j : ℕ, 1 ≤ j → ‖rhs η u w j‖ ≤ j*‖sinh η‖*C) :
    ‖q η u w 0‖^2 ≤ C := by
  obtain ⟨d,hd,hx⟩ := return_times hi u
  have hq : Tendsto (fun k => q η u w (d k)) atTop (𝓝 (q η u w 0)) :=
    ((Q n w).continuous.tendsto _).comp hx
  have ht : Tendsto (fun k => t η u w (d k)) atTop (𝓝 (t η u w 0)) :=
    ((FcWronskian.T n w).continuous.tendsto _).comp hx
  have hp := norm_pos_iff.mpr hs
  let b := fun k => t η u w (d k)*q η u w 0 - q η u w (d k)*t η u w 0
  have hb : Tendsto b atTop (𝓝 0) := by
    have he := (ht.mul_const (q η u w 0)).sub (hq.mul_const (t η u w 0))
    rwa [mul_comm (t η u w 0),sub_self] at he
  have hy := (tendsto_const_nhds (x:=C)).add (hb.norm.div_const ‖sinh η‖)
  rw [norm_zero,zero_div,add_zero] at hy
  rw [sq]
  apply le_of_tendsto_of_tendsto (hq.norm.mul_const ‖q η u w 0‖) hy
  refine Eventually.of_forall fun k => ?_
  have hk : (1:ℝ) ≤ d k := by exact_mod_cast hd k
  have hj := lower hi hu hr (d k)
  have hg : ‖total η u (d k)*(q η u w (d k)*q η u w 0)‖ ≤
      ‖rhs η u w (d k)‖ + ‖b k‖ := by
    rw [show total η u (d k)*(q η u w (d k)*q η u w 0) =
        rhs η u w (d k) - b k by unfold rhs b;ring]
    exact norm_sub_le _ _
  rw [norm_mul,norm_mul] at hg
  apply le_of_mul_le_mul_left _ (show 0 < (d k:ℝ)*‖sinh η‖ by positivity)
  refine (mul_le_mul_of_nonneg_right hj (by positivity)).trans (hg.trans ?_)
  rw [mul_add]
  apply add_le_add (h _ (hd k))
  rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
  exact le_mul_of_one_le_left (norm_nonneg _) hk

end XXZ.Paper93B.HQ
