import XXZ.Paper93BHQWeights
import XXZ.Paper93BHQSpin
import XXZ.Paper93BGBRoots

/-! The two passes cost (2n)^(4n) times an absolute constant.
The transfer has a scalar prefactor bounded by 8. -/
noncomputable section
open Complex Matrix Polynomial
namespace XXZ.Paper93B.HQ
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Site.Fusion
variable {n : ℕ} {η u : ℂ} {w : Index n → ℂ} {v : Word n → ℂ} {P : Formula n}

def bound (n : ℕ) : ℝ := 4*Real.exp 4*((4*(n:ℝ))^2/4)^n

theorem cost (hn : 1 ≤ n) :
    16*((2*(n:ℝ)+1+1)^(2*n)*
      ((1+1/(n:ℝ))^(2+2*n)*(2*(n:ℝ)+1+1)^(2*n))) ≤ (bound n)^2 := by
  have hp : 0 < (n:ℝ) := by positivity
  let k := 1+1/(n:ℝ)
  have hk : 1 ≤ k := by unfold k;linarith [one_div_pos.mpr hp]
  have hk' : 0 ≤ k := zero_le_one.trans hk
  have h (j : ℕ) : k^(j*n) ≤ Real.exp j := by
    have he : k ≤ Real.exp (1/(n:ℝ)) := by
      unfold k
      rw [add_comm]
      exact Real.add_one_le_exp _
    refine (pow_le_pow_left₀ hk' he _).trans_eq ?_
    rw [←Real.exp_nat_mul,Nat.cast_mul,mul_assoc,mul_one_div_cancel hp.ne',mul_one]
  have ha : k^(2+2*n) ≤ Real.exp 4 := by
    simpa using (pow_le_pow_right₀ hk (show 2+2*n ≤ 4*n by omega)).trans (h 4)
  have hb : (2*(n:ℝ)+1+1)^(2*n) ≤ Real.exp 2*((4*(n:ℝ))^2/4)^n := by
    have he : 2*(n:ℝ)+1+1 = k*(2*n) := by unfold k; field_simp; ring
    rw [he,mul_pow,pow_mul (2*(n:ℝ)),show (2*(n:ℝ))^2=(4*n)^2/4 by ring]
    exact mul_le_mul_of_nonneg_right (by simpa using h 2) (by positivity)
  change 16*(_*(k^(2+2*n)*_)) ≤ _
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hb (mul_le_mul ha hb (by positivity)
    (by positivity)) (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq ?_
  unfold bound
  rw [show Real.exp 4 = Real.exp 2 * Real.exp 2 by rw [←Real.exp_add];norm_num]
  ring

theorem finite_bound (hn : 1 ≤ n) (hi : η.re = 0) (hu : ‖exp u‖ = 4*n)
    (v : Word n → ℂ) (M : ℕ) :
    ‖((2*sinh η) • transfer n M η u) *ᵥ v‖ ≤
      ((M+1:ℝ)*‖sinh η‖*(bound n)^2)*‖v‖ := by
  have hr : 4 ≤ 4*(n:ℝ) := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hd (j : ℕ) : ‖sinh (u+j*η)‖ ≤ 2*(n:ℝ)+1 := by
    linarith [(hyper (shifted hi hu j) hr).2.2]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  have ha := aux_action hi (by positivity : 0 ≤ 2*(n:ℝ)+1) hd (ratios hn hi hu M) v s
  rw [Step61.Site.Fusion.transfer,smul_mulVec,smul_mulVec,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
    smul_eq_mul,norm_mul,norm_mul,norm_mul,norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul (head hi hu hr M) ha (norm_nonneg _)
    (by norm_num)) (by positivity)).trans ?_
  calc
    _ = (M+1:ℝ)*‖sinh η‖*
        (16*((2*(n:ℝ)+1+1)^(2*n)*((1+1/(n:ℝ))^(2+2*n)*(2*(n:ℝ)+1+1)^(2*n))))*‖v‖ := by ring
    _ ≤ _ := by gcongr;exact cost hn

theorem spectral (hn : 1 ≤ n) (hP : UnscaledRead P) (he : Eligible P η 0)
    (hi : η.re = 0) (hv : v ≠ 0) (hw : ∀ j, recovered P (η,0) j *ᵥ v = w j • v)
    (hu : ‖exp u‖ = 4*n) : ‖q η u w 0‖ ≤ bound n := by
  have hr : 4 ≤ 4*(n:ℝ) := by linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
  have hp : 0 < u.re := by
    apply Real.exp_lt_exp.mp
    rw [Real.exp_zero,←norm_exp,hu]
    linarith
  refine le_of_sq_le_sq (returned hi he.1 hu hr ?_) (by unfold bound;positivity)
  intro j hj
  cases j with
  | zero => omega
  | succ M =>
    have hh := finite_bound hn hi hu v M
    rw [←products_offAxis hP he hi hp.ne' M,products_action hw,norm_smul] at hh
    rw [Nat.cast_succ]
    exact le_of_mul_le_mul_right hh (norm_pos_iff.mpr hv)

theorem regular_circle (hn : 1 ≤ n) (hP : UnscaledRead P) (he : Eligible P η 0)
    (hi : η.re = 0) (hv : v ≠ 0) (hw : ∀ j, recovered P (η,0) j *ᵥ v = w j • v)
    {z : ℂ} (hz : ‖z‖=(4*(n:ℝ))^2) :
    ‖(Q n w).eval (Step65.Orbits.Annulus.x z)‖ ≤ bound n := by
  let a := log z/2 + η/2
  have hz' : z ≠ 0 := norm_pos_iff.mp (hz.trans_gt (by positivity))
  have ha : start η a = z := by
    rw [start,show 2*(a-η/2)=log z by unfold a;ring,exp_log hz']
  have hu : ‖exp a‖ = 4*n := by
    have hh : ‖exp a‖^2 = (4*(n:ℝ))^2 := by
      rw [←hz,←ha,start,norm_exp,norm_exp,two_mul,sq]
      conv_rhs => rw [add_re,sub_re,div_ofNat_re,hi,zero_div,sub_zero,Real.exp_add]
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hh
  have hh := spectral hn hP he hi hv hw hu
  rw [q,xi_circle,ha,pow_zero,mul_one] at hh
  exact hh

theorem regular_root (hn : 1 ≤ n) (hP : UnscaledRead P) (he : Eligible P η 0)
    (hi : η.re = 0) (hv : v ≠ 0) (hw : ∀ j, recovered P (η,0) j *ᵥ v = w j • v)
    {r : ℂ} (hr : (Q n w).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 :=
  GB.quadratic_root (Q_leading n w).1 hn (Q_leading n w).2 (by positivity)
    (fun _ hz => regular_circle hn hP he hi hv hw hz) hr

end XXZ.Paper93B.HQ
