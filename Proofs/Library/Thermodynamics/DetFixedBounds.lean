import XXZ.PhaseFourDetFixedRapid

/-! Step63_orbit (3). Descend the top coefficients one at a time, losing
only a power of n per coefficient. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node.Fine
open Bethe Step33 Step37
variable {n j : ℕ} {z r : ℂ}

theorem power (hn : 0 < n) (hz : |z.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n)
    (hj : j ≤ 2*(2*n)) : ‖a z r ^ j‖ ≤ 3 := by
  rw [norm_pow]
  apply (pow_le_pow_left₀ (norm_nonneg _) (ah hn hz hr).1 j).trans
  rw [←Real.exp_nat_mul,←mul_assoc]
  apply exp_small hn
  have h : (j:ℝ) ≤ 2*(2*n:ℝ) := by exact_mod_cast hj
  linarith

theorem factor {u : ℂ} (hn : 0 < n) (hz : |z.re| ≤ 2*radius n)
    (hu : |u.re| ≤ 2*radius n) (hr : ‖r‖ ≤ radius n) :
    ‖a z r*h u r*a z r^(2*(2*n))‖ ≤ 27 := by
  have hp : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have he := exp_small hn (c:=3) (by linarith)
  rw [norm_mul,norm_mul]
  exact (mul_le_mul (mul_le_mul ((ah hn hz hr).1.trans he)
    ((ah hn hu hr).2.trans he) (norm_nonneg _) (by norm_num))
    (power hn hz hr le_rfl) (norm_nonneg _) (by norm_num)).trans (by norm_num)

theorem inverse_phase (hn : 0 < n) (hz : |z.re| ≤ radius n) (hj : j < n) :
    1 ≤ ‖exp z * (exp z ^ n)^2 * exp z^j‖*3 := by
  have hh : ‖(exp z * (exp z ^ n)^2 * exp z^j)⁻¹‖ ≤ 3 := by
    rw [mul_inv,mul_inv,←inv_pow,←inv_pow,←inv_pow,←exp_neg,norm_mul,norm_mul,norm_pow,
      norm_pow,norm_pow,←pow_mul,←pow_succ',←pow_add,norm_exp,neg_re,←Real.exp_nat_mul]
    apply (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hz)
      (Nat.cast_nonneg _))).trans
    apply exp_small hn
    exact_mod_cast (by omega : n*2+1+j ≤ 100*n)
  rw [norm_inv,inv_eq_one_div,div_le_iff₀ (norm_pos_iff.mpr (by simp [Complex.exp_ne_zero]))] at hh
  rwa [mul_comm]

theorem weighted {K : ℝ} {v : ℂ} {U : FcMat n}
    (hv : ‖v‖ ≤ 3) (hu : ‖U‖ ≤ K) : ‖v • U‖ ≤ 3*K := by
  rw [norm_smul]
  exact mul_le_mul hv hu (norm_nonneg _) (by norm_num)

theorem step {K : ℝ} {U : ℕ → FcMat n} (hn : 0 < n) (hz : |z.re| ≤ radius n)
    (hj : j < n) (hr : ‖r‖=radius n) (hf : ‖Qop z r U (j+1)‖ ≤ K)
    (hu : ‖U (j+1)‖ ≤ K) :
    ‖Qop z r U j‖ ≤ 250*(100*n^2 : ℝ)^2*K := by
  have hp := radius_pos hn
  have hs := radius_small hn
  have hm : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : |(0:ℂ).re| ≤ 2*radius n := by simp; positivity
  have hz' : |z.re| ≤ 2*radius n := by linarith
  have hb : ‖b z r‖ ≤ 3 := by
    apply (ah hn hz' (r:=r^2/2) ?_).1.trans (exp_small hn (by linarith))
    rw [norm_div,norm_pow,hr]
    norm_num
    nlinarith
  have h₂ : |(z/2).re| ≤ 2*radius n := by simp [abs_div];linarith
  have h₃ : |(-(z/2)).re| ≤ 2*radius n := by simpa using h₂
  have h₄ : |(3*z/2).re| ≤ 2*radius n := by simp [abs_div,abs_mul];linarith
  have ha := weighted hb ((Matrix.linfty_opNorm_mul _ _).trans
    (mul_le_mul (transfer hn hz' hr.le) (weighted (power hn h₂ hr.le
      (show 2*(j+1) ≤ 2*(2*n) by omega)) hu) (norm_nonneg _) (by norm_num)))
  have scaled {v : ℂ} (hv : ‖v‖ ≤ 27) {w : ℂ} (hw : ‖w‖ ≤ 3) :
      ‖v • w • U (j+1)‖ ≤ 27*(3*K) := by
    rw [norm_smul]
    exact mul_le_mul hv (weighted hw hu) (norm_nonneg _) (by norm_num)
  have hc := scaled (factor hn hz' h₀ hr.le) (power hn h₃ hr.le
    (show 2*(j+1) ≤ 2*(2*n) by omega))
  have hd := scaled (factor hn h₀ hz' hr.le) (power hn h₄ hr.le
    (show 2*(j+1) ≤ 2*(2*n) by omega))
  have he := (norm_sub_le _ _).trans (add_le_add hf
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hc)) hd)))
  have he' : ‖r^2 • Qop z r U j‖ ≤ 250*K := by
    apply le_trans _ (show K+(3*(6*(3*K))+27*(3*K)+27*(3*K)) ≤ 250*K by
      linarith [(norm_nonneg _).trans hu])
    convert he using 1
    congr 1
    simp only [Qop,L,Matrix.mul_add,Matrix.mul_smul]
    module
  rw [norm_smul,norm_pow,hr,radius,div_pow,one_pow,one_div,inv_mul_le_iff₀
    (by positivity)] at he'
  exact he'.trans_eq (by ring)

end XXZ.Step61.Site.Node.Fine

end

noncomputable section
open Complex Matrix Filter Finset Metric Bornology
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Node.Fine
open Step33 Step37 Step60.Fusion Orbit Chart
variable {n d m j : ℕ} {P : Formula n} {z : ℂ}

def base (n : ℕ) : ℝ := 1000*(100*n^2 : ℝ)^4

theorem descend (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (hz : ‖z-angle d m‖ = radius n) (hr : UnscaledRead P) (he : Eligible P z 0)
    (j : ℕ) (hj : j ≤ n) : ‖first P z j‖ ≤ base n ^ (n-j) := by
  have hn' : 0 < n := by omega
  have hp := radius_pos hn'
  have hv : |z.re| ≤ radius n := by
    simpa only [sub_re,angle_re,sub_zero,hz] using abs_re_le_norm (z-angle d m)
  let U := first P z
  let F := fun j r => Qop z r U j
  let E j := base n ^ (n-j)
  have hs (i : ℕ) (hi : i ≤ n) :
      ‖U i‖ ≤ E i ∧ ∀ r : ℂ, ‖r‖=radius n → ‖F i r‖ ≤ E i := by
    induction hi using Nat.decreasingInduction with
    | self =>
      simp only [E,U,first_top,F,Qop_full hr he,Nat.sub_self,pow_zero,norm_zero]
      have ht : Nonempty (Word n) := Fintype.card_pos_iff.mp
        (show 0 < Fintype.card (Word n) by rw [sector_card];exact Nat.choose_pos (by omega))
      exact ⟨by simp,fun _ _ => by norm_num⟩
    | of_succ i hi ih =>
      let K := 250*(100*n^2 : ℝ)^2*E (i+1)
      have hF : ∀ r : ℂ, ‖r‖=radius n → ‖F i r‖ ≤ K :=
        fun r h => step hn' hv hi h (ih.2 r h) ih.1
      have hK : 0 ≤ K := by unfold K E base; positivity
      have hE : E i=3*(100*n^2 : ℝ)^2*K + 250*(100*n^2 : ℝ)^4*E (i+1) := by
        unfold K E
        rw [show n-i=n-(i+1)+1 by omega,pow_succ]
        unfold base
        ring
      have hK' : 3*(100*n^2 : ℝ)^2*K ≤ E i := by
        rw [hE]
        unfold E base
        exact le_add_of_nonneg_right (by positivity)
      refine ⟨?_,fun r h => (hF r h).trans (le_trans ?_ hK')⟩
      · have h₀ : ‖F i 0‖ ≤ K := by
          have hD : Differentiable ℂ (F i) := fun r => mat_diff fun a b => Qop_diff z U i a b r
          refine norm_le_of_forall_mem_frontier_norm_le isBounded_ball
            hD.diffContOnCl ?_ (subset_closure (mem_ball_self hp))
          intro r h
          exact hF r (mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere h))
        unfold F U at h₀
        rw [Qop_pivot hr he i hi,norm_smul,norm_mul,norm_neg,norm_pow] at h₀
        have hg : 1 ≤ ‖2*sinh ((n-i:ℕ)*z)‖*(100*n^2:ℝ) := by
          have hh := gap hm hn hd hz.le (n-i) (by omega) (by omega)
          rw [hz,radius] at hh
          rw [norm_mul,norm_ofNat,←div_le_iff₀ (by positivity)]
          linarith
        have hh := mul_le_mul (inverse_phase hn' hv hi)
          (pow_le_pow_left₀ (by norm_num) hg 2) (by positivity) (by positivity)
        rw [one_mul,one_pow] at hh
        apply le_trans _ hK'
        apply (le_mul_of_one_le_left (norm_nonneg _) hh).trans
        apply le_trans _ (mul_le_mul_of_nonneg_left h₀
          (by positivity : 0 ≤ 3*(100*n^2:ℝ)^2))
        unfold U
        exact le_of_eq (by ring)
      · have hh : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
        have : (1:ℝ) ≤ 100*n^2 := by nlinarith
        exact le_mul_of_one_le_left hK (by nlinarith)
  exact (hs j hj).1

end XXZ.Step61.Site.Node.Fine
