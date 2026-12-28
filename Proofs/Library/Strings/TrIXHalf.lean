import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}

open Bornology

def barrier (s : ℝ) (z : ℂ) := z*z - 2*s*I*z

theorem half_estimate (hd : 0 ≤ d) (hf : Differentiable ℂ f)
    (h1 : ∀ z, ‖z‖ ≤ 1 → ‖f z‖ ≤ Real.exp d)
    (h0 : ∀ x : ℝ, |x| ≤ 1 → ‖f x‖ ≤ Real.exp (-3*d))
    (ht : ‖t‖ ≤ 1/16) : ‖f t‖ ≤ Real.exp (-2*d) := by
  obtain ⟨s,hs,hs'⟩ : ∃ s : ℝ, |s| = 1 ∧ 0 ≤ s*t.im := by
    rcases le_total 0 t.im with h|h
    · exact ⟨1,by norm_num,by simpa using h⟩
    · exact ⟨-1,by norm_num,by simpa using h⟩
  let U := {z : ℂ | ‖z‖ ≤ 1 ∧ 0 ≤ s*z.im}
  have hc : IsClosed U := (isClosed_le continuous_norm continuous_const).inter
    (isClosed_le continuous_const (continuous_const.mul continuous_im))
  have hb : IsBounded U := isBounded_closedBall.subset
    (show U ⊆ closedBall 0 1 from fun z hz => by simpa using hz.1)
  have he (z : ℂ) : (barrier s z).re = ‖z‖^2 - 2*z.im^2 + 2*(s*z.im) := by
    simp only [barrier,sub_re,mul_re,mul_im,ofReal_re,ofReal_im,I_re,I_im,
      re_ofNat,im_ofNat]
    linarith [sq_norm_sub_sq_re z]
  let F := fun z => f z * Complex.exp (↑(-4*d)*barrier s z)
  have hF : Differentiable ℂ F :=
    hf.mul ((differentiable_const _).mul ((differentiable_id.mul differentiable_id).sub
      ((differentiable_const _).mul differentiable_id))).cexp
  have hN (z : ℂ) : ‖F z‖ = ‖f z‖ * Real.exp ((-4*d)*(barrier s z).re) := by
    simp [F,Complex.norm_exp]
  have hfront (z : ℂ) (hz : z ∈ frontier U) : ‖F z‖ ≤ Real.exp (-3*d) := by
    obtain ⟨hz1,hz2⟩ : ‖z‖ ≤ 1 ∧ 0 ≤ s*z.im := by
      change z ∈ U
      exact hc.closure_eq ▸ (show z ∈ closure U from frontier_subset_closure hz)
    rw [hN]
    by_cases hz0 : z.im = 0
    · have ez : (z.re:ℂ) = z := by apply Complex.ext <;> simp [hz0]
      have hj := h0 z.re ((abs_re_le_norm _).trans hz1)
      rw [ez] at hj
      exact (mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by rw [he,hz0]; nlinarith)))).trans hj
    have hpos : 0 < s*z.im := lt_of_le_of_ne hz2 (Ne.symm
      (mul_ne_zero (by intro e;rw [e,abs_zero] at hs;norm_num at hs) hz0))
    have hp : ‖z‖ = 1 := by
      by_contra h
      have ho : IsOpen {z : ℂ | ‖z‖ < 1 ∧ 0 < s*z.im} :=
        (isOpen_lt (continuous_norm (E:=ℂ)) (continuous_const (y:=(1:ℝ)))).inter
          (isOpen_lt (continuous_const (y:=(0:ℝ))) ((continuous_const (y:=s)).mul continuous_im))
      exact hz.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
        (ho.mem_nhds (show ‖z‖ < 1 ∧ 0 < s*z.im from ⟨lt_of_le_of_ne hz1 h,hpos⟩))
          (fun _ w => ⟨w.1.le,w.2.le⟩)))
    have hsz : s*z.im = |z.im| := by rw [← abs_of_pos hpos,abs_mul,hs,one_mul]
    have hi := (abs_im_le_norm z).trans hz1
    have hbar : 1 ≤ (barrier s z).re := by
      rw [he,hp,hsz]
      nlinarith [sq_abs z.im,abs_nonneg z.im]
    refine (mul_le_mul_of_nonneg_right (h1 z hz1) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith
  have hh := Complex.norm_le_of_forall_mem_frontier_norm_le hb (hF.diffContOnCl)
    hfront (subset_closure (show t ∈ U from ⟨by linarith,hs'⟩))
  rw [hN] at hh
  have hu : (barrier s t).re ≤ 1/4 := by
    have h₁ := le_abs_self (s*t.im)
    rw [abs_mul,hs,one_mul] at h₁
    rw [he]
    nlinarith [(abs_im_le_norm t).trans ht,norm_nonneg t,sq_nonneg t.im]
  refine (le_div_iff₀ (Real.exp_pos _)).mpr hh |>.trans ?_
  rw [← Real.exp_sub,Real.exp_le_exp]
  nlinarith

#print axioms half_estimate
end XXZ.StringsIX.TraceLimit
end
