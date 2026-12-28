import StringsIX.BraamsDisc
import Mathlib.Tactic.FieldSimp

/-! §6.1. Strict comparison at a tie. The symmetric difference at the
interface records the jump of the normal derivative. Harnack on a single
tangent disc already rules out vanishing, without an external Hopf lemma. -/
noncomputable section
namespace XXZ.StringsIX.Tie
open Metric Filter InnerProductSpace
open scoped Topology
variable {R t J : ℝ} {z : ℂ} {B : ℂ → ℝ}

def step (z : ℂ) (t : ℝ) := z + (t:ℂ) * Complex.I

theorem height (ht : 0 < t) (ht' : t < R) :
    ‖step z t - step z R‖ = R - t := by
  rw [step,step, add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub,
    norm_mul,Complex.norm_I,mul_one,Complex.norm_real, Real.norm_eq_abs,
    abs_of_neg (sub_neg.mpr ht')]
  ring

theorem boundary_lower (hR : 0 < R)
    (hu : HarmonicContOnCl B (ball (step z R) R))
    (hb : ∀ x ∈ sphere (step z R) R, 0 ≤ B x) (hp : 0 < B (step z R))
    (ht : 0 < t) (ht' : t < R) :
    B (step z R) / (2*R) ≤ B (step z t) / t := by
  have hx : step z t ∈ ball (step z R) R := by
    rw [mem_ball_iff_norm,height ht ht']
    linarith
  have h := Braams.harnack_lower hR hu hb hx
  rw [height ht ht',sub_sub_cancel] at h
  apply (le_div_iff₀ ht).mpr
  refine le_trans ?_ h
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,mul_comm (B _)]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)

def Jump (B : ℂ → ℝ) (z : ℂ) (J : ℝ) : Prop :=
  Tendsto (fun t : ℝ => (B (step z t)+B (step z (-t))-2*B z)/t) (𝓝[>] 0) (𝓝 J)

theorem positive (hR : 0 < R)
    (hu : HarmonicContOnCl B (ball (step z R) R))
    (hb : ∀ x ∈ sphere (step z R) R, 0 ≤ B x) (hp : 0 < B (step z R))
    (hm : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ B (step z (-t)))
    (hj : Jump B z J) (hn : J ≤ 0) : 0 < B z := by
  have hk : z ∈ sphere (step z R) R := by
    rw [mem_sphere_iff_norm,step,sub_add_cancel_left,norm_neg,norm_mul,Complex.norm_I,
      mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  by_contra! h
  have he := le_antisymm h (hb _ hk)
  have hh : B (step z R) / (2*R) ≤ J := by
    apply ge_of_tendsto hj
    filter_upwards [hm,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds hR)] with t h₁ ht ht'
    have ht₀ : 0 < t := ht
    rw [he,mul_zero,sub_zero]
    exact (boundary_lower hR hu hb hp ht₀ ht').trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right h₁) ht₀.le)
  exact (not_le_of_gt (show 0 < B (step z R)/(2*R) by positivity)) (hh.trans hn)

#print axioms boundary_lower
#print axioms positive
end XXZ.StringsIX.Tie
end
