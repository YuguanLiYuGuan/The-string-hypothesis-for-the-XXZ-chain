import AnnalsGibbs.GibbsChain

/-! Imaginary-time evolution with omitted distant interactions. We use
the norm comparison in Mathlib/Analysis/Calculus/MeanValue (v4.36, Apache 2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product Set
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1300000
variable {n R : ℕ} {K H : Physical n} {C : ℝ} {S : ℕ → Set (Physical n)}

def tailWeight (R d : ℕ) : ℝ := 2 * (2:ℝ)⁻¹ ^ (R-d)

theorem tailWeight_step {d R : ℕ} (h : d < R) :
    tailWeight R (d+1) = 2 * tailWeight R d := by
  unfold tailWeight
  rw [show R-d = R-(d+1)+1 by omega,pow_succ]
  ring

def TailBound (K H : Physical n) (S : ℕ → Set (Physical n)) (C : ℝ) (R : ℕ) (p : ℝ) : Prop :=
  ∀ d, ∀ V ∈ S d, ∀ u ∈ Icc (0:ℝ) (2:ℝ)⁻¹,
    ‖conjugate K V u - conjugate H V u‖ ≤
      p * tailWeight R d * ‖V‖ * majorant (2*C) d u

variable (hc : 0 ≤ C) (hs : LocalCommutator K C S)
    (ht : ∀ d, ∀ V ∈ S d, ∀ u ∈ Icc (0:ℝ) (2:ℝ)⁻¹,
        ‖conjugate H V u‖ ≤ ‖V‖ * majorant C d u)
    (hag : ∀ d < R, ∀ V ∈ S d, V * K - K * V = V * H - H * V)
include hc hs ht

theorem coarse_tail (d : ℕ) (V : Physical n) (hV : V ∈ S d) (u : ℝ) (hu : u ∈ Icc (0:ℝ) (2:ℝ)⁻¹)
    (b : ℝ) (hb : 2 ≤ b) :
    ‖conjugate K V u - conjugate H V u‖ ≤ b * ‖V‖ * majorant (2*C) d u := by
  have ha := uniform_conjugate hc hs d V hV u hu
  rw [one_mul] at ha
  have hm : majorant C d u ≤ majorant (2*C) d u := by
    have hu0 := hu.1
    have h2 : C ≤ 2*C := by linarith
    unfold majorant
    gcongr
  refine (norm_sub_le _ _).trans ((add_le_add ha (ht d V hV u hu)).trans ?_)
  rw [← two_mul,← mul_assoc]
  have hz : 0 ≤ majorant C d u := (Real.exp_pos _).le
  exact mul_le_mul (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hm hz (mul_nonneg (by linarith) (norm_nonneg _))

include hag

theorem tail_improve {p : ℝ} (hp : 1 ≤ p)
    (he : TailBound K H S C R (p+1)) : TailBound K H S C R p := by
  intro d V hV u hu
  by_cases hd : d < R
  case neg =>
    apply coarse_tail hc hs ht d V hV u hu
    rw [tailWeight, Nat.sub_eq_zero_of_le (le_of_not_gt hd), pow_zero]
    linarith
  have h0 : 0 ≤ tailWeight R d := by unfold tailWeight; positivity
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨A,hA,B,hB,hcmt,h1,h2⟩ := hs d V hV
  have hzero : ‖conjugate K V 0 - conjugate H V 0‖ ≤
      p * tailWeight R d * ‖V‖ * majorant (2*C) d 0 := by
    simp only [conjugate,zero_smul,NormedSpace.exp_zero,sub_self,norm_zero]
    unfold majorant
    positivity
  have der := fun x : ℝ => (conjugate_deriv K V x).sub (conjugate_deriv H V x)
  refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun x _ => (der x).continuousAt.continuousWithinAt)
    (fun x _ => (der x).hasDerivWithinAt) hzero
    (majorant_deriv (2*C) (p * tailWeight R d * ‖V‖) d) ?_ hu
  intro w hw
  have ha := he d A hA w (Ico_subset_Icc_self hw)
  have hb := he (d+1) B hB w (Ico_subset_Icc_self hw)
  rw [majorant_succ,tailWeight_step hd] at hb
  rw [← hag d hd V hV,hcmt]
  have sum : ∀ Z : Physical n, conjugate Z (A+B) w = conjugate Z A w + conjugate Z B w :=
    fun Z => by simp [conjugate,mul_add,add_mul]
  rw [sum,sum,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add ha hb).trans ?_)
  have hm : 0 ≤ majorant (2*C) d w := (Real.exp_pos _).le
  have h4 : p+1 ≤ 4*p := by linarith
  have h2p : p+1 ≤ 2*p := by linarith
  calc
    _ ≤ 4*p*tailWeight R d*(C*d*‖V‖)*majorant (2*C) d w +
        2*p*(2*tailWeight R d)*(C*‖V‖)*(majorant (2*C) d w * Real.exp (2*(2*C)*w)) := by
          gcongr
    _ = _ := by ring

theorem uniform_tail : TailBound K H S C R 1 := by
  obtain ⟨p,hp⟩ := exists_nat_gt ((2:ℝ)^R)
  have start : TailBound K H S C R (p+1) := by
    intro d V hV u hu
    apply coarse_tail hc hs ht d V hV u hu
    have hle : (2:ℝ)^(R-d) ≤ (2:ℝ)^R := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [tailWeight,inv_pow,← mul_assoc,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    linarith
  clear hp
  induction p with
  | zero => simpa using start
  | succ p ih =>
    apply ih
    rw [Nat.cast_succ] at start
    exact tail_improve hc hs ht hag (by simp) start

#print axioms uniform_tail
#print axioms coarse_tail
#print axioms tail_improve
#print axioms tailWeight_step
end XXZ.AnnalsGibbs.Gibbs
end
