import AFLBoundary

/-! The corresponding periodic choice uses the twist as its varying
parameter. Its order already agrees with Lemma 2.1. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame.AFL
open Complex Filter Matrix
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion
open Selection (Frame Values Coeff normalize Nonresonant)
open scoped Topology Real
set_option maxHeartbeats 1200000

variable {L M p s : ℕ} {t b d : ℝ} {V : Frame L M} {f : Values L M} {q : Coeff L M}

open Inhomogeneous (JointBasis)

theorem joint_periodic (hf : Selection.Fixed true L M t b d V f q)
    (ha : Achieved true t b d V q) (hu : ∀ i, ‖q i‖ = 1) :
    JointBasis true (noDup true L) (memOrder true L) 1 0 t b d V f q := by
  have he : Inhomogeneous.shifts (0 : Fin L → ℝ) = 0 := by ext; simp [Inhomogeneous.shifts]
  have ha' : Attain true (noDup true L) (memOrder true L) 1 t b d V q := ha
  unfold JointBasis
  rw [he]
  exact ⟨hom_one.mpr hf,hu,ha'.sequence⟩

theorem resonant_periodic (hL : 0 < L) (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ) * t = p * π) (h₁ : 0 < t) (h₂ : t < π)
    (hr : ¬ Nonresonant true L p s t b 0) :
    ∃ S : Selection.Selected true L M p s t b 0,
      Achieved true t b 0 S.B S.q ∧
      JointBasis true (noDup true L) (memOrder true L) 1 0 t b 0 S.B S.τ S.q ∧
      ∃ (D : ℕ → ℝ) (B : ℕ → Frame L M) (w : ℕ → Values L M) (c : ℕ → Coeff L M),
        Tendsto D atTop (𝓝[≠] b) ∧
        (∀ n, Nonresonant true L p s t (D n) 0 ∧
          Selection.AtAngle true L M t (D n) 0 (B n) (w n) (c n) ∧
          JointBasis true (noDup true L) (memOrder true L) 1 0 t (D n) 0 (B n) (w n)
            (fun i => normalize (c n i))) ∧
        (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (S.B i))) ∧
        ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (S.q i)) := by
  obtain ⟨S,ha,hu,D,B,w,c,hD,h,hv,hq⟩ :=
    regular_sequence hL hM hs hp ht (plane_nonzero h₁ h₂) hr
  refine ⟨S,ha,joint_periodic S.joint ha hu,D,B,w,c,hD,fun n => ⟨(h n).1,(h n).2.1,?_⟩,hv,hq⟩
  have hf := (h n).2.1.fixed
  have hc (i) : c n i ≠ 0 := by
    intro hz
    apply (hf i).2.1
    funext u
    simp [Q.Equation.eval,hz]
  have ha' : Achieved true t (D n) 0 (B n) (fun i => normalize (c n i)) :=
    PaperAttain.rescale (h n).2.2 (fun i => (‖c n i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i))))
  have hu' (i) := Selection.normalized_solution (hf i).2
  exact joint_periodic (fun i => ⟨(hf i).1,(hu' i).1⟩) ha' (fun i => (hu' i).2)

#print axioms joint_periodic
#print axioms resonant_periodic
end XXZ.Annals55.BetheFrame.AFL
end
