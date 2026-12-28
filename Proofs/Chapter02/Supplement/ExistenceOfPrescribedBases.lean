import AFLPeriodic
import Bridge.Rational

/-! Assemble the very same choices as frames at every length and in
every sector. Use the convention of Bridge.Rational.PresetAt for the
fields and return the actual descending chain for Lemma 2.1. -/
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
open XXZ.StringsIX.Resonance.Opp.General (Frames)
open TBA.Bridge.Rational (PresetAt)

/-- The label a is the varying parameter. For open ends the actual
descending chain has g₊ = g and g₋ = a. For periodic ends a is the twist. -/
theorem attained_frames (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ) * t = p * π) (h₁ : 0 < t) (h₂ : t < π) (per : Bool) (a g : ℝ) :
    ∃ G : Frames per t a g, PresetAt p s G ∧
      ∀ L (k : Fin (L+1)), Achieved per t a g (G.V L k) (G.Q L k) ∧
        JointBasis per (noDup true L) (memOrder true L) 1 0 t
          (if per then a else g) (if per then g else a)
          (G.V L k) (if per then G.F L k else crossed t (G.F L k))
          (fun i => normalize (G.Q L k i)) := by
  have hn := plane_nonzero h₁ h₂
  have hh (L : ℕ) (k : Fin (L+1)) :
      ∃ V f q, Selection.Prescribed per L k p s t a g V f q ∧ Achieved per t a g V q :=
    prescribed_attain hn (by omega : 0 < s) a
      (fun _ hr => angle_regular (by omega : k.val ≤ L) hs hp (angle_from_real hs ht) hn hr)
  choose V F Q h ha using hh
  have hf (L : ℕ) (k : Fin (L+1)) := (h L k).fixed hn
  refine ⟨⟨V,F,Q,hf⟩,h,fun L k => ⟨ha L k,?_⟩⟩
  have hc (i) : Q L k i ≠ 0 := by
    intro hz
    apply (hf L k i).2.1
    funext u
    simp [AnnalsGibbs.Q.Equation.eval,hz]
  have ha' : Achieved per t a g (V L k) (fun i => normalize (Q L k i)) :=
    PaperAttain.rescale (ha L k) (fun i => (‖Q L k i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i))))
  have hu (i) := Selection.normalized_solution (hf L k i).2
  have hj : Selection.Fixed per L k t a g (V L k) (F L k) (fun i => normalize (Q L k i)) :=
    fun i => ⟨(hf L k i).1,(hu i).1⟩
  cases per
  · exact joint_basis hj ha' (fun i => (hu i).2)
  · exact joint_periodic hj ha' (fun i => (hu i).2)

#print axioms attained_frames
end XXZ.Annals55.BetheFrame.AFL
end
