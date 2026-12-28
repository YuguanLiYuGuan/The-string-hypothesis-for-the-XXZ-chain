import AFLOrder

/-! Selection and Lemma 2.1 use the same approximating regular vectors.
The first parameter of Selection is the last open-end parameter of
JointBasis. No crossing of the inhomogeneous approximants is used. -/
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

/-- Convert any attained simultaneous eigenbasis in selection order to the
actual vector and polynomial limit in Lemma 2.1. -/
theorem joint_basis (hf : Selection.Fixed false L M t d b V f q)
    (ha : Achieved false t d b V q) (hu : ∀ i, ‖q i‖ = 1) :
    JointBasis false (noDup true L) (memOrder true L) 1 0 t b d V (crossed t f) q := by
  have he : Inhomogeneous.shifts (0 : Fin L → ℝ) = 0 := by ext; simp [Inhomogeneous.shifts]
  have ha' : Attain false (noDup true L) (memOrder true L) 1 t b d V q := ha
  unfold JointBasis
  rw [he]
  exact ⟨joint_order hf,hu,ha'.sequence⟩

theorem regular_at_angle (hn : sinh (I*t) ≠ 0)
    (h : Selection.AtAngle false L M t d b V f q)
    (ha : Achieved false t d b V q) :
    AtAngle t b d V (crossed t f) q ∧
      JointBasis false (noDup true L) (memOrder true L) 1 0 t b d V (crossed t f)
        (fun i => normalize (q i)) := by
  have hc (i) : q i ≠ 0 := by
    intro hz
    apply ((h.fixed i).2).1
    funext u
    simp [Q.Equation.eval,hz]
  have ha' : Achieved false t d b V (fun i => normalize (q i)) :=
    PaperAttain.rescale ha (fun i => (‖q i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc i))))
  have hu (i) := Selection.normalized_solution (h.fixed i).2
  exact ⟨angle_order hn h,joint_basis (fun i => ⟨(h.fixed i).1,(hu i).1⟩) ha'
    (fun i => (hu i).2)⟩

theorem nonresonant_open (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ) * t = p * π) (h₁ : 0 < t) (h₂ : t < π)
    (hr : Nonresonant false L p s t b d) :
    ∃ (B : Frame L M) (w : Values L M) (c : Coeff L M),
      AtAngle t b d B w c ∧
      JointBasis false (noDup true L) (memOrder true L) 1 0 t b d B w
        (fun i => normalize (c i)) := by
  have hn := plane_nonzero h₁ h₂
  obtain ⟨B,w,c,he,ha⟩ := angle_regular hM hs hp (angle_from_real hs ht) hn
    ((nonresonant_swap L p s t b d).mp hr)
  exact ⟨B,crossed t w,c,regular_at_angle hn he ha⟩

/-- Any attained Selected object at an open resonance already gives a
boundary limit on the actual chain, keeping b fixed and varying d. -/
theorem selected_open (S : Selection.Selected false L M p s t d b)
    (hn : sinh (I*t) ≠ 0) (hr : ¬ Nonresonant false L p s t b d)
    (ha : Achieved false t d b S.B S.q) :
    JointBasis false (noDup true L) (memOrder true L) 1 0 t b d S.B (crossed t S.τ) S.q ∧
    ∃ (D : ℕ → ℝ) (B : ℕ → Frame L M) (w : ℕ → Values L M) (c : ℕ → Coeff L M),
      Tendsto D atTop (𝓝[≠] d) ∧
      (∀ n, Nonresonant false L p s t b (D n) ∧ AtAngle t b (D n) (B n) (w n) (c n)) ∧
      (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (S.B i))) ∧
      ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (S.q i)) := by
  obtain ⟨D,B,f,c,hD,hP,hB,hv,hq⟩ :=
    (S.chosen.2 (mt (nonresonant_swap L p s t d b).mp hr)).1
  have hu (i) : ‖S.q i‖ = 1 := tendsto_nhds_unique_of_eventuallyEq
    (hq i).norm tendsto_const_nhds (Eventually.of_forall fun n =>
      (Selection.normalized_solution ((hB n).fixed i).2).2)
  refine ⟨joint_basis S.joint ha hu,D,B,fun n => crossed t (f n),c,?_,?_,hv,hq⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall fun n => (hP n).2⟩
  · exact fun n => ⟨(nonresonant_swap L p s t (D n) b).mp (hP n).1,angle_order hn (hB n)⟩

#print axioms joint_basis
#print axioms regular_at_angle
#print axioms nonresonant_open
#print axioms selected_open
end XXZ.Annals55.BetheFrame.AFL
end
