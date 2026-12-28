import AFLJoint

/-! Proposition 2.3 (ii). Keep the same sequence of nonresonant parameters
for the whole sector. Retain the regular approximation at every perturbed
parameter, and again at its common limit. -/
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
variable {per : Bool}

/-- Keep the witnesses in the compactness proof of ProofSelectedBoundary.
The varying field in Selection order is the twist or g₋. -/
theorem regular_sequence (hL : 0 < L) (hM : M ≤ L) (hs : 1 < s)
    (hp : p.Coprime s) (ht : (s:ℝ) * t = p * π) (hn : sinh (I*t) ≠ 0)
    (hr : ¬ Nonresonant per L p s t d b) :
    ∃ S : Selection.Selected per L M p s t d b,
      Achieved per t d b S.B S.q ∧ (∀ i, ‖S.q i‖ = 1) ∧
      ∃ (D : ℕ → ℝ) (B : ℕ → Frame L M) (w : ℕ → Values L M) (c : ℕ → Coeff L M),
        Tendsto D atTop (𝓝[≠] d) ∧
        (∀ n, Nonresonant per L p s t (D n) b ∧
          Selection.AtAngle per L M t (D n) b (B n) (w n) (c n) ∧
          Achieved per t (D n) b (B n) (c n)) ∧
        (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (S.B i))) ∧
        ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (S.q i)) := by
  obtain ⟨D,hd,htd⟩ := Selection.sequence_of_eventually
    (Selection.near_nonresonant hn (by omega : 0 < s) per L p d b)
  choose B w c hw ha using fun n =>
    angle_regular hM hs hp (angle_from_real hs ht) hn (hd n).1
  have hc (n i) : c n i ≠ 0 := by
    intro hz
    apply (((hw n).fixed i).2).1
    funext u
    simp [Q.Equation.eval,hz]
  have hu (n : ℕ) : Achieved per t (D n) b (B n) (fun i => normalize (c n i)) :=
    PaperAttain.rescale (ha n) (fun i => (‖c n i‖:ℂ)⁻¹)
      (fun i => inv_ne_zero (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hc n i))))
  obtain ⟨σ,V,q,hσ,hv,hq⟩ :=
    RegularLimit.compact (fun n i => B n i) c (fun n => (B n).orthonormal) hc
  have hD := htd.comp hσ.tendsto_atTop
  have hh : Selection.BoundaryLimit per L M t d b
      (fun r => Nonresonant per L p s t r b ∧ r ≠ d) V q :=
    ⟨D ∘ σ,B ∘ σ,w ∘ σ,c ∘ σ,hD,fun n => hd (σ n),fun n => hw (σ n),hv,fun i => (hq i).1⟩
  have hf := hh.fixed hn
  have hpres : Selection.Prescribed per L M p s t d b V (Selection.valueAt per t d b V) q :=
    ⟨fun h => (hr h).elim,fun _ => ⟨hh,rfl⟩⟩
  choose μ hm hpot using hf.empirical hL
  refine ⟨⟨V,_,q,μ,hpres,hf,hm,hpot⟩,?_,fun i => (hq i).2,D ∘ σ,B ∘ σ,w ∘ σ,c ∘ σ,
    tendsto_nhdsWithin_iff.mpr ⟨hD,Eventually.of_forall fun n => (hd (σ n)).2⟩,
    fun n => ⟨(hd (σ n)).1,hw (σ n),ha (σ n)⟩,hv,fun i => (hq i).1⟩
  exact PaperAttain.limit (T:=fun _ => t) (B:=D ∘ σ) (D:=fun _ => b)
    (F:=B ∘ σ) (Q:=fun n i => normalize (c (σ n) i))
    (fun n => hu (σ n)) tendsto_const_nhds hD tendsto_const_nhds hv (fun i => (hq i).1)

/-- Actual descending chain with fixed g₊ = b and varying g₋ = D n.
The perturbation sequence and all projective limits are common to the sector. -/
theorem resonant_open (hL : 0 < L) (hM : M ≤ L) (hs : 1 < s) (hp : p.Coprime s)
    (ht : (s:ℝ) * t = p * π) (h₁ : 0 < t) (h₂ : t < π)
    (hr : ¬ Nonresonant false L p s t b d) :
    ∃ S : Selection.Selected false L M p s t d b,
      Achieved false t d b S.B S.q ∧
      JointBasis false (noDup true L) (memOrder true L) 1 0 t b d S.B (crossed t S.τ) S.q ∧
      ∃ (D : ℕ → ℝ) (B : ℕ → Frame L M) (w : ℕ → Values L M) (c : ℕ → Coeff L M),
        Tendsto D atTop (𝓝[≠] d) ∧
        (∀ n, Nonresonant false L p s t b (D n) ∧
          AtAngle t b (D n) (B n) (w n) (c n) ∧
          JointBasis false (noDup true L) (memOrder true L) 1 0 t b (D n) (B n) (w n)
            (fun i => normalize (c n i))) ∧
        (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (S.B i))) ∧
        ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (S.q i)) := by
  have hn := plane_nonzero h₁ h₂
  obtain ⟨S,ha,hu,D,B,w,c,hD,h,hv,hq⟩ :=
    regular_sequence hL hM hs hp ht hn (mt (nonresonant_swap L p s t d b).mp hr)
  exact ⟨S,ha,joint_basis S.joint ha hu,D,B,fun n => crossed t (w n),c,hD,
    fun n => ⟨(nonresonant_swap L p s t (D n) b).mp (h n).1,
      regular_at_angle hn (h n).2.1 (h n).2.2⟩,hv,hq⟩

#print axioms regular_sequence
#print axioms resonant_open
end XXZ.Annals55.BetheFrame.AFL
end
