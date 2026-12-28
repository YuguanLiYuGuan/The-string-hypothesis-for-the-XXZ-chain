import StringsIX.SelectJoint

/-! A single subsequence suffices for every line of the sector,
both the orthonormal frame and the normalized Baxter polynomials.
This compactness argument is at fixed L. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Metric
variable {per : Bool} {L M : ℕ} {t b d : ℝ}

/-- The predicate on the boundary parameter can encode nonresonance.
The inner selection in the angle is completed at every term. -/
def BoundaryLimit (per : Bool) (L M : ℕ) (t b d : ℝ) (P : ℝ → Prop)
    (V : Frame L M) (q : Coeff L M) : Prop :=
  ∃ (p : ℕ → ℝ) (B : ℕ → Frame L M) (f : ℕ → Values L M) (c : ℕ → Coeff L M),
    Tendsto p atTop (𝓝 b) ∧ (∀ n, P (p n)) ∧
    (∀ n, AtAngle per L M t (p n) d (B n) (f n) (c n)) ∧
    (∀ i, Tendsto (fun n => B n i) atTop (𝓝 (V i))) ∧
    ∀ i, Tendsto (fun n => normalize (c n i)) atTop (𝓝 (q i))

theorem BoundaryLimit.fixed {P : ℝ → Prop} {V : Frame L M} {q : Coeff L M}
    (h : BoundaryLimit per L M t b d P V q) (hn : sinh (I*t) ≠ 0) :
    Fixed per L M t b d V (valueAt per t b d V) q := by
  obtain ⟨p,B,f,c,hp,_,hh,hv,hq⟩ := h
  apply fixed_limit hn (fun n => (hh n).fixed) hp _ hq
  intro i j
  have hcont : Continuous (fun v : EuclideanSpace ℂ (Sector L M) => v j) := by fun_prop
  exact (hcont.tendsto (V i)).comp (hv i)

theorem compact_selection {P : ℝ → Prop} {p : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 b)) (hP : ∀ n, P (p n))
    (h : ∀ n, ∃ B f q, AtAngle per L M t (p n) d B f q) :
    ∃ V q, BoundaryLimit per L M t b d P V q := by
  choose B f c hc using h
  let v : ℕ → Sector L M → EuclideanSpace ℂ (Sector L M) := fun n i => B n i
  let a : ℕ → Coeff L M := fun n i => normalize (c n i)
  have hv (n) : v n ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => ((B n).orthonormal.1 i).le
  have ha (n) : a n ∈ closedBall 0 1 := by
    rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => (normalized_solution ((hc n).fixed i).2).2.le
  obtain ⟨w,_,σ,hσ,hw⟩ := ((isCompact_closedBall (0 : Sector L M →
    EuclideanSpace ℂ (Sector L M)) 1).prod (isCompact_closedBall (0 : Coeff L M) 1)).tendsto_subseq
      (x:=fun n => (v n,a n)) (fun n => ⟨hv n,ha n⟩)
  have hv' (i : Sector L M) : Tendsto (fun n => B (σ n) i) atTop (𝓝 (w.1 i)) :=
    tendsto_pi_nhds.mp hw.fst_nhds i
  have ho : Orthonormal ℂ w.1 := by
    rw [orthonormal_iff_ite]
    intro i j
    refine tendsto_nhds_unique_of_eventuallyEq ((hv' i).inner (𝕜:=ℂ) (hv' j)) tendsto_const_nhds ?_
    exact Eventually.of_forall fun n => orthonormal_iff_ite.mp (B (σ n)).orthonormal i j
  have hs := ho.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm
  refine ⟨OrthonormalBasis.mk ho hs.ge,w.2,p ∘ σ,B ∘ σ,f ∘ σ,c ∘ σ,hp.comp hσ.tendsto_atTop,
    fun n => hP (σ n),fun n => hc (σ n),?_,fun i => tendsto_pi_nhds.mp hw.snd_nhds i⟩
  rw [OrthonormalBasis.coe_mk]
  exact hv'

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.BoundaryLimit.fixed
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.compact_selection
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
