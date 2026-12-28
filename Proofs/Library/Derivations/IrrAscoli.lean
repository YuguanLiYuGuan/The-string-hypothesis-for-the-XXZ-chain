import AnnalsGibbs.ClaudeTBAGapB7
import Mathlib.Topology.UniformSpace.Ascoli

/-! Proposition 4.11, Step 1. Compactness for fixed kernels.
The domain ℝ is noncompact. We use the compact-open topology on continuous maps. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

theorem equi_conv {k : ℝ → ℝ} (hk : Den k) (hd : Dom k)
    {F : ℕ → ℝ →ᵇ ℝ} {C : ℝ} (hF : ∀ n, ‖F n‖ ≤ C) :
    Equicontinuous fun n => conv k (F n) := by
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  have hC := (norm_nonneg _).trans (hF 0)
  obtain ⟨K, hK, hd⟩ := hd
  let g : ℝ → ℝ → ℝ := fun z y => |k (x-y) - k (z-y)| * C
  have hg (z : ℝ) : Integrable (g z) :=
    ((hk.int.comp_sub_left x).sub (hk.int.comp_sub_left z)).abs.mul_const _
  have ht : ContinuousAt (fun z => ∫ y, g z y) x := by
    refine continuousAt_of_dominated (F := g)
      (bound := fun y => (k (x-y) + Real.exp (K * (|x| + 1)) * k (0-y)) * C)
      (.of_forall fun z => (hg z).1) ?_
      (((hk.int.comp_sub_left x).add ((hk.int.comp_sub_left 0).const_mul _)).mul_const _)
      (.of_forall fun y => ?_)
    · filter_upwards [Metric.ball_mem_nhds x one_pos] with z hz
      refine .of_forall fun y => ?_
      have hz' : |z| ≤ |x| + 1 := by
        rw [Metric.mem_ball, Real.dist_eq] at hz
        linarith [abs_sub_abs_le_abs_sub z x]
      rw [Real.norm_of_nonneg (show 0 ≤ g z y from mul_nonneg (abs_nonneg _) hC)]
      refine mul_le_mul_of_nonneg_right ((abs_sub _ _).trans ?_) hC
      rw [abs_of_nonneg (hk.nonneg _), abs_of_nonneg (hk.nonneg _), zero_sub]
      refine add_le_add le_rfl ((hd z y).trans ?_)
      have := hk.nonneg (-y)
      gcongr
    · exact (continuous_const.sub (hk.cont.comp (continuous_id.sub continuous_const))).abs.continuousAt.mul
        continuousAt_const
  have hzero : (∫ y, g x y) = 0 := by simp [g]
  filter_upwards [ht.eventually (gt_mem_nhds (hzero.trans_lt hε))] with z hz
  intro n
  rw [dist_eq_norm, conv, conv, ← integral_sub ((LL.of_bdd (F n)).integrable hk x)
    ((LL.of_bdd (F n)).integrable hk z)]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le (hg z) (.of_forall fun y => ?_)) hz
  rw [← sub_mul, norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (((F n).norm_coe_le_norm y).trans (hF n)) (abs_nonneg _)

theorem equi_add {F G : ℕ → ℝ → ℝ} (hf : Equicontinuous F) (hg : Equicontinuous G) :
    Equicontinuous fun n x => F n x + G n x := by
  intro x
  refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
  filter_upwards [Metric.equicontinuousAt_iff_right.mp (hf x) _ (half_pos hε),
    Metric.equicontinuousAt_iff_right.mp (hg x) _ (half_pos hε)] with y hy hy'
  intro n
  exact (dist_add_add_le _ _ _ _).trans_lt (by linarith [hy n, hy' n])

theorem equi_KB {α : ℝ} (hL : IsLen α ⊤) {B : ℕ → ℕ → ℝ →ᵇ ℝ} {C : ℝ}
    (hb : ∀ n i, ‖B n i‖ ≤ C) {i : ℕ} (hi : 1 ≤ i) :
    Equicontinuous fun n x => KB α ⊤ (B n) i x := by
  have hc := hL.inf.c_pos hL.pos hL.le_half
  have hd := hL.inf.d_pos hL.le_half
  have hs (j m : ℕ) := equi_conv (den_sP (hc j)) (dom_sP (hc j))
    (F := fun n => B n m) (fun n => hb n m)
  have h0 : Equicontinuous (fun (_ : ℕ) (_ : ℝ) => (0:ℝ)) := fun x =>
    Metric.equicontinuousAt_iff_right.mpr fun ε hε => by simp [hε]
  simp_rw [← KP_KB hL hi le_top, KP, ite_eq_left (ENat.natCast_lt_top i)]
  refine equi_add (equi_add ?_ (hs (i+1) (i+1))) ?_
  · split_ifs
    · intro x
      refine Metric.equicontinuousAt_iff_right.mpr fun ε hε => ?_
      filter_upwards [Metric.equicontinuousAt_iff_right.mp (hs i (i-1) x) ε hε] with y hy
      intro n
      have hsg (j : ℕ) : |(row α j).σ| = 1 := by
        rcases sg_cases α j with h|h <;> simp [h]
      rw [Real.dist_eq, ← mul_sub, abs_mul, abs_mul,
        hsg i, hsg (i-1), one_mul, one_mul]
      exact hy n
    · exact h0
  · split_ifs
    · exact equi_conv (den_dP (hc i) (hd i)) (dom_dP (hc i) (hd i))
        (F := fun n => B n i) (fun n => hb n i)
    · exact h0

theorem compact_row {F : ℕ → C(ℝ,ℝ)} {C : ℝ} (hF : ∀ n x, |F n x| ≤ C)
    (he : Equicontinuous fun n x => F n x) : IsCompact (closure (range F)) := by
  have emb : Topology.IsClosedEmbedding
      (ContinuousMap.toUniformOnFunIsCompact : C(ℝ,ℝ) → _) := by
    refine ⟨ContinuousMap.isUniformEmbedding_toUniformOnFunIsCompact.isEmbedding, ?_⟩
    rw [ContinuousMap.range_toUniformOnFunIsCompact]
    exact UniformOnFun.isClosed_setOfPred_continuous CompactlyCoherentSpace.isCoherentWith
  refine ArzelaAscoli.isCompact_closure_of_isClosedEmbedding
    (F := fun (f : C(ℝ,ℝ)) x => f x) (𝔖 := {K | IsCompact K}) (fun _ h => h) emb
    (fun K _ => ?_) (fun _ _ x _ => ⟨Icc (-C) C, isCompact_Icc, ?_⟩)
  · have h : (fun p : range F => F p.property.choose) = (fun p : range F => p.val) :=
      funext fun p => p.property.choose_spec
    have h' : Equicontinuous (fun (p : range F) x => F p.property.choose x) :=
      he.comp (fun p : range F => p.property.choose)
    change EquicontinuousOn (fun (p : range F) x => p.val x) K
    rw [show (fun (p : range F) x => p.val x) = (fun (p : range F) x => F p.property.choose x)
      from funext fun p => congrArg (fun f : C(ℝ,ℝ) => (f : ℝ → ℝ)) (congrFun h p).symm]
    exact h'.equicontinuousOn K
  · rintro _ ⟨n,rfl⟩
    exact abs_le.mp (hF n x)

def smoothed (α : ℝ) (B : ℕ → ℝ →ᵇ ℝ) (i : ℕ) : C(ℝ,ℝ) :=
  (KB α ⊤ B (i+1)).toContinuousMap

theorem extract {α : ℝ} (hL : IsLen α ⊤) {B : ℕ → ℕ → ℝ →ᵇ ℝ} {C : ℝ}
    (hb : ∀ n i, ‖B n i‖ ≤ C) :
    ∃ f : ℕ → C(ℝ,ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i, Tendsto (fun n => smoothed α (B (φ n)) i) atTop (𝓝 (f i)) := by
  let G := fun n => smoothed α (B n)
  have hc (i : ℕ) : IsCompact (closure (range fun n => G n i)) :=
    compact_row (C := 3/2*C) (fun n x =>
      ((KB α ⊤ (B n) (i+1)).norm_coe_le_norm x).trans (KB_norm (hb n _) (hb n _) (hb n _)))
      (equi_KB hL hb (Nat.succ_pos i))
  obtain ⟨f, -, φ, hφ, hf⟩ := (isCompact_univ_pi hc).tendsto_subseq
    (x := G) (fun n i _ => subset_closure (mem_range_self n))
  exact ⟨f, φ, hφ, tendsto_pi_nhds.mp hf⟩

#print axioms extract
#print axioms equi_conv
#print axioms equi_KB
#print axioms compact_row
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
