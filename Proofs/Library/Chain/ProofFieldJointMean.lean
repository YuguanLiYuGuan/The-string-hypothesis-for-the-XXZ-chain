import Bridge.AngleCont
import Bridge.AxisSplitLimit
import Bridge.CluLink

/-! Compact families of passes with fixed line and trace dual.
This is the compact version of AxisSplitBulk.capsR_of_decay:
a single upper bound on siteCost follows from continuity. -/
set_option linter.ambiguousOpen false
set_option linter.unusedSectionVars false

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.AxPass
open AnnalsGibbs
open Matrix Finset Product StringsIX.Resonance StringsIX.Resonance.Model
open Step61.Site.Fusion.Spin.Pass (Bits words)
open Gibbs.Centered Gibbs.Bond Gibbs.Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
open StringsIX.Resonance.Opp (chainK path transport diffF fullF prependId Both atLength
  path_length path_join chainK_nil chainK_cons norm_transport diffF_zero diffF_succ fullF_zero fullF_succ fullF_range choose_cuts
  diffF_preserves transport_preserves sum_preserves down_join)

open Gibbs
set_option maxHeartbeats 1150000

variable {T : Type} [TopologicalSpace T] [CompactSpace T]
  {ι : Type} [Fintype ι] [DecidableEq ι] {H : T → Letter → ℂ → Matrix ι ι ℂ}
  {e f : ι → ℂ} {b z Δ : T → ℝ} {B K δ C γ J : ℝ}

private theorem finite_linear {κ : Type} [Fintype κ] (n : ℕ) (d : ℂ) (c : κ → ℂ)
    (X : κ → Physical n) (h : ∀ i, ‖X i‖ ≤ B * (1+‖d‖) * n) :
    ‖∑ i, c i • X i‖ ≤ ((∑ i, ‖c i‖) * B) * (1+‖d‖) * n := by
  rw [mul_assoc _ _ (1+‖d‖),mul_assoc _ _ (n:ℝ), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

theorem capsR_compact (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : ∀ s, Laws (H s) e f)
    (hc : ∀ n i j, Continuous (fun s => derR (H s) n false i j))
    {R W g : ℝ} (hR : 0 < R) (hn : ∀ s n i j, ‖passR (H s) n false 0 i j‖ ≤ R)
    (hW : 0 < W) (hg : 0 < g)
    (hw : ∀ s n i j, Both (rootAt (b s) (z s) (Δ s)) (resR (H s) e f n i j) (W * Real.exp (-g*n))) :
    ∃ B K δ : ℝ, ∀ s, CapsR (H s) e f (b s) (z s) (Δ s) B K δ := by
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  have hv' : Continuous fun s => siteCost (H s) false R := by
    simp only [siteCost,derC_zero]
    exact (continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => (hc 1 j i).norm)).mul continuous_const
  obtain ⟨D,hD⟩ := isCompact_univ.exists_bound_of_continuousOn hv'.continuousOn
  let E := ∑ j, ‖e j‖
  let A := (∑ i, ‖f i‖) * R
  let V := |D| + R
  let Y := E * V
  let T₀ := (∑ i, ‖f i‖) * Y
  have hE : 0 ≤ E := sum_nonneg fun _ _ => norm_nonneg _
  have hA : 0 ≤ A := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hR.le
  have hV : 0 ≤ V := add_nonneg (abs_nonneg _) hR.le
  have hY : 0 ≤ Y := mul_nonneg hE hV
  have hT : 0 ≤ T₀ := mul_nonneg (sum_nonneg fun _ _ => norm_nonneg _) hY
  let B := R+A+V+Y+T₀+E+W
  refine ⟨B,cutConstant J,g,fun s => ?_⟩
  have hd : siteCost (H s) false R ≤ |D| :=
    (le_abs_self _).trans ((hD s (Set.mem_univ s)).trans (le_abs_self _))
  have hv (n : ℕ) (d : ℂ) (i j : ι) : ‖derC (H s) d n false i j‖ ≤ V * (1+‖d‖) * n := by
    refine (der_norm (hl s).smooth hR.le (hn s) n d i j).trans ?_
    unfold V
    gcongr
  have hY' (n : ℕ) (d : ℂ) (i : ι) : ‖colC (H s) e d n i‖ ≤ Y * (1+‖d‖) * n := finite_linear _ _ _ _ (hv n d i)
  have hT' (n : ℕ) (d : ℂ) : ‖trC (H s) e f d n‖ ≤ T₀ * (1+‖d‖) * n := finite_linear _ _ _ _ (hY' n d)
  have hrow (n : ℕ) (j : ι) : ‖rowR (H s) f n j‖ ≤ A := by
    simp only [A,Finset.sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_smul_le _ _).trans
      (mul_le_mul_of_nonneg_left (hn s n i j) (norm_nonneg _)))
  have hB : 0 < B := by unfold B; positivity
  refine ⟨hB,cutConstant_pos _,hg,xxz_cut (hJ s),fun i => ?_,fun n i => (hrow n i).trans (by unfold B; linarith),
    fun n i j => (hn s n i j).trans (by unfold B; linarith),fun n i j => (hw s n i j).le ?_,fun n d i j => ?_,fun n d i => ?_,
    fun n d => ?_⟩
  · exact (single_le_sum (f:=fun j => ‖e j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by unfold B; linarith)
  · exact mul_le_mul_of_nonneg_right (by unfold B; linarith) (Real.exp_pos _).le
  · exact (hv n d i j).trans (by gcongr; unfold B; linarith)
  · exact (hY' n d i).trans (by gcongr; unfold B; linarith)
  · exact (hT' n d).trans (by gcongr; unfold B; linarith)

theorem centreR_compact [Nonempty ι] (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ)
    (hl : ∀ s, Laws (H s) e f)
    (hc : ∀ n i j, Continuous (fun s => derR (H s) n false i j))
    (hx : ∀ s k, Preserves (respR (H s) e f k))
    (hs : ∀ s, CapsR (H s) e f (b s) (z s) (Δ s) B K δ) :
    Continuous (fun s => centreR (H s) e f (b s) (z s) (Δ s)) := by
  obtain ⟨C,γ,hC,hγ,hB⟩ := compact_link_bulk hb hz hΔ Clu.bergamaschiChen
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  let U := 2 * blockCost ((1+cutConstant J) * incCost ι B K δ) C γ δ
  have hd : Tendsto (fun n : ℕ => U / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hU : TendstoUniformly (fun (n : ℕ) s => finiteR (H s) e f (b s) (z s) (Δ s) n)
      (fun s => centreR (H s) e f (b s) (z s) (Δ s)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [eventually_gt_atTop 0,hd.eventually_lt_const he] with n hn hε s
    rw [dist_comm,dist_eq_norm]
    have hp := fun k => (hs s).increment (hl s) k
    have hI : 0 ≤ incCost ι B K δ := (norm_nonneg _).trans (hp 0).1
    have hb' : 0 ≤ (1 + cutConstant J) * incCost ι B K δ := by have := cutConstant_pos J; positivity
    have hX := diffF_preserves (respR (H s) e f) (hx s)
    have hr := (block_local_returns hX (fun k => (hp k).1) (fun k => (hp k).2)).xxz hI (hJ s)
      (translates_inserted false _)
    have hv := length_sum_both hn (free_self (b s) (z s) (Δ s)) hb' hC hγ (hs s).dg hr
      ((hB s).1 _ hX) ((hB s).2 n)
    refine lt_of_le_of_lt (finiteR_error (hl s) _ _ _ _ hn) (lt_of_le_of_lt ?_ hε)
    have h1 : freeNorm (rootAt (b s) (z s) (Δ s))
        (trC (H s) e f (centreR (H s) e f (b s) (z s) (Δ s)) n) ≤ U * Real.sqrt n := by
      rw [trC_block (hl s)]
      exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hv
    refine (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq ?_
    rw [mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]
  apply hU.continuous
  refine Frequently.of_forall fun n => ?_
  have ht : Continuous fun s => traceR (H s) e f n :=
    by
      unfold traceR colR
      exact continuous_finsetSum _ fun i _ => (continuous_const (y:=f i)).smul
        (continuous_finsetSum _ fun j _ => (continuous_const (y:=e j)).smul (hc n i j))
  have h1 := Gibbs.state_continuous (free_continuous hb hz hΔ n) fun s => free_self (b s) (z s) (Δ s) n
  have h2 := h1.matrix_mul ht
  simp only [finiteR,mean,Matrix.trace,Matrix.diag_apply]
  exact (continuous_finsetSum _ fun i _ => h2.matrix_elem i i).div_const _

#print axioms capsR_compact
#print axioms centreR_compact
end XXZ.AnnalsGibbs.TBA.Bridge.AxPass
end
