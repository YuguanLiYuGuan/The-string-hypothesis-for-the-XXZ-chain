import StringsIX.OppTwoCuts
import StringsIX.OppCosts
import StringsIX.OppIXBaseDecay
import StringsIX.OppIXBase
import StringsIX.VarIXCut
import AnnalsGibbs.BondContinuous

/-! All bounds are local in the real field, uniform in the length.
Both Gibbs norms use the same constants. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered Step61.Site.Fusion.Spin.MetricForm.Line
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

structure Caps (hp : Interior M η) (u : ℂ) (b w Δ B K δ : ℝ) : Prop where
  pos : 0 < B
  kg : 0 < K
  dg : 0 < δ
  cut : Cut (rootAt b w Δ) K
  unit : ∀ i, ‖unitLine M η i‖ ≤ B
  row : ∀ n i, ‖rowT hp u n i‖ ≤ B
  norm : ∀ n i j, ‖normal M η u n i j‖ ≤ B
  res : ∀ n i j, Both (rootAt b w Δ) (resid hp u n i j) (B * Real.exp (-δ*n))
  der : ∀ n d i j, ‖derivPass M η u d n i j‖ ≤ B * (1+‖d‖) * n
  col : ∀ n d i, ‖columnD M η u d n i‖ ≤ B * (1+‖d‖) * n
  tr : ∀ n d, ‖traceD hp u d n‖ ≤ B * (1+‖d‖) * n

private theorem linear {ι : Type} [Fintype ι] (n : ℕ) (d : ℂ) (c : ι → ℂ)
    (X : ι → Physical n) (h : ∀ i, ‖X i‖ ≤ B * (1+‖d‖) * n) :
    ‖∑ i, c i • X i‖ ≤ ((∑ i, ‖c i‖) * B) * (1+‖d‖) * n := by
  rw [mul_assoc _ _ (1+‖d‖),mul_assoc _ _ (n:ℝ), Finset.sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h i) (norm_nonneg _))

theorem caps_of_decay (hp : Interior M η) {R W g : ℝ} (hR : 0 < R)
    (hn : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n)) i j, ‖pass0 M η u σ i j‖ ≤ R)
    (hW : 0 < W) (hg : 0 < g) (hw : ∀ᶠ w in 𝓝 z,
      ∀ n (r : Bool) (i j : Coord M),
        let A := ScalarQuotient.entry M η u (Product.order r n) i j
        freeNorm (rootAt b w Δ) A + freeNorm (rootAt b w Δ) Aᴴ ≤ W * Real.exp (-g*n)) :
    ∃ B K δ : ℝ, ∀ᶠ w in 𝓝 z, Caps hp u b w Δ B K δ := by
  let Z := Set.Icc (z-1) (z+1)
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size (continuous_const (y:=b))
    (show Continuous (fun e : Z => (e:ℝ)) from continuous_subtype_val) (continuous_const (y:=Δ))
  obtain ⟨A,hA,ha⟩ := scalar_bounds hp hR hn
  obtain ⟨V,hV,hv⟩ := deriv_norm hR (fun n => hn n (Product.order false n))
  let Y := (∑ j, ‖unitLine M η j‖) * V
  let T := (∑ i, ‖trWeight hp i‖) * Y
  have hY (n : ℕ) d i :
      ‖columnD M η u d n i‖ ≤ Y * (1+‖d‖) * n :=
    linear _ _ _ _ (hv n d i)
  have hT (n : ℕ) d :
      ‖traceD hp u d n‖ ≤ T * (1+‖d‖) * n :=
    linear _ _ _ _ (hY n d)
  obtain ⟨F,hF,hf⟩ := rem_free hp u
  let B := R+A+V+|Y|+|T|+F*W
  have hY' := abs_nonneg Y
  have hT' := abs_nonneg T
  have hfw := mul_pos hF hW
  refine ⟨B,cutConstant J,g,?_⟩
  have hz : Z ∈ 𝓝 z := Icc_mem_nhds (by linarith) (by linarith)
  filter_upwards [hw,hz] with w hw hz
  have hA' : A ≤ B := by unfold B; linarith
  refine ⟨by unfold B; positivity,cutConstant_pos _,hg,xxz_cut (hJ ⟨w,hz⟩),
    fun i => (ha 0 (Product.order false 0) i i).1.trans hA',
    fun n i => (ha n (Product.order false n) i i).2.1.trans hA',
    fun n i j => (hn n _ i j).trans (by unfold B; linarith),?_,?_,?_,?_⟩
  · intro n i j
    have h₁ := hf n (rootAt b w Δ) (Product.order false n)
      (W * Real.exp (-g*n)) (by positivity) (hw n false) i j
    rw [← mul_assoc] at h₁
    exact (Both.of_add h₁).le (mul_le_mul_of_nonneg_right (by unfold B; linarith)
      (Real.exp_pos _).le)
  · intro n d i j
    exact (hv n d i j).trans (by gcongr; unfold B; linarith)
  · intro n d i
    exact (hY n d i).trans (by gcongr; unfold B; linarith [le_abs_self Y])
  · intro n d
    exact (hT n d).trans (by gcongr; unfold B; linarith [le_abs_self T])

theorem caps_exists (c : Model) (h : c.strip)
    (hp : Interior (c.s-1) (anisotropy c.t)) (b z Δ : ℝ) :
    ∃ B K δ : ℝ, ∀ᶠ w in 𝓝 z, Caps hp (c.w/2) b w Δ B K δ := by
  obtain ⟨R,hR,hr⟩ := h.pair_bound
  have hn (n : ℕ) (σ : Equiv.Perm (Fin n)) i j :
      ‖pass0 (c.s-1) (anisotropy c.t) (c.w/2) σ i j‖ ≤ R := by
    rw [pass0_eq]
    exact hr n σ i j
  obtain ⟨W,g,hW,hg,hw⟩ := h.quotient_decay b z Δ
  exact caps_of_decay hp hR hn hW hg hw

#print axioms caps_of_decay
#print axioms caps_exists
end XXZ.StringsIX.Resonance.Opp
end
