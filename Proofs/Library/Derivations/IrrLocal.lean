import AFOIrrAscoli

/-! Passage to the infinite equations. The errors from changing the kernel
parameters are uniform on each fixed set of rows. For the remaining convolution
the bound on the integrand is constant against a finite measure. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

def ConvOnCompacts (F : ℕ → ℝ →ᵇ ℝ) (f : ℝ →ᵇ ℝ) : Prop :=
  Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 f.toContinuousMap)

theorem point {F : ℕ → ℝ →ᵇ ℝ} {f : ℝ →ᵇ ℝ} (h : ConvOnCompacts F f) (x : ℝ) :
    Tendsto (fun n => F n x) atTop (𝓝 (f x)) :=
  ((continuous_eval_const x : Continuous (fun g : C(ℝ,ℝ) => g x)).tendsto _).comp h

theorem of_approx {F : ℕ → ℝ →ᵇ ℝ} {G : ℕ → C(ℝ,ℝ)} {g : C(ℝ,ℝ)} {C : ℝ}
    (h : Tendsto G atTop (𝓝 g)) (hb : ∀ n, ‖F n‖ ≤ C)
    (ha : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x, |F n x - G n x| ≤ δ) :
    ∃ f, ConvOnCompacts F f := by
  have ht : Tendsto (fun n => (F n).toContinuousMap) atTop (𝓝 g) := by
    refine ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mpr fun K hK =>
      Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
    have hu := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp h K hK
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu _ (half_pos hε),
      ha _ (half_pos hε)] with n hn hn' x hx
    have h1 : dist (G n x) (F n x) ≤ ε/2 := by rw [dist_comm, Real.dist_eq]; exact hn' x
    exact (dist_triangle (g x) (G n x) (F n x)).trans_lt (by linarith [hn x hx])
  have hC (x : ℝ) : ‖g x‖ ≤ C := by
    have he := ((continuous_eval_const x : Continuous (fun f : C(ℝ,ℝ) => f x)).tendsto _).comp ht
    exact le_of_tendsto he.norm (.of_forall fun n => ((F n).norm_coe_le_norm x).trans (hb n))
  exact ⟨ofNormedAddCommGroup g g.continuous C hC, ht⟩

theorem pass_KB {α : ℝ} {B : ℕ → ℕ → ℝ →ᵇ ℝ} {B' : ℕ → ℝ →ᵇ ℝ}
    {C : ℝ} (hb : ∀ n i, ‖B n i‖ ≤ C) (h : ∀ i, ConvOnCompacts (fun n => B n i) (B' i))
    (i : ℕ) (x : ℝ) :
    Tendsto (fun n => KB α ⊤ (B n) i x) atTop (𝓝 (KB α ⊤ B' i x)) := by
  have hc (ν : Measure ℝ) [IsFiniteMeasure ν] (j : ℕ) :
      Tendsto (fun n => cvB ν (B n j) x) atTop (𝓝 (cvB ν (B' j) x)) := by
    simp_rw [cvB_apply]
    exact tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (integrable_shift ν (B n j) x).1) (integrable_const _)
      (fun n => .of_forall fun y => ((B n j).norm_coe_le_norm _).trans (hb n j))
      (.of_forall fun y => point (h j) (x-y))
  simp only [KB, add_apply, ite_eq_left (ENat.natCast_lt_top i)]
  refine Tendsto.add (Tendsto.add ?_ (hc _ _)) ?_
  · split_ifs
    · exact (hc _ _).const_mul _
    · exact tendsto_const_nhds
  · split_ifs
    · exact hc _ _
    · exact tendsto_const_nhds

variable {α b z C : ℝ} {w Y R : ℕ → ℕ → ℝ →ᵇ ℝ}

theorem close_equations
    (hb : ∀ n i, ‖w n i‖ ≤ C ∧ ‖Y n i‖ ≤ C ∧ ‖R n i‖ ≤ C)
    (ha : ∀ t δ, 0 < δ → ∀ᶠ n in atTop, App α b z t δ C (w n) (Y n) (R n))
    {w' Y' R' : ℕ → ℝ →ᵇ ℝ}
    (hw : ∀ i, 1 ≤ i → ConvOnCompacts (fun n => w n i) (w' i))
    (hY : ∀ i, ConvOnCompacts (fun n => Y n i) (Y' i))
    (hR : ∀ i, ConvOnCompacts (fun n => R n i) (R' i)) :
    ∀ t, RSol α ⊤ b z t w' Y' R' := by
  intro t
  refine ⟨?_, ?_, fun i hi ht x => ?_, fun i hi ht => ?_, fun i hi ht x => ?_⟩
  · ext x
    refine tendsto_nhds_unique (point (hY 0) x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ha t 1 one_pos] with n hn using by rw [hn.Y0]
  · ext x
    refine tendsto_nhds_unique (point (hR 0) x) (tendsto_const_nhds.congr' ?_)
    filter_upwards [ha t 1 one_pos] with n hn using by rw [hn.R0]
  · refine sub_eq_zero.mp (eq_zero_of_abs_le fun δ hδ => ?_)
    refine le_of_tendsto ((point (hY i) x).sub
      (((continuous_phi (wt_wt α i z)).tendsto _).comp (point (hw i hi) x))).abs ?_
    filter_upwards [ha t δ hδ] with n hn using hn.phi_eq i hi ht x
  · ext x
    refine sub_eq_zero.mp (eq_zero_of_abs_le fun δ hδ => ?_)
    have hk := pass_KB (α := α) (fun n j => (hb n j).2.1) hY i x
    refine le_of_tendsto ((point (hw i hi) x).sub (hk.add_const (inA α (ampl α b) i x))).abs ?_
    filter_upwards [ha t δ hδ] with n hn
    exact ((w n i - (KB α ⊤ (Y n) i + inA α (ampl α b) i)).norm_coe_le_norm x).trans
      (hn.w_eq i hi ht)
  · refine sub_eq_zero.mp (eq_zero_of_abs_le fun δ hδ => ?_)
    have hk := pass_KB (α := α) (fun n j => (hb n j).2.2) hR i x
    refine le_of_tendsto ((point (hR i) x).sub
      ((((continuous_fl (wt_wt α i z)).tendsto _).comp (point (hw i hi) x)).mul
        (hk.add_const (inA α 1 i x)))).abs ?_
    filter_upwards [ha t δ hδ] with n hn using hn.R_eq i hi ht x

#print axioms point
#print axioms of_approx
#print axioms pass_KB
#print axioms close_equations
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
