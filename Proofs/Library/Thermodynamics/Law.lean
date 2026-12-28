import XXZ.PhaseFourLocalLoss
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Step 70. The finite input is pointwise convergence of the actual primitive
trace polynomial at all fixed interior angles. No boundedness premise on
logarithmic energies, and no assumption that M/(D n²) converges. -/
noncomputable section
open MeasureTheory Filter Set Real Metric
open scoped Topology
namespace XXZ.Step70
open Arithmetic

def ThermalLimit (G : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, Tendsto (fun n => Gfinite n a) atTop (𝓝 (G a))

def angleOf (x : ℝ) := arccos x / π

theorem angleOf_mem {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    angleOf x ∈ Ioo (0:ℝ) 1 :=
  ⟨div_pos (arccos_pos.mpr hx.2) pi_pos,(div_lt_one pi_pos).mpr (arccos_lt_pi.mpr hx.1)⟩

theorem point_angleOf {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1) : point (angleOf x) = x := by
  rw [point,angleOf,mul_div_cancel₀ _ pi_pos.ne',cos_arccos hx.1 hx.2]

theorem angleOf_point {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) : angleOf (point a) = a := by
  rw [angleOf,point,arccos_cos (mul_nonneg pi_pos.le ha.1) (mul_le_of_le_one_right pi_pos.le ha.2)]
  field_simp

theorem point_mem {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) : point a ∈ Ioo (-1:ℝ) 1 := by
  have he := angleOf_point (Ioo_subset_Icc_self ha)
  rw [angleOf,div_eq_iff pi_pos.ne'] at he
  exact ⟨arccos_lt_pi.mp (he.trans_lt (mul_lt_of_lt_one_left pi_pos ha.2)),
    arccos_pos.mp (he.symm ▸ mul_pos ha.1 pi_pos)⟩

theorem thermal_identity {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {μ : ProbabilityMeasure ℂ} (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    {q : ℝ} (ht : Tendsto (fun k => density (j k+2)) atTop (𝓝 q))
    {G : ℝ → ℝ} (hl : ThermalLimit G) (hc : ContinuousOn G (Ioo 0 1)) :
    PotentialIdentity μ q G := by
  let H := fun x => G (angleOf x) / q
  have hj' : Tendsto (fun k => j k+2) atTop atTop := tendsto_atTop_mono (fun _ => by omega) hj
  have hs (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
      Tendsto (fun k => V (j k+2) x) atTop (𝓝 (H x)) := by
    apply scaled_limit hj' ht
    have h := (hl _ (angleOf_mem hx)).comp hj'
    simp only [Function.comp_def,Gfinite,point_angleOf (Ioo_subset_Icc_self hx)] at h
    exact h
  have hd := (all_limits hj hw).rootLimit
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8)
    (isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun k => density_mem (by omega))).1
  intro a ha
  have hx := point_mem ha
  obtain ⟨_,hi,hlo⟩ := lower_integral hd (fun _ => xxzPoly_noReal _) (hs _ hx)
  have hcont : ContinuousAt H (point a) :=
    ((hc.continuousAt (isOpen_Ioo.mem_nhds (angleOf_mem hx))).comp
      (show ContinuousAt angleOf (point a) from (continuous_arccos.div_const _).continuousAt)).div_const _
  have hup := upper_integral hd (fun _ => xxzPoly_noReal _) hcont
    ((isOpen_Ioo.eventually_mem hx).mono hs)
  refine ⟨hi,?_⟩
  rw [le_antisymm hup hlo,show H (point a) = G a / q by
    rw [show H (point a) = G (angleOf (point a)) / q from rfl,angleOf_point (Ioo_subset_Icc_self ha)],
    mul_div_cancel₀ _ hq.ne']

theorem limit_segment {G : ℝ → ℝ} (hl : ThermalLimit G)
    (hc : ContinuousOn G (Ioo 0 1)) (hr : RationalCorners G) (j : ℕ → ℕ)
    (hj : Tendsto j atTop atTop) (μ : ProbabilityMeasure ℂ)
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) : Segment μ := by
  have he (k : ℕ) : density (j k+2) ∈ Icc (1/8:ℝ) 8 := density_mem (by omega)
  obtain ⟨q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq he
  exact support_of_identity (thermal_identity (j:=j ∘ φ) (hj.comp hφ.tendsto_atTop)
    (hw.comp hφ.tendsto_atTop) ht hl hc) hr

theorem joint_support {G : ℝ → ℝ} (hl : ThermalLimit G)
    (hc : ContinuousOn G (Ioo 0 1)) (hr : RationalCorners G) (hs : ExteriorSupport)
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Segment μ ∧ (μ : Measure ℂ).support ⊆ S₀ := by
  have hcl : IsClosed S₀ :=
    (isClosed_le (continuous_norm : Continuous (fun z : ℂ => ‖z‖)) (continuous_const (y:=(1:ℝ)))).union
      (isClosed_le (f:=fun z : ℂ => ‖z‖^4) (g:=fun z : ℂ => ‖2*z^2-1‖)
        (by fun_prop) (by fun_prop))
  exact ⟨limit_segment hl hc hr _ hj μ hw,Measure.support_subset_of_isClosed hcl (hs j hj μ hw)⟩

theorem actual_orders {G : ℝ → ℝ} (hl : ThermalLimit G)
    (hc : ContinuousOn G (Ioo 0 1)) (hr : RationalCorners G)
    {r : ℝ} (h : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  uniform_orders (limit_segment hl hc hr) h

end XXZ.Step70

