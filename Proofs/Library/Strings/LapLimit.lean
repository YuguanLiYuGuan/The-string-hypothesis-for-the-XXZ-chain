import StringsIX.LapCylinder
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Weak convergence of the source measures and distributional convergence
of the Laplacians. The converse uses compactness on the sphere and the
known convergence of the total masses, including all losses of degree. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 260000

variable {K : ℂ → Point → ℝ} {R : ℂ → ℂ} {α : ℝ}
  {ψ : ℂ → ℝ} {ρ κ : FiniteMeasure (OnePoint ℂ)} {σ : ℕ → FiniteMeasure (OnePoint ℂ)}

theorem extension_continuous (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Continuous (extension ψ) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  induction z using OnePoint.rec with
  | coe x => exact OnePoint.continuousAt_coe.mpr (hψ.continuousAt (x:=x))
  | infty =>
    apply OnePoint.continuousAt_infty.mpr
    intro s hs
    refine ⟨tsupport ψ,isClosed_tsupport _,hc,?_⟩
    intro w hw
    change ψ w ∈ s
    rw [image_eq_zero_of_notMem_tsupport hw]
    exact mem_of_mem_nhds hs

theorem finitePart_limit (hw : Tendsto σ atTop (𝓝 ρ))
    (hψ : Continuous ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ z, ψ z ∂finitePart (σ n)) atTop (𝓝 (∫ z, ψ z ∂finitePart ρ)) := by
  simp_rw [← extension_integral]
  exact kernel_limit hw (extension_continuous hψ hc)

theorem Formula.test_limit (hf : Formula K R α) (hw : Tendsto σ atTop (𝓝 ρ))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    Tendsto (fun n => ∫ x, limitPotential (σ n) K (R x) * lap ψ x)
      atTop (𝓝 (∫ x, limitPotential ρ K (R x) * lap ψ x)) := by
  simp_rw [fun ν => hf.test ν ψ hψ hc]
  exact tendsto_const_nhds.mul ((finitePart_limit hw hψ.continuous hc).sub
    ((tendsto_const_nhds.mul (mass_limit hw)).mul tendsto_const_nhds))

theorem Formula.test_ext (hf : Formula K R α) (hm : mass ρ = mass κ)
    (ht : ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
      (∫ x, limitPotential ρ K (R x) * lap ψ x) =
       ∫ x, limitPotential κ K (R x) * lap ψ x) : ρ = κ := by
  refine sphere_ext ?_ hm
  apply smooth_ext
  intro ψ hψ hc
  have he := ht ψ hψ hc
  rw [hf.test ρ ψ hψ hc,hf.test κ ψ hψ hc,hm] at he
  have he' := mul_left_cancel₀ (by positivity : 2 * Real.pi ≠ 0) he
  linarith only [he']

def TestLimit (K : ℂ → Point → ℝ) (R : ℂ → ℂ) (V : ℕ → ℂ → ℝ)
    (ρ : FiniteMeasure (OnePoint ℂ)) : Prop :=
  ∀ ψ : ℂ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    Tendsto (fun n => ∫ x, V n (R x) * lap ψ x)
      atTop (𝓝 (∫ x, limitPotential ρ K (R x) * lap ψ x))

theorem Formula.weak_iff (hf : Formula K R α)
    (hm : Tendsto (fun n => mass (σ n)) atTop (𝓝 (mass ρ))) :
    Tendsto σ atTop (𝓝 ρ) ↔ TestLimit K R (fun n => limitPotential (σ n) K) ρ := by
  refine ⟨fun h _ hψ hc => hf.test_limit h hψ hc,?_⟩
  intro ht
  apply tendsto_of_subseq_tendsto
  intro i hi
  obtain ⟨ν,j,hj,hw,hν⟩ := sphere_subsequence (σ ∘ i) (hm.comp hi)
  have he : ν = ρ := by
    apply hf.test_ext hν
    intro ψ hψ hc
    exact tendsto_nhds_unique (hf.test_limit hw hψ hc)
      ((ht ψ hψ hc).comp (hi.comp hj.tendsto_atTop))
  exact ⟨j,he ▸ hw⟩

/-- The constants can depend on n and need not be bounded. -/
theorem Formula.shifted_weak_iff (hf : Formula K R α)
    (hm : Tendsto (fun n => mass (σ n)) atTop (𝓝 (mass ρ)))
    {V : ℕ → ℂ → ℝ} (he : ∀ n, ∃ C : ℝ, ∀ᵐ w ∂volume,
      limitPotential (σ n) K w = V n w + C) :
    Tendsto σ atTop (𝓝 ρ) ↔ TestLimit K R V ρ := by
  have heq (ψ : ℂ → ℝ) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
      (fun n => ∫ x, V n (R x) * lap ψ x) =
      (fun n => ∫ x, limitPotential (σ n) K (R x) * lap ψ x) := by
    funext n
    obtain ⟨C,hC⟩ := he n
    apply pairing_congr (c:=-C) _ (hf.loc (σ n)) hψ hc
    filter_upwards [hf.transport _ hC] with x hx
    rw [hx,add_neg_cancel_right]
  rw [hf.weak_iff hm]
  constructor
  · intro h ψ hψ hc
    rw [heq ψ hψ hc]
    exact h ψ hψ hc
  intro h ψ hψ hc
  rw [← heq ψ hψ hc]
  exact h ψ hψ hc

theorem Formula.normalized_weak_iff (hf : Formula K R α)
    {L M d : ℕ → ℕ} {F : ℕ → ℂ → ℂ} {μ : ℕ → Measure Point}
    (h : ∀ n, PotentialIdentity (L n) (M n) (d n) (F n) K (μ n))
    (ha : ∀ n w, AnalyticAt ℂ (F n) w) (hn : ∀ n, F n ≠ 0)
    (hm : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 (mass ρ))) :
    Tendsto (fun n => onSphere (μ n) (h n).1) atTop (𝓝 ρ) ↔
      TestLimit K R (fun n => normalizedLog (L n) (d n) (F n)) ρ := by
  refine hf.shifted_weak_iff ?_ (fun n => log_identification (h n) (ha n) (hn n))
  exact hm.congr' (Eventually.of_forall fun n =>
    ((sphere_mass (h n).1).trans (h n).2.1).symm)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.extension_continuous
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.finitePart_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.test_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.test_ext
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.weak_iff
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.shifted_weak_iff
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Formula.normalized_weak_iff
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
