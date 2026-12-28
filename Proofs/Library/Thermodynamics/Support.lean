import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Step 70, potential §3. All measures below are on the Δ plane.
On the complement of the support one real derivative suffices. -/
noncomputable section
open MeasureTheory Filter Set Metric
open scoped Topology Real
namespace XXZ.Step70

def kernel (x : ℝ) (z : ℂ) : ℝ := Real.log ‖2*(x:ℂ)-2*z‖
def U (μ : Measure ℂ) (x : ℝ) := ∫ z, kernel x z ∂μ
def point (a : ℝ) := Real.cos (π*a)

def DerivKernel (x : ℝ) (z : ℂ) :=
  inner ℝ (2*(x:ℂ)-2*z) (2:ℂ) / ‖2*(x:ℂ)-2*z‖^2

theorem derivative_kernel {x : ℝ} {z : ℂ} (h : (x:ℂ) ≠ z) :
    HasDerivAt (fun y => kernel y z) (DerivKernel x z) x := by
  have hd : HasDerivAt (fun y : ℝ => 2*(y:ℂ)-2*z) (2:ℂ) x := by
    simpa using (((hasDerivAt_id' x).ofReal_comp.const_mul (2:ℂ)).sub_const (2*z))
  have hne : ‖2*(x:ℂ)-2*z‖ ≠ 0 := by
    rw [←mul_sub]; exact norm_ne_zero_iff.mpr (mul_ne_zero (by norm_num) (sub_ne_zero.mpr h))
  have hlog := (hd.norm_sq.log (pow_ne_zero 2 hne)).div_const 2
  simp only [Real.log_pow,Nat.cast_ofNat,mul_div_cancel_left₀ _ (two_ne_zero (α:=ℝ))] at hlog
  unfold kernel DerivKernel
  convert hlog using 1
  ring

theorem derivative_bound {x : ℝ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hz : r ≤ dist (x:ℂ) z) : ‖DerivKernel x z‖ ≤ 1/r := by
  have hn : 2*r ≤ ‖2*(x:ℂ)-2*z‖ := by
    rw [←mul_sub,norm_mul,Complex.norm_ofNat]
    rw [dist_eq_norm] at hz
    linarith
  have hp : 0 < ‖2*(x:ℂ)-2*z‖ := by linarith
  unfold DerivKernel
  rw [norm_div,norm_pow,norm_norm]
  refine (div_le_div_of_nonneg_right (norm_inner_le_norm _ _) (sq_nonneg _)).trans ?_
  rw [Complex.norm_ofNat,div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_le_mul_of_nonneg_left hn hp.le]

theorem differentiable_U {μ : Measure ℂ} [IsFiniteMeasure μ]
    {x : ℝ} (hs : (x:ℂ) ∉ μ.support) (hi : Integrable (kernel x) μ) :
    DifferentiableAt ℝ (U μ) x := by
  obtain ⟨ε,hε,hd⟩ := Metric.isOpen_iff.mp
    (Measure.isClosed_support (μ:=μ)).isOpen_compl (x:ℂ) hs
  have hr : 0 < ε/2 := by linarith
  have hf (z : ℂ) (hz : z ∈ μ.support) (y : ℝ) (hy : y ∈ ball x (ε/2)) :
      ε/2 ≤ dist (y:ℂ) z := by
    have h1 : ε ≤ dist z (x:ℂ) := le_of_not_gt fun ht => hd (mem_ball.mpr ht) hz
    have h2 : dist (y:ℂ) (x:ℂ) < ε/2 := by simpa only [dist_eq_norm,←Complex.ofReal_sub,Complex.norm_real] using mem_ball.mp hy
    linarith [dist_triangle z (y:ℂ) (x:ℂ),dist_comm (y:ℂ) z]
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := kernel) (μ:=μ) (F' := DerivKernel) (bound := fun _ => 1/(ε/2))
    (ball_mem_nhds x hr)
    (Eventually.of_forall fun y => (show Measurable (kernel y) by unfold kernel; fun_prop).aestronglyMeasurable)
    hi (show Measurable (DerivKernel x) by unfold DerivKernel; fun_prop).aestronglyMeasurable
    (Filter.Eventually.mono (show ∀ᵐ z ∂μ, z ∈ μ.support from μ.support_mem_ae) fun z hz y hy => derivative_bound hr (hf z hz y hy))
    (integrable_const _) (Filter.Eventually.mono (show ∀ᵐ z ∂μ, z ∈ μ.support from μ.support_mem_ae) fun z hz y hy =>
      derivative_kernel (dist_pos.mp (hr.trans_le (hf z hz y hy))))
  exact h.2.differentiableAt

def PotentialIdentity (μ : Measure ℂ) (q : ℝ) (G : ℝ → ℝ) : Prop :=
  ∀ a ∈ Ioo (0:ℝ) 1, Integrable (kernel (point a)) μ ∧ q * U μ (point a) = G a

def RationalCorners (G : ℝ → ℝ) : Prop :=
  ∀ a : ℚ, (a:ℝ) ∈ Ioo (0:ℝ) 1 → ¬DifferentiableAt ℝ G (a:ℝ)

theorem support_of_identity {μ : Measure ℂ} [IsFiniteMeasure μ] {q : ℝ} {G : ℝ → ℝ}
    (h : PotentialIdentity μ q G) (hc : RationalCorners G) :
    ∀ x ∈ Icc (-1:ℝ) 1, (x:ℂ) ∈ μ.support := by
  have hp : Continuous point := by unfold point; fun_prop
  have hall : Ioo (0:ℝ) 1 ⊆ (fun a => (point a : ℂ)) ⁻¹' μ.support := by
    intro a ha
    by_contra hn
    have ho : IsOpen (Ioo (0:ℝ) 1 ∩ (fun b => (point b : ℂ)) ⁻¹' μ.supportᶜ) :=
      isOpen_Ioo.inter (Measure.isClosed_support.isOpen_compl.preimage
        (Complex.continuous_ofReal.comp hp))
    obtain ⟨b,hb,he⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨a,ha,hn⟩
    have hd := differentiable_U he (h _ hb).1
    apply hc b hb
    have hdp : DifferentiableAt ℝ point (b:ℝ) := by unfold point; fun_prop
    apply ((hd.comp (b:ℝ) hdp).const_mul q).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds hb] with y hy
    exact (h _ hy).2.symm
  intro x hx
  have hd := closure_minimal hall (Measure.isClosed_support.preimage
    (Complex.continuous_ofReal.comp hp))
  rw [closure_Ioo (by norm_num : (0:ℝ) ≠ 1)] at hd
  have hu : Real.arccos x / π ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Real.arccos_nonneg _) Real.pi_pos.le,
      (div_le_one Real.pi_pos).mpr (Real.arccos_le_pi _)⟩
  have hu' := hd hu
  simpa only [mem_preimage,point,mul_div_cancel₀ _ Real.pi_ne_zero,
    Real.cos_arccos hx.1 hx.2] using hu'

end XXZ.Step70

