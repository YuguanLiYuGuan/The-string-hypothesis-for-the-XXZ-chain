import StringsIX.LapMeasure
import Mathlib.MeasureTheory.Function.Jacobian

/-! The cylindrical kernels in the common coordinate x = exp(P w).
Q is a right inverse of P. Only pointwise identities away from the
diagonal are needed, even when the source has atoms. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open MeasureTheory Set Filter Complex Metric
open scoped Topology ENNReal ContDiff
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 245000

variable {P Q : ℂ → ℂ} {x y : ℂ}

structure Projection (P Q : ℂ → ℂ) : Prop where
  rightInv : ∀ u, P (Q u) = u
  smooth : Differentiable ℝ (fun w => exp (P w))
  kernelLp : ContinuousKernel 1 (projectedKernel P)
  meas : JointlyMeasurable (projectedKernel P)

theorem sin_projection : Projection unwind (fun u => u * I) :=
  ⟨unwind_mul,by unfold unwind; fun_prop,sine_lp (by norm_num),sine_measurable⟩

theorem sinh_projection : Projection id id :=
  ⟨fun _ => rfl,by fun_prop,hyperbolic_lp (by norm_num),hyperbolic_measurable⟩

/-- Exceptional points in the rapidity plane still form a null set after
exponentiation. No smoothness of the principal logarithm at the cut is used. -/
theorem Projection.ae (hp : Projection P Q) {A : ℂ → Prop}
    (ha : ∀ᵐ w ∂volume, A w) : ∀ᵐ x ∂volume, A (Q (log x)) := by
  let s := {w | ¬ A w}
  let f := fun w => exp (P w)
  have hs : (volume : Measure ℂ) s = 0 := ae_iff.mp ha
  have hf : (volume : Measure ℂ) (f '' s) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hp.smooth.differentiableOn hs
  have he : ∀ᵐ x ∂volume, x ∉ f '' s := by simpa only [ae_iff,not_not] using! hf
  filter_upwards [he,Measure.ae_ne volume (0:ℂ)] with x hx hx'
  by_contra hn
  exact hx ⟨Q (log x),hn,by unfold f; rw [hp.rightInv,exp_log hx']⟩

theorem off_diagonal (ρ : FiniteMeasure (OnePoint ℂ)) :
    ∀ᵐ x : ℂ ∂volume, ∀ᵐ z ∂(ρ : Measure (OnePoint ℂ)), (x : OnePoint ℂ) ≠ z := by
  have hs : IsClosed {p : ℂ × OnePoint ℂ | (p.1 : OnePoint ℂ) = p.2} :=
    isClosed_eq (OnePoint.continuous_coe.comp continuous_fst) continuous_snd
  have h : MeasurableSet {p : ℂ × OnePoint ℂ | (p.1 : OnePoint ℂ) ≠ p.2} :=
    hs.isOpen_compl.measurableSet
  apply (Measure.ae_ae_comm h).mpr
  apply ae_of_all
  intro z
  induction z using OnePoint.rec with
  | infty => exact ae_of_all _ OnePoint.coe_ne_infty
  | coe y => simpa only [Ne,OnePoint.coe_eq_coe] using Measure.ae_ne volume y

theorem source_integrable {K : ℂ → Point → ℝ}
    (h : ContinuousKernel 1 K) (hk : JointlyMeasurable K)
    (ρ : FiniteMeasure (OnePoint ℂ)) :
    ∀ᵐ w ∂volume, Integrable (fun z => K w (chart z)) (ρ : Measure (OnePoint ℂ)) := by
  let m := (ρ : Measure (OnePoint ℂ))
  let f := fun p : OnePoint ℂ × ℂ => K p.2 (chart p.1)
  have hi : LocallyIntegrable f (m.prod volume) := by
    simpa only [add_zero] using product_local h hk ρ 0
  have hw (n : ℕ) : ∀ᵐ w ∂volume, w ∈ closedBall (0:ℂ) n →
      Integrable (fun z => K w (chart z)) m := by
    have hj : IntegrableOn f (univ ×ˢ closedBall (0:ℂ) n) (m.prod volume) :=
      hi.integrableOn_isCompact (isCompact_univ.prod (isCompact_closedBall _ _))
    rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hj
    exact (ae_restrict_iff' measurableSet_closedBall).mp hj.prod_left_ae
  filter_upwards [ae_all_iff.mpr hw] with w h'
  obtain ⟨n,hn⟩ := exists_nat_gt (dist w 0)
  exact h' n (mem_closedBall.mpr hn.le)

theorem plane_log (h : x ≠ y) :
    planeKernel x (Sum.inl y) = Real.log ‖x-y‖ - Real.log (1 + ‖y‖) := by
  rw [planeKernel,rootKernel,plane,planeSource]
  rw [norm_div,Complex.norm_ofNat,Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h))
    two_ne_zero,Real.log_div (by positivity) two_ne_zero]
  ring

def offset (z : OnePoint ℂ) : ℝ := z.elim 0
  (fun y => Real.log (1+‖y‖) - ((log y).re + |(log y).re|) / 2)

theorem Projection.kernel_eq (hp : Projection P Q)
    (hx : x ≠ 0) (z : OnePoint ℂ) (hz : (x : OnePoint ℂ) ≠ z) :
    projectedKernel P (Q (log x)) (chart z) - planeKernel x (chart z) +
      Real.log ‖x‖ / 2 = offset z := by
  induction z using OnePoint.rec with
  | infty =>
    change -((P (Q (log x))).re/2) - 0 + Real.log ‖x‖ / 2 = 0
    rw [hp.rightInv,Complex.log_re]
    ring
  | coe y =>
    have hy : x ≠ y := fun h => hz (congrArg OnePoint.some h)
    change projectedKernel P (Q (log x)) (.inl y) - planeKernel x (.inl y) +
      Real.log ‖x‖ / 2 = Real.log (1+‖y‖) - ((log y).re + |(log y).re|) / 2
    rw [projectedKernel,hp.rightInv,plane_log hy]
    split_ifs with h
    · subst y
      simp [Complex.log_re]
      ring
    have he := log_difference (log x) (log y) (by rw [exp_log hx,exp_log h]; exact sub_ne_zero.mpr hy)
    rw [exp_log hx,exp_log h,source,Complex.log_re x] at he
    linarith

def mass (ρ : FiniteMeasure (OnePoint ℂ)) := (ρ : Measure (OnePoint ℂ)).real univ
def shift (ρ : FiniteMeasure (OnePoint ℂ)) := ∫ z, offset z ∂(ρ : Measure (OnePoint ℂ))

theorem Projection.potential_eq (hp : Projection P Q) (ρ : FiniteMeasure (OnePoint ℂ)) :
    ∀ᵐ x ∂volume, limitPotential ρ (projectedKernel P) (Q (log x)) =
      limitPotential ρ planeKernel x - mass ρ / 2 * planeKernel x (.inl 0) + shift ρ := by
  have hi := hp.ae (source_integrable hp.kernelLp hp.meas ρ)
  have hj := source_integrable (rational_lp (by norm_num)) plane_measurable ρ
  filter_upwards [hi,hj,Measure.ae_ne volume (0:ℂ),off_diagonal ρ] with x h₁ h₂ hx hz
  let m := (ρ : Measure (OnePoint ℂ))
  have he : (∫ z, (projectedKernel P (Q (log x)) (chart z) - planeKernel x (chart z)) +
      Real.log ‖x‖ / 2 ∂m) = shift ρ := integral_congr_ae (hz.mono (hp.kernel_eq hx))
  have hi' : Integrable (fun z => projectedKernel P (Q (log x)) (chart z) -
      planeKernel x (chart z)) (ρ : Measure (OnePoint ℂ)) := h₁.sub h₂
  dsimp only [m] at he
  rw [integral_add hi' (integrable_const _),integral_sub h₁ h₂,
    integral_const,smul_eq_mul] at he
  rw [plane_log hx,norm_zero,add_zero,Real.log_one,sub_zero,← he]
  unfold limitPotential mass
  ring

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sin_projection
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.sinh_projection
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.ae
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.off_diagonal
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.source_integrable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.plane_log
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.kernel_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace.Projection.potential_eq
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
end
