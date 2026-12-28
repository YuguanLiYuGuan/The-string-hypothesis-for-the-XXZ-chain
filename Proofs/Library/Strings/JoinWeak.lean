import StringsIX.JoinIntegration
import StringsIX.JoinPairing

/-! Weak directional derivatives of all three potentials, with arbitrary
translations, even for measures charging either cylindrical endpoint.
For each source the singular points lie in one countable set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

open Set
variable {K H : ℂ → Point → ℝ} {v : ℂ}

def OffCountable (K H : ℂ → Point → ℝ) (v : ℂ) : Prop :=
  ∀ z : Point, ∃ s : Set ℂ, s.Countable ∧ ∀ w ∉ s,
    HasDerivAt (fun t : ℝ => K (w+(t:ℂ)*v) z) (H w z) 0

theorem plane_countable (v : ℂ) : OffCountable planeKernel (planeDifferential v) v := by
  intro z
  rcases z with z|⟨⟩
  · exact ⟨{z},countable_singleton _,fun w hw =>
      plane_derivative _ _ _ (fun h => hw (Sum.inl.inj h).symm)⟩
  exact ⟨∅,countable_empty,fun _ _ => plane_derivative _ _ _ (by simp)⟩

theorem cylinder_countable {P : ℂ → ℂ} {e : ℂ} (he : e ≠ 0) (hp : ∀ w, P w = w*e)
    (v : ℂ) : OffCountable (projectedKernel P) (differential P v) v := by
  have hl (x y t : ℂ) : P (x+t*y) = P x+t*P y := by simp [hp,add_mul,mul_assoc]
  intro z
  refine ⟨{w | z = project P w},?_,fun w hw => cylinder_derivative hl v w z hw⟩
  rcases z with z|⟨⟩
  · let u : ℤ → ℂ := fun j => (log z + j*(2*Real.pi*I))/e
    apply (countable_range u).mono
    intro w hw
    have h : exp (P w) = z := (Sum.inl.inj hw).symm
    have hn : z ≠ 0 := h ▸ exp_ne_zero _
    obtain ⟨j,hj⟩ := exp_eq_exp_iff_exists_int.mp (h.trans (exp_log hn).symm)
    exact ⟨j,by unfold u; rw [← hj,hp,mul_div_cancel_right₀ _ he]⟩
  simp [project]

theorem OffCountable.weak (hc : OffCountable K H v)
    (hk : ContinuousKernel 1 K) (hh : ContinuousKernel 1 H)
    (a : ℂ) (z : OnePoint ℂ) :
    WeakDerivative v (fun w => K (w+a) (chart z)) (fun w => H (w+a) (chart z)) := by
  obtain ⟨s,hs,hd⟩ := hc (chart z)
  have hf := locally_integrable_of_windows (kernel_mem hk a z)
  have hg := locally_integrable_of_windows (kernel_mem hh a z)
  refine ⟨hf,hg,?_⟩
  intro ψ hψ hψc
  have ht : Continuous (fun w => (fderiv ℝ ψ w) v) :=
    (hψ.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hi : Function.Injective (fun w : ℂ => w + a) :=
    fun _ _ h => add_right_cancel h
  refine parts (f:=fun w => K (w+a) (chart z)) (f':=fun w => H (w+a) (chart z))
    (g:=ψ) (g':=fun w => (fderiv ℝ ψ w) v) (v:=v)
    (hg.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc)
    (hf.integrable_smul_right_of_hasCompactSupport ht (hψc.fderiv_apply ℝ v))
    (hf.integrable_smul_right_of_hasCompactSupport hψ.continuous hψc)
    (hs.preimage hi) ?_ ?_
  · intro w hw
    have he (t : ℝ) : w + t • v + a = w + a + (t:ℂ)*v := by
      rw [add_right_comm,Complex.real_smul]
    unfold HasLineDerivAt
    simp_rw [he]
    exact hd _ hw
  exact fun w => ((hψ.differentiable (by norm_num)) w).hasFDerivAt.hasLineDerivAt v

/-- The Lᵖ representatives of both a potential and its weak derivative
exist on every closed observation disk. No assumption on the support or
atomic part of the source measure is needed. -/
def WeakPotential (K H : ℂ → Point → ℝ) (v : ℂ) : Prop :=
  ∀ (ν : FiniteMeasure (OnePoint ℂ)) (a : ℂ),
    WeakDerivative v (fun w => limitPotential ν K (w+a)) (fun w => limitPotential ν H (w+a)) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → p < 2 → ∀ R : ℝ,
      MemLp (fun w => limitPotential ν K (w+a)) p (window R) ∧
      MemLp (fun w => limitPotential ν H (w+a)) p (window R)

theorem OffCountable.potential (hc : OffCountable K H v)
    (hm : JointlyMeasurable K) (hj : JointlyMeasurable H)
    (hk : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p K)
    (hh : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p H) :
    WeakPotential K H v := by
  intro ν a
  have hk₁ := hk 1 (by norm_num)
  have hh₁ := hh 1 (by norm_num)
  refine ⟨weak_average hk₁ hm hh₁ hj ν a (hc.weak hk₁ hh₁ a),?_⟩
  intro p hp hq R
  have : Fact (1 ≤ p) := ⟨hp⟩
  exact ⟨potential_mem (hk p hq) hm ν a R,potential_mem (hh p hq) hj ν a R⟩

theorem plane_weak (v : ℂ) : WeakPotential planeKernel (planeDifferential v) v :=
  (plane_countable v).potential plane_measurable (planeDifferential_measurable v)
    (fun _ _ hp => rational_lp hp) (fun _ _ hp => rational_differential hp v)

theorem sine_weak (v : ℂ) : WeakPotential (projectedKernel unwind) (differential unwind v) v :=
  (cylinder_countable (P:=unwind) (neg_ne_zero.mpr I_ne_zero) (by simp [unwind]) v).potential
    sine_measurable (differential_measurable (by unfold unwind; fun_prop) v)
    (fun _ _ hp => sine_lp hp) (fun _ _ hp => sine_differential hp v)

theorem hyperbolic_weak (v : ℂ) : WeakPotential (projectedKernel id) (differential id v) v :=
  (cylinder_countable (P:=id) one_ne_zero (by simp) v).potential
    hyperbolic_measurable (differential_measurable continuous_id v)
    (fun _ _ hp => hyperbolic_lp hp) (fun _ _ hp => hyperbolic_differential hp v)

theorem WeakPotential.finite (h : WeakPotential K H v) (μ : Measure Point)
    (hm : IsFiniteMeasure μ) (a : ℂ) :
    WeakDerivative v (fun w => ∫ z, K (w+a) z ∂μ) (fun w => ∫ z, H (w+a) z ∂μ) ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → p < 2 → ∀ R : ℝ,
      MemLp (fun w => ∫ z, K (w+a) z ∂μ) p (window R) ∧
      MemLp (fun w => ∫ z, H (w+a) z ∂μ) p (window R) := by
  have he (F : ℂ → Point → ℝ) :
      (fun w => limitPotential (onSphere μ hm) F (w+a)) =
      (fun w => ∫ z, F (w+a) z ∂μ) := funext fun w => sphere_integral hm (F (w+a))
  have hν := h (onSphere μ hm) a
  rw [he K,he H] at hν
  exact hν

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.plane_countable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.cylinder_countable
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.OffCountable.weak
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.OffCountable.potential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.plane_weak
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.sine_weak
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.hyperbolic_weak
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.WeakPotential.finite
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
