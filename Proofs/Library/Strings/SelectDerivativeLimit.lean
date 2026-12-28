import StringsIX.SelectSineLimits
import StringsIX.SelectGradient
import StringsIX.SelectFiniteDerivative

/-! Lᵖ limits of the classical directional derivatives of the
empirical potentials. The target is the integral of the derivative
kernel. No interchange of differentiation with the limiting measure
is assumed or asserted. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set
open scoped Topology
set_option maxHeartbeats 1750000


open Complex
open scoped ENNReal

def DerivativeLimit (K H : ℂ → Point → ℝ) (v : ℂ)
    (μ : ℕ → Measure Point) (ν : FiniteMeasure (OnePoint ℂ)) : Prop :=
  ∀ p : ℝ≥0∞, 1 ≤ p → p < 2 → ∀ R : ℝ, ∀ u : ℕ → ℂ, ∀ a : ℂ,
    Tendsto u atTop (𝓝 a) →
    Tendsto (fun n => eLpNorm
      ((fun w => deriv (fun t : ℝ => ∫ y, K (w + u n + (t:ℂ)*v) y ∂μ n) 0) -
       (fun w => limitPotential ν H (w+a))) p (window R)) atTop (𝓝 0)

def Atomic (μ : ℕ → Measure Point) : Prop :=
  ∀ n, ∃ (ι : Type) (_inst : Fintype ι) (r L : ℕ) (z : ι → Point), μ n = rootMeasure r L z

variable {μ : ℕ → Measure Point} {ν : FiniteMeasure (OnePoint ℂ)} {v : ℂ}

theorem derivative_limit {K H : ℂ → Point → ℝ}
    (ha : Atomic μ) (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν))
    (hd : DerivativeKernel K H v) (hj : JointlyMeasurable H)
    (hc : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p H) :
    DerivativeLimit K H v μ ν := by
  intro p hp hq R u a hu
  have : Fact (1 ≤ p) := ⟨hp⟩
  apply ((hc p hq).limit hj hm hw hu R).congr'
  refine Eventually.of_forall fun n => ?_
  apply eLpNorm_congr_ae
  refine EventuallyEq.sub ?_ EventuallyEq.rfl
  obtain ⟨ι,hι,r,L,z,hz⟩ := ha n
  have hv := hd.empirical r L z (u n)
  have he : (fun w => ∫ y, H (w+u n) y ∂μ n) =ᵐ[volume]
      fun w => deriv (fun t : ℝ => ∫ y, K (w+u n+(t:ℂ)*v) y ∂μ n) 0 := by
    rw [hz]
    filter_upwards [hv] with w h using h.deriv.symm
  exact he.filter_mono ae_restrict_le

theorem all_derivative_limits (ha : Atomic μ) (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν)) (v : ℂ) :
    DerivativeLimit (projectedKernel id) (differential id v) v μ ν ∧
    DerivativeLimit (projectedKernel unwind) (differential unwind v) v μ ν ∧
    DerivativeLimit planeKernel (planeDifferential v) v μ ν := by
  refine ⟨derivative_limit ha hm hw (hyperbolic_derivative_kernel v)
    (differential_measurable continuous_id v) (fun _ _ h => hyperbolic_differential h v),
    derivative_limit ha hm hw (sine_derivative_kernel v)
      (differential_measurable (by unfold unwind; fun_prop) v) (fun _ _ h => sine_differential h v),
    derivative_limit ha hm hw (rational_derivative_kernel v)
      (planeDifferential_measurable v) (fun _ _ h => rational_differential h v)⟩

theorem empirical_derivative_limits {L M : ℕ → ℕ} {per : Bool}
    (ha : ∀ n, Empirical per (L n) (M n) (μ n)) (hm : ∀ n, IsFiniteMeasure (μ n))
    (hw : Tendsto (fun n => onSphere (μ n) (hm n)) atTop (𝓝 ν)) (v : ℂ) :
    DerivativeLimit (projectedKernel id) (differential id v) v μ ν := by
  have ht : Atomic μ := by
    intro n
    cases per
    · obtain ⟨r,j,u,_,h⟩ := ha n
      exact ⟨_,_,_,_,_,h⟩
    obtain ⟨r,j,k,u,_,h⟩ := ha n
    exact ⟨_,_,_,_,_,h⟩
  exact (all_derivative_limits ht hm hw v).1

open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy

theorem Selected.all_limits {L M : ℕ → ℕ} {k s : ℕ} {t c : ℝ} {b d : ℕ → ℝ} {per : Bool}
    (S : ∀ n, Selected per (L n) (M n) k s t (b n) (d n))
    (hc : Tendsto (fun n => (M n:ℝ)/L n) atTop (𝓝 c))
    (i : ∀ n, Sector (L n) (M n)) :
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n => onSphere ((S (σ n)).μ (i (σ n)))
        ((S (σ n)).potential (i (σ n))).1) atTop (𝓝 ν) ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      LocalLimits (projectedKernel id) (fun n => (S (σ n)).μ (i (σ n))) ν ∧
      ∀ v : ℂ, DerivativeLimit (projectedKernel id) (differential id v) v
        (fun n => (S (σ n)).μ (i (σ n))) ν := by
  obtain ⟨ν,σ,hσ,hw,hm,hv⟩ := Selected.limits S hc i
  refine ⟨ν,σ,hσ,hw,hm,hv,?_⟩
  exact empirical_derivative_limits (L:=L ∘ σ) (M:=M ∘ σ) (per:=per)
    (fun n => (S (σ n)).roots (i (σ n))) (fun n => ((S (σ n)).potential (i (σ n))).1) hw

theorem SineMeasures.derivatives {m : ℕ → ℕ} {α φ : ℝ} {τ : Ends.Values m}
    {q : ∀ n, Coeff n (m n)} {ρ : ∀ n, Sector n (m n) → Measure Point}
    (h : SineMeasures α φ τ q ρ) {L : ℕ → ℕ} (hL : ∀ n, 0 < L n)
    (i : ∀ n, Sector (L n) (m (L n)))
    (hw : Tendsto (fun n => onSphere (ρ (L n) (i n))
      (h (L n) (hL n) (i n)).2.1) atTop (𝓝 ν)) (v : ℂ) :
    DerivativeLimit (projectedKernel unwind) (differential unwind v) v
      (fun n => ρ (L n) (i n)) ν := by
  have ht : Atomic (fun n => ρ (L n) (i n)) := by
    intro n
    obtain ⟨r,j,k,u,_,he⟩ := (h (L n) (hL n) (i n)).1
    exact ⟨_,_,_,_,_,he⟩
  exact (all_derivative_limits ht (fun n => (h (L n) (hL n) (i n)).2.1) hw v).2.1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Selected.all_limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineMeasures.derivatives
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.derivative_limit
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.all_derivative_limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.empirical_derivative_limits
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
