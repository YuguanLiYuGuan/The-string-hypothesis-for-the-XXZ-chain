import AFNShift
/-! Simultaneous compact estimates for both end fields and the spectral variable. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1600000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Finset
open Q.Generic.ABA
open Step61.Site.Fusion

variable {T : Type} [TopologicalSpace T] {a g : T → ℝ} {V : T → ℂ}

namespace EndWeights


open StringsIX.Resonance.Opp
open Step61.Site.Fusion.Spin
variable [CompactSpace T]

theorem rat_bound (ha : Continuous a) (hg : Continuous g)
    (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) (M : ℕ) :
    let e (t : T) := RatEnds.mk (a t) (g t)
    let A := fun t s => AxPass.aOpen (AxPass.constRat (e t) M) (fun v => (e t).weight v 1 M)
          (fun v => (e t).weight v 0 M) (AxPass.swapRat M) s (V t)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖A t s 0‖ + ‖deriv (A t s) 0‖ ≤ C := by
  intro e A
  have ho : IsOpen {v : ℂ | v.re ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  refine shift_bound (F:=A) ho hV hv ?_ ?_
  · intro r hr hb

    have he (p : T × (Metric.closedBall (0:ℂ) r)) := hb p.1 p.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.2)
    have h0 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 := hV.comp continuous_fst
    have h1 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 + (p.2 : ℂ)/4 := by fun_prop
    have h2 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 - (p.2 : ℂ)/4 := by fun_prop
    have hw₁ := (rat (ha.comp continuous_fst) (hg.comp continuous_fst) h1 (fun p => (he p).1)).2
    have hw₀ := (rat (ha.comp continuous_fst) (hg.comp continuous_fst) h2 (fun p => (he p).2)).2
    have hc := (rat ha hg hV hv).1
    have hK := (((hc 0).mul (hc (M+1))).inv₀ (fun t =>
      mul_ne_zero ((e t).coeff_ne (hv t) 0) ((e t).coeff_ne (hv t) (M+1)))).comp
        (continuous_fst (Y:=Metric.closedBall (0:ℂ) r))
    rintro ⟨i,j,k,l,q,p⟩
    exact ((hK.mul (hw₁ 1 M i j)).mul (hw₀ 0 M k l)).mul
      (Inversion.Reorder.Linear.coeff_continuous h0 (fun t => hv t.1) j l (i,k) q p)
  · rintro t ⟨i,j,k,l,q,p⟩ z h₁ h₀
    have H₁ := (AxPass.rat_weight_analytic (e t) h₁ 1 M i j).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t+w/4) z by fun_prop)
    have H₀ := (AxPass.rat_weight_analytic (e t) h₀ 0 M k l).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t-w/4) z by fun_prop)
    dsimp only [A, AxPass.aOpen]
    exact ((H₁.const_mul _).mul H₀).mul_const _

#print axioms rat_bound

theorem sine_bound {α : ℝ} (ht : 0 < α) (ha : Continuous a) (hg : Continuous g)
    (hV : Continuous V) (hv : ∀ t, Real.sin (2*(V t).im) ≠ 0) (M : ℕ) :
    let e (t : T) := SineEnds.mk α (a t) (g t)
    let A := fun t s => AxPass.aOpen (AxPass.constSin (e t) M) (fun v => (e t).weight v 1 M)
          (fun v => (e t).weight v 0 M) (AxPass.swapSin (e t) M) s (V t)
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖A t s 0‖ + ‖deriv (A t s) 0‖ ≤ C := by
  intro e A
  have ho : IsOpen {v : ℂ | Real.sin (2*v.im) ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  refine shift_bound (F:=A) ho hV hv ?_ ?_
  · intro r hr hb

    have he (p : T × (Metric.closedBall (0:ℂ) r)) := hb p.1 p.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.2)
    have h0 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 := hV.comp continuous_fst
    have h1 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 + (p.2 : ℂ)/4 := by fun_prop
    have h2 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 - (p.2 : ℂ)/4 := by fun_prop
    have hw₁ := (sine α (ha.comp continuous_fst) (hg.comp continuous_fst) h1 (fun p => (he p).1)).2
    have hw₀ := (sine α (ha.comp continuous_fst) (hg.comp continuous_fst) h2 (fun p => (he p).2)).2
    have hc := (sine α ha hg hV hv).1
    have hK := (((hc 0).mul (hc (M+1))).inv₀ (fun t =>
      mul_ne_zero ((e t).coeff_ne (hv t) 0) ((e t).coeff_ne (hv t) (M+1)))).comp
        (continuous_fst (Y:=Metric.closedBall (0:ℂ) r))
    rintro ⟨i,j,k,l,q,p⟩
    have hη : Complex.sinh (α:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_sinh]
      exact Complex.ofReal_ne_zero.mpr (Real.sinh_pos_iff.mpr ht).ne'
    let e₀ := SineEnds.mk α 0 0
    have hi : e₀.η.im = 0 := Complex.ofReal_im _
    have hRR : ContinuousOn (fun v => Pass.coefficient (AxPass.swapSin e₀ M v) j l (i,k) q p)
        {v : ℂ | Real.sin (2*v.im) ≠ 0} := by
      refine continuousOn_iff_continuous_domRestrict.mpr (Pass.coefficient_continuous
        (R:=fun v : {v : ℂ | Real.sin (2*v.im) ≠ 0} => AxPass.swapSin e₀ M v) ?_ (fun v => ?_) j l (i,k) q p)
      · apply Pass.matrix_continuous M M (α:=fun _ => e₀.η) continuous_const
        unfold reflected
        fun_prop
      · refine Inversion.Reorder.Sine.trans_unit M M (show Complex.sinh e₀.η ≠ 0 from hη) hi ?_
        have h := v.2
        simpa [reflected,hi,two_mul] using h
    have hR := hRR.comp_continuous h0 (fun p => hv p.1)
    exact ((hK.mul (hw₁ 1 M i j)).mul (hw₀ 0 M k l)).mul hR
  · rintro t ⟨i,j,k,l,q,p⟩ z h₁ h₀
    have H₁ := (AxPass.sine_weight_analytic (e t) h₁ 1 M i j).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t+w/4) z by fun_prop)
    have H₀ := (AxPass.sine_weight_analytic (e t) h₀ 0 M k l).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t-w/4) z by fun_prop)
    dsimp only [A, AxPass.aOpen]
    exact ((H₁.const_mul _).mul H₀).mul_const _

#print axioms sine_bound

theorem plane_bound {α : ℝ} (ha : Continuous a) (hg : Continuous g)
    (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) (M : ℕ) :
    let e (t : T) := Ends.mk α (a t) (g t)
    let A := fun t s => edgeWeight (e t) M (V t) s
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t s, ‖A t s 0‖ + ‖deriv (A t s) 0‖ ≤ C := by
  intro e A
  have ho : IsOpen {v : ℂ | v.re ≠ 0} :=
    isOpen_ne_fun (by fun_prop) continuous_const
  refine shift_bound (F:=A) ho hV hv ?_ ?_
  · intro r hr hb

    have he (p : T × (Metric.closedBall (0:ℂ) r)) := hb p.1 p.2 (by simpa only [Metric.mem_closedBall,dist_zero_right] using p.2.2)
    have h0 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 := hV.comp continuous_fst
    have h1 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 + (p.2 : ℂ)/4 := by fun_prop
    have h2 : Continuous fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1 - (p.2 : ℂ)/4 := by fun_prop
    have hw₁ := (plane α (ha.comp continuous_fst) (hg.comp continuous_fst) h1 (fun p => (he p).1)).2
    have hw₀ := (plane α (ha.comp continuous_fst) (hg.comp continuous_fst) h2 (fun p => (he p).2)).2
    have hc := (plane α ha hg hV hv).1
    have hK := (((hc 0).mul (hc (M+1))).inv₀ (fun t =>
      mul_ne_zero ((e t).coeff_ne (hv t) 0) ((e t).coeff_ne (hv t) (M+1)))).comp
        (continuous_fst (Y:=Metric.closedBall (0:ℂ) r))
    rintro ⟨i,j,k,l,q,p⟩
    have hR : Continuous fun y : T × (Metric.closedBall (0:ℂ) r) => Pass.coefficient
        (Pass.crossed M M (Ends.mk α 0 0).η (V y.1+(Ends.mk α 0 0).η) (V y.1))
        j l (i,k) q p :=
      continuous_iff_continuousAt.mpr fun y =>
        (edge_coefficient_continuous (Ends.mk α 0 0) (hv y.1) j l (i,k) q p).comp (f:=fun p : T × (Metric.closedBall (0:ℂ) r) => V p.1) h0.continuousAt
    exact ((hK.mul (hw₁ 1 M i j)).mul (hw₀ 0 M k l)).mul hR
  · rintro t ⟨i,j,k,l,q,p⟩ z h₁ h₀
    have H₁ := (weight_analytic (e t) h₁ 1 M i j).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t+w/4) z by fun_prop)
    have H₀ := (weight_analytic (e t) h₀ 0 M k l).differentiableAt.comp z
      (show DifferentiableAt ℂ (fun w : ℂ => V t-w/4) z by fun_prop)
    change DifferentiableAt ℂ (fun w : ℂ => ((e t).coeff (V t) 0 * (e t).coeff (V t) (M+1))⁻¹ *
      (e t).weight (V t+w/4) 1 M i j * (e t).weight (V t-w/4) 0 M k l *
      Pass.coefficient (Pass.crossed M M (e t).η (V t+(e t).η) (V t)) j l (i,k) q p) z
    exact ((H₁.const_mul _).mul H₀).mul_const _

#print axioms plane_bound
end EndWeights
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
