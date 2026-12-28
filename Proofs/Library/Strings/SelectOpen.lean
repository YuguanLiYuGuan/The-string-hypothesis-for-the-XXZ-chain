import StringsIX.SelectSamples
import StringsIX.SelectIntegral

/-! The open-chain measure counts both lifts at each finite index
and two endpoint entries per missing degree. In particular a
coincidence of the two lifts never removes a term. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory
variable {M L : ℕ} {t b d : ℝ}

def both {k : ℕ} (u : Fin k → ℂ) : Fin k ⊕ Fin k → ℂ :=
  Sum.elim u (fun i => -u i)

def OpenMeasure (L M : ℕ) (q : Fin (M+1) → ℂ) (Q F : ℂ → ℂ)
    (π : ℂ → Point) (a b : Point) (G : ℂ → Point → ℝ) : Prop :=
  let k := (ordinary q).natDegree
  ∃ u : Fin k → ℂ, k ≤ M ∧ 2*k+2*(M-k) = 2*M ∧
    (∀ x, (ordinary q).eval x = (ordinary q).leadingCoeff * ∏ i, (x-F (u i)^2)) ∧
    (∀ w, Q w = (ordinary q).leadingCoeff * ∏ i, (F (w-u i) * F (w+u i))) ∧
    PotentialIdentity L M 2 Q G
      (rootMeasure 2 L (positions (both u) π a b (M-k) (M-k)))

theorem Lifts.integral {F Q : ℂ → ℂ} {q : Fin (M+1) → ℂ}
    (h : Lifts F) (hL : 0 < L) (hn : Q ≠ 0)
    (he : ∀ w, Q w = (ordinary q).eval (F w ^ 2)) (c : ℂ → ℝ)
    (π : ℂ → Point) (a b : Point) (G : ℂ → Point → ℝ)
    (hπ : ∀ w u, G w (π u) = rootKernel F c w u)
    (hab : ∀ w, G w b = -(G w a)) :
    OpenMeasure L M q Q F π a b G := by
  obtain ⟨u,C,hk,hm,hu,hf,hl⟩ := h.potential hn he c
  refine ⟨u,hk,hm,hu,hf,of_positions (C:=C) zero_lt_two hL (both u) π a b ?_ ?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin]
    omega
  intro w hw
  rw [hl w hw,pairSum,Finset.sum_add_distrib,Fintype.sum_sum_type,hab]
  simp only [both,Sum.elim_inl,Sum.elim_inr,hπ]
  ring

theorem hyperbolic_open_measure {q : Fin (M+1) → ℂ} {τ : ℂ → ℂ}
    (hL : 0 < L) (hn : (Q.openEnds L M sinh cosh τ (I*t) b d).RealSolution q) :
    OpenMeasure L M q ((Q.openEnds L M sinh cosh τ (I*t) b d).eval q) hyperbolic
      (project id) origin infinity (projectedKernel id) :=
  hyperbolic_lifts.integral hL hn.1 (open_expansion sinh q L cosh τ (I*t) b d) source
    (project id) origin infinity (projectedKernel id) (project_eval id)
    (fun w => by rw [project_zero,project_infinity])

theorem sine_open_measure {q : Fin (M+1) → ℂ} {τ : ℂ → ℂ}
    (hL : 0 < L) (hn : (Q.openEnds L M sin cos τ (I*t) b d).RealSolution q) :
    OpenMeasure L M q ((Q.openEnds L M sin cos τ (I*t) b d).eval q) circular
      (project unwind) origin infinity (projectedKernel unwind) :=
  circular_lifts.integral hL hn.1 (open_expansion sin q L cos τ (I*t) b d) sineSource
    (project unwind) origin infinity (projectedKernel unwind) project_sine
    (fun w => by rw [project_zero,project_infinity])

theorem rational_open_measure {q : Fin (M+1) → ℂ} {τ : ℂ → ℂ}
    (hL : 0 < L) (hn : (Q.openEnds L M id (fun _ => 1) τ I b d).RealSolution q) :
    OpenMeasure L M q ((Q.openEnds L M id (fun _ => 1) τ I b d).eval q) plane
      planePoint infinity infinity planeKernel :=
  plane_lifts.integral hL hn.1 (open_expansion id q L (fun _ => 1) τ I b d) planeSource
    planePoint infinity infinity planeKernel (fun _ _ => rfl) (fun _ => neg_zero.symm)

theorem Fixed.open_measure {B : Frame L M} {f : Values L M} {q : Coeff L M}
    (h : Fixed false L M t b d B f q) (hL : 0 < L) (i : Sector L M) :
    OpenMeasure L M (q i) (polynomial false L M t b d f q i) hyperbolic
      (project id) origin infinity (projectedKernel id) :=
  hyperbolic_open_measure (t:=t) (b:=b) (d:=d) (τ:=f i) hL (h i).2

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Lifts.integral
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.hyperbolic_open_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_open_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_open_measure
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.open_measure
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
