import StringsIX.OppIXGeneralElement
import StringsIX.SplitIXDerIdentity

/-! The difference of logarithmic derivatives before cancelling either
fused eigenvalue. At fixed v = (ζ-Dη)/2 the two arguments move by ±z/4.
The derivative in v therefore has scale 2rL in SplitIX.difference.
The derivative in ζ has scale rL. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Matrix Finset Complex Filter
open scoped Topology
set_option maxHeartbeats 600000
open AnnalsGibbs.Q.Generic AnnalsGibbs.Gibbs.Bond Selection WithLp

variable {per : Bool} {L N : ℕ} {t b g : ℝ} {u : ℂ}
  {V : Frame L N} {f : Values L N} {a : Coeff L N}
open XXZ.StringsIX.SplitIX
variable {U : Set ℂ} {τ : ℂ → ℂ}

def factor (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (i : ℕ) (v : ℂ) :=
  spec per M L t b g τ v i

theorem den_analytic (hu : u.re ≠ 0) (per : Bool) (M L : ℕ) (t b g : ℝ) :
    AnalyticAt ℂ (den per M L t b g) u := by
  cases per
  · exact ((Ends.mk t b g).edge_analytic hu L 0).mul ((Ends.mk t b g).edge_analytic hu L (M+1))
  exact (Twisted.edge_analytic t b L 0 u).mul (Twisted.edge_analytic t b L (M+1) u)

theorem factors (hu : ∀ v ∈ U, v.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g : ℝ) :
    Factors U (factor per M L t b g τ 0) (factor per M L t b g τ 1) (den per M L t b g)
      (fun v => product per M L t b g v τ) :=
  ⟨fun v hv => (spec_analytic (hu v hv) ht per M L t b g 0).differentiableAt.differentiableWithinAt,
    fun v hv => (spec_analytic (hu v hv) ht per M L t b g 1).differentiableAt.differentiableWithinAt,
    fun v hv => (den_analytic (hu v hv) per M L t b g).differentiableAt.differentiableWithinAt,
    fun v hv => den_ne (hu v hv) per M L t b g,
    fun v _ => product_formula per M L t b g v τ⟩

private theorem scalar_deriv {A B : ℂ → ℂ} (ha : DifferentiableAt ℂ A u)
    (hb : DifferentiableAt ℂ B u) (H : ℂ) :
    deriv (fun z => B (u+z/4) * A (u-z/4) / H) 0 =
      (A u * deriv B u - deriv A u * B u) / (4*H) := by
  have h₁ : HasDerivAt (fun z : ℂ => u+z/4) (1/4) 0 :=
    ((hasDerivAt_id' (0:ℂ)).div_const 4).const_add u
  have h₂ : HasDerivAt (fun z : ℂ => u-z/4) (-(1/4)) 0 :=
    ((hasDerivAt_id' (0:ℂ)).div_const 4).const_sub u
  have hB := hb.hasDerivAt.comp_of_eq (0:ℂ) h₁ (by simp)
  have hA := ha.hasDerivAt.comp_of_eq (0:ℂ) h₂ (by simp)
  have h := ((hB.fun_mul hA).div_const H).deriv
  simp only [Function.comp_apply,zero_div,add_zero,sub_zero] at h
  rw [h]
  ring

theorem value_deriv (hu : u.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g : ℝ) :
    let A := factor per M L t b g τ 0
    let B := factor per M L t b g τ 1
    deriv (General.value per M L t b g u τ) 0 =
      (A u * deriv B u - deriv A u * B u) / (4*den per M L t b g u) :=
  scalar_deriv (spec_analytic hu ht per M L t b g 0).differentiableAt
    (spec_analytic hu ht per M L t b g 1).differentiableAt _

theorem difference_eq (hu : u.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g s : ℝ) :
    SplitIX.difference (2*s) (factor per M L t b g τ 0) (factor per M L t b g τ 1)
      (den per M L t b g) u = deriv (General.value per M L t b g u τ) 0 / (s:ℂ) := by
  rw [SplitIX.difference,value_deriv hu ht]
  push_cast
  ring

def scale (per : Bool) (L : ℕ) : ℝ := if per then L else 2*L

theorem scale_cast (per : Bool) (L : ℕ) : (scale per L : ℂ) = mult per * (L:ℂ) := by
  cases per <;> simp [scale,mult]

theorem scale_one_le (per : Bool) (hL : 0 < L) : 1 ≤ scale per L := by
  have h : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  cases per
  · change 1 ≤ 2 * (L:ℝ)
    linarith
  exact h

theorem difference_element (hn : sinh (I*t) ≠ 0) (hu : u.re ≠ 0) (hL : 0 < L)
    (hf : Fixed per L N t b g V f a) (M : ℕ) (i : Sector L N) (d : ℂ) :
    SplitIX.difference (2*scale per L) (factor per M L t b g (f i) 0) (factor per M L t b g (f i) 1)
      (den per M L t b g) u - d * product per M L t b g u (f i) =
      element V i (residual per M L t b g u d) / (mult per * L) := by
  rw [General.difference_eq hu (hf.analytic i),scale_cast,error_scaled hn hu hL hf]

theorem difference_imbalance (hu : u.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g s : ℝ) (hp : product per M L t b g u τ ≠ 0) :
    deriv (General.value per M L t b g u τ) 0 / (s:ℂ) =
      product per M L t b g u τ * Segment.Plane.Origin.imbalance s
        (factor per M L t b g τ 0) (factor per M L t b g τ 1) u := by
  rw [←General.difference_eq hu ht]
  exact (factors (U:={v : ℂ | v.re ≠ 0}) (fun _ h => h) ht per M L t b g).imbalance
    (z:=u) hu hp s

#print axioms XXZ.StringsIX.Resonance.Opp.General.den_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.General.factors
#print axioms XXZ.StringsIX.Resonance.Opp.General.value_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.General.difference_eq
#print axioms XXZ.StringsIX.Resonance.Opp.General.scale_cast
#print axioms XXZ.StringsIX.Resonance.Opp.General.scale_one_le
#print axioms XXZ.StringsIX.Resonance.Opp.General.difference_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.difference_imbalance
end XXZ.StringsIX.Resonance.Opp.General
end
