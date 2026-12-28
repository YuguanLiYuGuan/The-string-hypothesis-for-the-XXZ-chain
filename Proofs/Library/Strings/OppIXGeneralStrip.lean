import StringsIX.OppIXGeneralSplit

/-! Specialization to the variable ζ used for the strict strip in
thermal/04_inversion.tex. The convention in Twisted.start is D = M+2,
so the matrix level here is M+1. The product and the edge weights
are exactly those of Selection.periodic_result and Selection.open_result. -/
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
variable {U : Set ℂ} {τ : ℂ → ℂ} {ζ : ℂ} {phaseBit : Bool} {δ : ℝ}

def stripFactor (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (i : ℕ) (ζ : ℂ) :=
  factor per (M+1) L t b g τ i (Twisted.start M t ζ)

def stripDen (per : Bool) (M L : ℕ) (t b g : ℝ) (ζ : ℂ) :=
  den per (M+1) L t b g (Twisted.start M t ζ)

def stripProduct (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (ζ : ℂ) :=
  product per (M+1) L t b g (Twisted.start M t ζ) τ

theorem strip_off (hz : ζ.re ≠ 0) (M : ℕ) (t : ℝ) : (Twisted.start M t ζ).re ≠ 0 := by
  simp [Twisted.start,anisotropy,hz]

theorem start_derivative (M : ℕ) (t : ℝ) (ζ : ℂ) :
    HasDerivAt (Twisted.start M t) (1/2) ζ :=
  ((hasDerivAt_id' ζ).sub_const ((M+2:ℂ)*anisotropy t)).div_const 2

theorem strip_factors (hu : ∀ v ∈ U, v.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g : ℝ) :
    Factors U (stripFactor per M L t b g τ 0) (stripFactor per M L t b g τ 1)
      (stripDen per M L t b g) (stripProduct per M L t b g τ) := by
  have hf (i : ℕ) : DifferentiableOn ℂ (stripFactor per M L t b g τ i) U := by
    intro v hv
    exact ((spec_analytic (strip_off (hu v hv) M t) ht per (M+1) L t b g i).differentiableAt.comp v
      (start_derivative M t v).differentiableAt).differentiableWithinAt
  refine ⟨hf 0,hf 1,?_,fun v hv => den_ne (strip_off (hu v hv) M t) per (M+1) L t b g,
    fun v _ => product_formula per (M+1) L t b g (Twisted.start M t v) τ⟩
  intro v hv
  exact ((den_analytic (strip_off (hu v hv) M t) per (M+1) L t b g).differentiableAt.comp v
    (start_derivative M t v).differentiableAt).differentiableWithinAt

theorem strip_factor_derivative (hz : ζ.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g : ℝ) (i : ℕ) :
    deriv (stripFactor per M L t b g τ i) ζ =
      deriv (factor per (M+1) L t b g τ i) (Twisted.start M t ζ) * (1/2) :=
  ((spec_analytic (strip_off hz M t) ht per (M+1) L t b g i).differentiableAt.hasDerivAt.comp ζ
    (start_derivative M t ζ)).deriv

theorem strip_value_deriv (hz : ζ.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g : ℝ) :
    let A := stripFactor per M L t b g τ 0
    let B := stripFactor per M L t b g τ 1
    deriv (General.value per (M+1) L t b g (Twisted.start M t ζ) τ) 0 =
      (A ζ * deriv B ζ - deriv A ζ * B ζ) / (2*stripDen per M L t b g ζ) := by
  dsimp only
  rw [value_deriv (strip_off hz M t) ht,strip_factor_derivative hz ht,strip_factor_derivative hz ht]
  unfold stripFactor stripDen
  ring

theorem strip_difference (hz : ζ.re ≠ 0) (ht : ∀ v, AnalyticAt ℂ τ v)
    (per : Bool) (M L : ℕ) (t b g s : ℝ) :
    SplitIX.difference s (stripFactor per M L t b g τ 0) (stripFactor per M L t b g τ 1)
      (stripDen per M L t b g) ζ =
      deriv (General.value per (M+1) L t b g (Twisted.start M t ζ) τ) 0 / (s:ℂ) := by
  rw [SplitIX.difference,strip_value_deriv hz ht]
  ring

variable {M : ℕ}

theorem strip_difference_element
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hz : ζ ∈ Twisted.domain phaseBit δ) (hL : 0 < L)
    (hf : Fixed per L N t b g V f a) (i : Sector L N) (d : ℂ) :
    SplitIX.difference (scale per L) (stripFactor per M L t b g (f i) 0)
      (stripFactor per M L t b g (f i) 1) (stripDen per M L t b g) ζ -
        d * stripProduct per M L t b g (f i) ζ =
      element V i (residual per (M+1) L t b g (Twisted.start M t ζ) d) /
        (mult per * L) := by
  have hn : sinh (I*t) ≠ 0 := Twisted.sinh_ne hp
  rw [strip_difference hz.1 (hf.analytic i),scale_cast,stripProduct,
    error_scaled hn (strip_off hz.1 M t) hL hf]

/-- Adding the residual gives the B derivative and subtracting it
gives the A derivative. This identity is valid even if P vanishes. -/
theorem strip_split
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hz : ζ ∈ Twisted.domain phaseBit δ) (hL : 0 < L)
    (hf : Fixed per L N t b g V f a) (i : Sector L N) (d : ℂ) :
    let A := stripFactor per M L t b g (f i) 0
    let B := stripFactor per M L t b g (f i) 1
    let H := stripDen per M L t b g
    let P := stripProduct per M L t b g (f i)
    let s := scale per L
    let S := (deriv P ζ / (s:ℂ) + P ζ * SplitIX.scaled s H ζ) / 2
    let E := element V i (residual per (M+1) L t b g (Twisted.start M t ζ) d) / (mult per * L)
    weightedB s A B H ζ = S + d * P ζ + E ∧ weightedA s A B H ζ = S - d * P ζ - E := by
  have ha := strip_factors (U:={z : ℂ | z.re ≠ 0}) (fun _ h => h)
    (hf.analytic i) per M L t b g
  obtain ⟨hB,hA⟩ := ha.split (z:=ζ) (isOpen_ne_fun Complex.continuous_re continuous_const)
    hz.1 (scale per L)
  have he := strip_difference_element hp hz hL hf i d
  dsimp only
  rw [hB,hA,←he]
  constructor <;> ring

#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_off
#print axioms XXZ.StringsIX.Resonance.Opp.General.start_derivative
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_factors
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_factor_derivative
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_value_deriv
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_difference
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_difference_element
#print axioms XXZ.StringsIX.Resonance.Opp.General.strip_split
end XXZ.StringsIX.Resonance.Opp.General
end
