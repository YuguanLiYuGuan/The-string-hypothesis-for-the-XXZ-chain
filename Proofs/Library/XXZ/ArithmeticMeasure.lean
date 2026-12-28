import XXZ.ArithmeticResultant
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Filter Polynomial
open scoped Topology ENNReal BoundedContinuousFunction
noncomputable section
namespace XXZ.Arithmetic

/-! The empirical measure puts weight 1/M at α/2 for each root α,
including repeated roots, in the integral coordinate X = 2Δ. -/

def rootSum (s : Multiset ℂ) : Measure ℂ :=
  (s.map (fun z => Measure.dirac (z / 2))).sum

theorem rootSum_univ (s : Multiset ℂ) : rootSum s Set.univ = s.card := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    simp [rootSum] at ih ⊢
    rw [ih, add_comm]

theorem integral_rootSum (s : Multiset ℂ) (f : ℂ →ᵇ ℝ) :
    ∫ z, f z ∂rootSum s = (s.map (fun z => f (z / 2))).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    have : IsFiniteMeasure (rootSum s) := ⟨by rw [rootSum_univ]; simp⟩
    rw [show rootSum (z ::ₘ s) = Measure.dirac (z / 2) + rootSum s by simp [rootSum],
        integral_add_measure (f.integrable _) (f.integrable _), integral_dirac, ih,
        Multiset.map_cons, Multiset.sum_cons]

def rootLaw (P : ℤ[X]) (h : 0 < P.natDegree) : ProbabilityMeasure ℂ :=
  ⟨(P.natDegree : ℝ≥0∞)⁻¹ • rootSum (polyC P).roots, ⟨by
    rw [smul_apply, rootSum_univ, card_roots_polyC, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast h.ne') (by simp)⟩⟩

theorem integral_rootLaw (P : ℤ[X]) (h : 0 < P.natDegree) (f : ℂ →ᵇ ℝ) :
    ∫ z, f z ∂(rootLaw P h : Measure ℂ) =
    ((polyC P).roots.map (fun z => f (z/2))).sum / P.natDegree := by
  change ∫ z, f z ∂((P.natDegree : ℝ≥0∞)⁻¹ • rootSum (polyC P).roots) = _
  rw [integral_smul_measure, integral_rootSum, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    smul_eq_mul, div_eq_mul_inv, mul_comm]

def rate (P : ℤ[X]) : ℝ := Real.log ‖(polyC P).leadingCoeff‖ / P.natDegree

/-- The sequence may have already been restricted to a subsequence. -/
structure RootLimit (P : ℕ → ℤ[X]) (μ : ProbabilityMeasure ℂ) : Prop where
  positive : ∀ n, 0 < (P n).natDegree
  radiusBound : ∃ R : ℝ, 0 < R ∧ ∀ n, ∀ z ∈ (polyC (P n)).roots, ‖z/2‖ ≤ R
  small : Tendsto (fun n => rate (P n)) atTop (𝓝 0)
  weak : Tendsto (fun n => rootLaw (P n) (positive n)) atTop (𝓝 μ)

def NoRealRoots (P : ℤ[X]) : Prop :=
  ∀ z ∈ (polyC P).roots, z.im ≠ 0

variable {P : ℕ → ℤ[X]} {μ : ProbabilityMeasure ℂ}

theorem RootLimit.integrals (d : RootLimit P μ) (f : ℂ →ᵇ ℝ) :
    Tendsto (fun n => ((polyC (P n)).roots.map (fun z => f (z/2))).sum / (P n).natDegree)
      atTop (𝓝 (∫ z, f z ∂(μ : Measure ℂ))) := by
  have h := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp d.weak f
  simp only [integral_rootLaw] at h
  exact h


theorem rootSum_null {s : Multiset ℂ} {U : Set ℂ} (hU : MeasurableSet U)
    (h : ∀ z ∈ s, z / 2 ∉ U) : rootSum s U = 0 := by
  induction s using Multiset.induction_on with
  | empty => simp [rootSum]
  | cons z s ih =>
    rw [show rootSum (z ::ₘ s) = Measure.dirac (z / 2) + rootSum s by simp [rootSum],
      add_apply, Measure.dirac_apply' _ hU, Set.indicator_of_notMem
        (h z (Multiset.mem_cons_self _ _)), zero_add]
    exact ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))

theorem RootLimit.ae_le (d : RootLimit P μ) (f : ℂ → ℝ) (hf : Continuous f) {C : ℝ}
    (hu : ∀ n, ∀ z ∈ (polyC (P n)).roots, f (z/2) ≤ C) :
    ∀ᵐ z ∂(μ : Measure ℂ), f z ≤ C := by
  let U := {z | C < f z}
  have op : IsOpen U := isOpen_lt continuous_const hf
  have h0 (n : ℕ) : (rootLaw (P n) (d.positive n) : Measure ℂ) U = 0 := by
    change ((_ : ℝ≥0∞) • rootSum (polyC (P n)).roots) U = 0
    rw [smul_apply, rootSum_null op.measurableSet
      (fun z hz => not_lt.mpr (hu n z hz)), smul_zero]
  have l := ProbabilityMeasure.le_liminf_measure_open_of_tendsto d.weak op
  have zero : (μ : Measure ℂ) U = 0 := by
    simp only [h0, liminf_const] at l
    exact nonpos_iff_eq_zero.mp l
  rw [ae_iff]
  simpa only [not_le] using zero

theorem RootLimit.bounded (d : RootLimit P μ) (f : ℂ → ℝ) (hf : Continuous f) :
    ∃ C : ℝ, 1 ≤ C ∧ (∀ n, ∀ z ∈ (polyC (P n)).roots, f (z/2) ≤ C) ∧
      ∀ᵐ z ∂(μ : Measure ℂ), f z ≤ C := by
  obtain ⟨R, _, hR⟩ := d.radiusBound
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hf.continuousOn
  have ub (n : ℕ) (z : ℂ) (hz : z ∈ (polyC (P n)).roots) : f (z/2) ≤ max 1 b :=
    le_max_of_le_right (hb ⟨z/2, by simpa [Metric.mem_closedBall] using hR n z hz, rfl⟩)
  exact ⟨_, le_max_left _ _, ub, d.ae_le f hf ub⟩

end XXZ.Arithmetic

