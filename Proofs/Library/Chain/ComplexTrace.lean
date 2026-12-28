import InvertZ
import PhysicalPressure
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Finite-volume trace at complex magnetic field. The left boundary is
linear in exp w, since the initial occupation takes values zero and one.
An entire identity continues the real formula without changing the measure. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Classical Topology
namespace XXZ.AnnalsGibbs.Original

def complexLeft (b : ℝ) (w : ℂ) : H →L[ℂ] ℂ :=
  (2-Complex.exp w) • leftEnd b 0 + (Complex.exp w-1) • leftEnd b (Real.log 2)

theorem complexLeft_real (b z : ℝ) : complexLeft b z = leftEnd b z := by
  ext1 F
  let c : ℂ := 2 - Complex.exp z
  let d : ℂ := Complex.exp z - 1
  have hi (a : ℝ) : Integrable (fun s => (leftWeight b a s : ℂ) * F s) siteLaw :=
    ((leftWeight_memLp b a).ofReal (K := ℂ)).integrable_mul (Lp.memLp F)
  change c * leftEnd b 0 F + d * leftEnd b (Real.log 2) F = _
  rw [leftEnd_apply,leftEnd_apply,leftEnd_apply,← integral_const_mul,← integral_const_mul,
    ← integral_add ((hi _).const_mul c) ((hi _).const_mul d)]
  refine integral_congr_ae (.of_forall fun s => ?_)
  dsimp only
  by_cases hs : s.1 = empty ∧ legal s
  · cases hn : s.2.2 <;>
      simp [leftWeight,hs,hn,c,d,Real.exp_log (by norm_num : (0:ℝ) < 2),
        ← Complex.ofReal_exp] <;> ring
  · simp [leftWeight,hs]

theorem analytic_left (b : ℝ) (w : ℂ) : AnalyticAt ℂ (complexLeft b) w := by
  unfold complexLeft
  fun_prop

theorem apply_analytic {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G] {f : ℂ → E →L[ℂ] G}
    {v : ℂ → E} {z : ℂ} (hf : AnalyticAt ℂ f z) (hv : AnalyticAt ℂ v z) :
    AnalyticAt ℂ (fun w => f w (v w)) z :=
  ((ContinuousLinearMap.id ℂ (E →L[ℂ] G)).analyticAt_bilinear _).comp₂ hf hv

def complexPath (b Δ : ℝ) (n : ℕ) (w : ℂ) :=
  Complex.exp (-w * ((n+1:ℕ):ℂ) / 2) *
    complexLeft b w ((oneStep b Δ w ^ n) rightEnd)

theorem analytic_path (b Δ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (complexPath b Δ n) univ := by
  intro w _
  refine AnalyticAt.mul (show AnalyticAt ℂ (fun w : ℂ =>
    Complex.exp (-w * ((n+1:ℕ):ℂ) / 2)) w by fun_prop) ?_
  exact apply_analytic (analytic_left b w) (apply_analytic
    ((oneStep_analytic_field b Δ w).pow n) analyticAt_const)

theorem complex_path_real (b Δ z : ℝ) (n : ℕ) :
    complexFreeZ b Δ (n+1) z = complexPath b Δ n z := by
  rw [complexFreeZ_real,physical_trace b Δ z n,complexPath,complexLeft_real,
    Complex.ofReal_exp]
  push_cast
  rfl

theorem complex_trace (b Δ : ℝ) (n : ℕ) :
    complexFreeZ b Δ (n+1) = complexPath b Δ n := by
  apply (complexFreeZ_analytic b Δ _).eq_of_frequently_eq (z₀ := (0:ℂ))
    (analytic_path b Δ n)
  have h : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
    rw [← Complex.ofReal_zero]
    exact Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ hx => by simpa using hx)
  exact fun hn => (h.eventually hn).exists.elim fun z hz => hz (complex_path_real b Δ z n)

end XXZ.AnnalsGibbs.Original
