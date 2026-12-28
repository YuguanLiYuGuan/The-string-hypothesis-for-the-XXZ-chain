import XXZ.PhaseThreeCountFibre
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Distributions.Gaussian.Real

/-! Weak convergence of the branch levels from the characteristic
functions. We use the characteristic function of the real Gaussian
and Lévy's convergence theorem as proved in Mathlib. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace XXZ.PhaseThreeCount.Fibres

variable {n s : ℕ}

def centeredLevel (D : Fibres n s) (b : D.branch 0) : ℝ :=
  ((D.level b : ℝ) - n/(s:ℝ)^2) / Real.sqrt n

theorem card_pos (D : Fibres n s) : 0 < Fintype.card (D.branch 0) := by
  rw [D.degree 0 (Nat.zero_le _),zero_mul,tsub_zero]
  exact Nat.choose_pos (by omega)

def centeredLaw (D : Fibres n s) : ProbabilityMeasure ℝ :=
  ⟨(Fintype.card (D.branch 0) : ℝ≥0∞)⁻¹ •
      ∑ b : D.branch 0, Measure.dirac (D.centeredLevel b), ⟨by
    rw [smul_apply, sum_apply]
    simp only [measure_univ, sum_const,card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast D.card_pos.ne') (by simp)⟩⟩

theorem centered_char (D : Fibres n s) (t : ℝ) :
    charFun (D.centeredLaw : Measure ℝ) t =
    (∑ b : D.branch 0, Complex.exp (t * Complex.I *
      ((D.level b : ℂ) - n/(s:ℂ)^2) / ↑(Real.sqrt n))) / Fintype.card (D.branch 0) := by
  rw [charFun_apply_real]
  change ∫ x : ℝ, _ ∂((Fintype.card (D.branch 0) : ℝ≥0∞)⁻¹ •
      ∑ b : D.branch 0, Measure.dirac (D.centeredLevel b)) = _
  rw [integral_smul_measure,integral_finsetSum_measure
      (μ := fun b : D.branch 0 => Measure.dirac (D.centeredLevel b))
      (f := fun x : ℝ => Complex.exp (t*x*Complex.I)) (fun _ _ => integrable_dirac (by simp)),
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,div_eq_mul_inv,mul_comm]
  simp only [integral_dirac,centeredLevel,Complex.ofReal_div,Complex.ofReal_sub,
    Complex.ofReal_inv,Complex.ofReal_pow, Complex.ofReal_natCast]
  refine congrArg (fun w : ℂ => w * _) ?_
  refine sum_congr rfl fun b _ => ?_
  congr 1
  ring

def variance (s : ℕ) : ℝ≥0 := Real.toNNReal (((s:ℝ)^2-1)/(3*(s:ℝ)^4))

theorem normal_of_characteristic (hs : 0 < s) (D : ∀ n, Fibres n s)
    (h : ∀ z : ℂ, z.re = 0 → Tendsto (fun n =>
      (∑ b : (D n).branch 0, Complex.exp (z * (((D n).level b : ℂ) - n/(s:ℂ)^2) /
        ↑(Real.sqrt n))) / Fintype.card ((D n).branch 0)) atTop
        (𝓝 (Complex.exp (z^2 * ((s:ℂ)^2 - 1) / (6 * (s:ℂ)^4))))) :
    Tendsto (fun n => (D n).centeredLaw) atTop
      (𝓝 (⟨gaussianReal 0 (variance s),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
  intro t
  simp only [centered_char,ProbabilityMeasure.coe_mk,charFun_gaussianReal]
  have hp : (1:ℝ) ≤ s := by exact_mod_cast hs
  have hv : (variance s : ℝ) = ((s:ℝ)^2-1)/(3*(s:ℝ)^4) :=
    Real.coe_toNNReal _ (div_nonneg (by nlinarith) (by positivity))
  convert h (t * Complex.I) (by simp) using 3
  simp only [hv,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_pow,
    Complex.ofReal_one,Complex.ofReal_zero,Complex.ofReal_natCast,
    Complex.ofReal_ofNat,Complex.ofReal_mul,mul_pow,Complex.I_sq]
  ring

end XXZ.PhaseThreeCount.Fibres

