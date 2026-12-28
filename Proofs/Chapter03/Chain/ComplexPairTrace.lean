import LeftRead
import InvertTrace

/-! The free-end partition as a function of the complex coupling and
the complex magnetic field. The matrix exponent is linear in both parameters.
We use Mathlib's NormedSpace.exp_analytic and Matrix.traceLinearMap
(mathlib4 4.36.0, fc4f59e577feb1a4956671bc04ac18aaaf8cd842, Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Gibbs Gibbs.Bond Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator

def matrixPairZ (Δ : ℝ) (n : ℕ) (v : ℂ × ℂ) : ℂ :=
  (NormedSpace.exp (v.1 • freeExponent 1 0 Δ n + v.2 • centeredNumber n)).trace

theorem freeExponent_real_scale (b Δ : ℝ) (n : ℕ) :
    (b : ℂ) • freeExponent 1 0 Δ n = freeExponent b 0 Δ n := by
  have hb := Gibbs.Bond.exponent_eq 1 0 0 0 b 0 Δ 0 false one_ne_zero n
  have hu := Gibbs.Bond.exponent_eq 1 0 0 0 1 0 Δ 0 false one_ne_zero n
  simp only [div_one,free_ends,neg_smul,one_smul,zero_smul,add_zero] at hb hu
  rw [hb,hu,smul_neg]
  ext i j
  simp [Complex.real_smul]

theorem matrixPairZ_real (b Δ : ℝ) (n : ℕ) (w : ℂ) :
    matrixPairZ Δ n (b,w) = complexFreeZ b Δ n w := by
  simp only [matrixPairZ,freeExponent_real_scale,complexFreeZ_trace]

theorem matrixPairZ_partition (b Δ z : ℝ) (n : ℕ) :
    matrixPairZ Δ n (b,z) = (partition (freeExponent b z Δ n) : ℂ) := by
  rw [matrixPairZ_real,complexFreeZ_real]

theorem matrixPairZ_joint_analytic (Δ : ℝ) (n : ℕ) :
    AnalyticOnNhd ℂ (matrixPairZ Δ n) Set.univ := by
  intro v _
  let T := (Matrix.traceLinearMap (Bits n) ℂ ℂ).toContinuousLinearMap
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ =>
      p.1 • freeExponent 1 0 Δ n + p.2 • centeredNumber n) v :=
    (analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const)
  exact (T.analyticAt _).comp ((NormedSpace.exp_analytic _).comp ha)

theorem matrixPairZ_analytic (Δ : ℝ) (n : ℕ) (w : ℂ) :
    AnalyticOnNhd ℂ (fun b => matrixPairZ Δ n (b,w)) Set.univ := by
  intro b _
  have h : AnalyticAt ℂ (fun c : ℂ => (c,w)) b := by fun_prop
  exact (matrixPairZ_joint_analytic Δ n (b,w) (Set.mem_univ _)).comp_of_eq h rfl

end XXZ.AnnalsGibbs.Original
