import AnnalsGibbs.DVIIIRatStrip

/-! The two local L factors, their normalized product, and the inverse metric in the rational case. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Rational
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion.Spin (EndSpace depth opposite depth_le opposite_spec spinLift lowerIndex higherIndex reflected residue residue_trace Label residue_continuous trace_continuous)
set_option maxHeartbeats 1150000
variable {M k : ℕ} {η v : ℂ} {G H : EndSpace M} {Q : EndSpace M → ℝ}

open Step61.Site.Fusion.Spin.Exchange
open Step61.Site.Fusion.Spin.MetricForm hiding Balance Mirror adj_action adj_L adj_inverse
open PassNorm (flipD)
variable {m : ℕ} {w : ℂ} {t x : ℝ}

def V (m : ℕ) (η v w : ℂ) :=
  liftB m (L m η (w+η)) * liftA m (L m η (v+η))

def scaled (m : ℕ) (η v w : ℂ) := (scalar m η v)⁻¹ • V m η v w
def fixes (m : ℕ) (η v w : ℂ) (T : PairMatrix m m) : Prop :=
  scaled m η v w * liftR T * (scaled m η v w)ᴴ = liftR T

def metricPair (m : ℕ) (t : ℝ) :=
  (restricted m 0 (t*I) (0,0) (0,0))⁻¹ • (restricted m 0 (t*I) * flipD m (den m))

theorem fixes.smul {T : PairMatrix m m} (h : fixes m η v w T) (c : ℂ) :
    fixes m η v w (c • T) := by
  have he : liftR (c • T) = c • liftR T := by
    ext x y; simp [liftR,mul_ite]
  rw [fixes,he,mul_smul_comm,smul_mul_assoc,h]

#print axioms fixes.smul
end XXZ.AnnalsGibbs.Product.Rational
end