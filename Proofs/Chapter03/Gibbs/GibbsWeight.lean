import AnnalsGibbs.GibbsMiddle
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Finite Gibbs states. K denotes the whole exponent including the field.
The comparison of normalized states will use only the two bounds on
the relative factors of the unnormalized exponentials.
Mathlib4 v4.36.0 (Apache 2.0), IsSelfAdjoint.exp_nonneg,
NormedSpace.exp_continuous and Matrix.PosDef.trace_pos. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 900000

variable {n d k : ℕ}

variable {K : Physical n}

def partition (K : Physical n) : ℝ := (NormedSpace.exp K).trace.re

def normalized (X : Physical n) : Physical n := (X.trace.re : ℂ)⁻¹ • X

def state (K : Physical n) := normalized (NormedSpace.exp K)

def root (K : Product.State) : Product.State := fun n => CFC.sqrt (state (K n))

theorem partition_pos (hk : IsSelfAdjoint K) : 0 < partition K := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hp := hk.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (NormedSpace.isUnit_exp K)
  exact (Complex.pos_iff.mp hp.trace_pos).1

theorem real_nonneg {a : ℝ} (ha : 0 ≤ a) : 0 ≤ (a:ℂ) :=
  Complex.nonneg_iff.mpr ⟨ha, rfl⟩

theorem state_pos (hk : IsSelfAdjoint K) : 0 ≤ state K := by
  unfold state normalized
  rw [← Complex.ofReal_inv]
  exact (hk.exp_nonneg.posSemidef.smul (real_nonneg (inv_nonneg.mpr (partition_pos hk).le))).nonneg

theorem state_trace (hk : IsSelfAdjoint K) : (state K).trace.re = 1 := by
  rw [state, normalized, trace_smul, smul_eq_mul, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact inv_mul_cancel₀ (partition_pos hk).ne'

theorem root_eq (H : Product.State) (hk : IsSelfAdjoint (H n)) :
    root H n * (root H n)ᴴ = state (H n) := by
  rw [← Matrix.star_eq_conjTranspose (root H n), root, (CFC.sqrt_nonneg _).star_eq]
  exact CFC.sqrt_mul_sqrt_self _ (state_pos hk)

theorem state_continuous {Z : Type} [TopologicalSpace Z] {H : Z → Physical n}
    (hc : Continuous H) (hk : ∀ z, IsSelfAdjoint (H z)) : Continuous fun z => state (H z) := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have he := NormedSpace.exp_continuous.comp hc
  have hp : Continuous fun z => partition (H z) := by
    unfold partition
    exact Complex.continuous_re.comp (by
      simp only [Matrix.trace, diag_apply]
      exact continuous_finsetSum _ fun i _ => (he.matrix_elem i i))
  exact (Complex.continuous_ofReal.comp hp).inv₀
    (fun z => Complex.ofReal_ne_zero.mpr (partition_pos (hk z)).ne') |>.smul he

def half (K : Physical n) := NormedSpace.exp ((2:ℝ)⁻¹ • K)

theorem half_sq (hk : IsSelfAdjoint K) : half K * (half K)ᴴ = NormedSpace.exp K := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  have hh : IsSelfAdjoint ((2:ℝ)⁻¹ • K) := by
    simp [IsSelfAdjoint, star_smul, hk.star_eq]
  rw [← Matrix.star_eq_conjTranspose (half K), half, hh.exp_nonneg.star_eq,
    ← NormedSpace.exp_add_of_commute (Commute.refl _), ← add_smul]
  norm_num

theorem half_inv (K : Physical n) : half K * half (-K) = 1 := by
  let : NormedAlgebra ℚ (Physical n) := .restrictScalars ℚ ℂ _
  rw [half, half, smul_neg, ← NormedSpace.exp_add_of_commute (Commute.refl _).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

theorem factor_bound {A B F : Physical n} {C : ℝ} (h : A = B * F) (hf : ‖F‖ ≤ C) :
    A * Aᴴ ≤ ((C^2:ℝ):ℂ) • (B * Bᴴ) := by
  have hf' : F * Fᴴ ≤ (C^2:ℝ) • (1 : Physical n) := by
    rw [← Matrix.star_eq_conjTranspose, ← Algebra.algebraMap_eq_smul_one,
      ← CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg _) (mul_star_self_nonneg _),
      CStarRing.norm_self_mul_star, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hf 2
  have ht := (Matrix.le_iff.mp hf').mul_mul_conjTranspose_same B
  rw [h, conjTranspose_mul, Matrix.le_iff]
  simp only [Matrix.mul_sub, Matrix.sub_mul, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
    Matrix.mul_assoc] at ht
  rw [Matrix.mul_assoc]
  exact ht

#print axioms partition_pos
#print axioms real_nonneg
#print axioms state_pos
#print axioms state_trace
#print axioms root_eq
#print axioms state_continuous
#print axioms half_sq
#print axioms half_inv
#print axioms factor_bound
end XXZ.AnnalsGibbs.Gibbs
end
