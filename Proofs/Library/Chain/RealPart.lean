import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.RCLike.Extend
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-! Transfer from real to complex L² for the Krein–Rutman argument.

The maps on L² use Mathlib's ContinuousLinearMap.compLpL. The functional is extended
by StrongDual.extendRCLike applied to its composition with the real part. Both are
from leanprover-community/mathlib4, fc4f59e577feb1a4956671bc04ac18aaaf8cd842
(Apache-2.0). No finiteness or nontriviality of the measure is needed. -/

noncomputable section
open MeasureTheory

namespace XXZ.AnnalsGibbs.Original.RealPart

variable {α : Type*} [MeasurableSpace α]

def I (μ : Measure α) : Lp ℝ 2 μ →L[ℝ] Lp ℂ 2 μ := Complex.ofRealCLM.compLpL 2 μ

def R (μ : Measure α) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.reCLM.compLpL 2 μ

def im (μ : Measure α) : Lp ℂ 2 μ →L[ℝ] Lp ℝ 2 μ := Complex.imCLM.compLpL 2 μ

variable {μ : Measure α}

theorem I_ae (f : Lp ℝ 2 μ) : ⇑(I μ f) =ᵐ[μ] fun x => (f x : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL f

theorem R_ae (z : Lp ℂ 2 μ) : ⇑(R μ z) =ᵐ[μ] fun x => (z x).re :=
  Complex.reCLM.coeFn_compLpL z

theorem im_ae (z : Lp ℂ 2 μ) : ⇑(im μ z) =ᵐ[μ] fun x => (z x).im :=
  Complex.imCLM.coeFn_compLpL z

@[simp]
theorem R_I (f : Lp ℝ 2 μ) : R μ (I μ f) = f := by
  apply Lp.ext
  filter_upwards [R_ae (I μ f), I_ae f] with x hr hi
  rw [hr, hi, Complex.ofReal_re]

theorem R_comp_I (μ : Measure α) :
    (R μ).comp (I μ) = ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) :=
  ContinuousLinearMap.ext R_I

@[simp]
theorem im_I (f : Lp ℝ 2 μ) : im μ (I μ f) = 0 := by
  apply Lp.ext
  filter_upwards [im_ae (I μ f), I_ae f, Lp.coeFn_zero ℝ 2 μ] with x hm hi hz
  rw [hm, hi, Complex.ofReal_im, hz]
  rfl

theorem I_R_of_ae_real {z : Lp ℂ 2 μ} (h : ∀ᵐ x ∂μ, (z x).im = 0) :
    I μ (R μ z) = z := by
  apply Lp.ext
  filter_upwards [I_ae (R μ z), R_ae z, h] with x hi hr hx
  rw [hi, hr]
  exact Complex.ext rfl hx.symm

theorem decompose (z : Lp ℂ 2 μ) :
    I μ (R μ z) + Complex.I • I μ (im μ z) = z := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (I μ (R μ z)) (Complex.I • I μ (im μ z)),
      Lp.coeFn_smul Complex.I (I μ (im μ z)), I_ae (R μ z), I_ae (im μ z), R_ae z,
      im_ae z] with x ha hs hr hi hre him
  rw [ha, Pi.add_apply, hs, Pi.smul_apply, hr, hi, hre, him, smul_eq_mul, mul_comm,
    Complex.re_add_im]

theorem R_I_smul (z : Lp ℂ 2 μ) : R μ (Complex.I • z) = -im μ z := by
  apply Lp.ext
  filter_upwards [R_ae (Complex.I • z), Lp.coeFn_smul Complex.I z,
    Lp.coeFn_neg (im μ z), im_ae z] with x hr hs hn hi
  rw [hr, hs, Pi.smul_apply, smul_eq_mul, Complex.I_mul_re, hn, Pi.neg_apply, hi]

theorem I_ne_zero {f : Lp ℝ 2 μ} (hf : f ≠ 0) : I μ f ≠ 0 := by
  intro h
  exact hf (by simpa using congrArg (R μ) h)

def S (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (R μ).comp ((T.restrictScalars ℝ).comp (I μ))

theorem S_apply (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) (f : Lp ℝ 2 μ) :
    S T f = R μ (T (I μ f)) := rfl

def PreservesReal (T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) : Prop :=
  ∀ f, I μ (R μ (T (I μ f))) = T (I μ f)

variable {T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}

theorem I_S (hT : PreservesReal T) (f : Lp ℝ 2 μ) : I μ (S T f) = T (I μ f) :=
  hT f

theorem I_S_pow (hT : PreservesReal T) (n : ℕ) (f : Lp ℝ 2 μ) :
    I μ ((S T ^ n) f) = (T ^ n) (I μ f) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, I_S hT, ih]

theorem compact_sq (hT : PreservesReal T) (hc : IsCompactOperator (T ^ 2 :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ)) : IsCompactOperator (S T ^ 2 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
  have e : ⇑(S T ^ 2) = R μ ∘ (⇑(T ^ 2) ∘ I μ) := by
    funext f
    rw [Function.comp_apply, Function.comp_apply, ← I_S_pow hT, R_I]
  rw [e]
  exact (hc.comp_clm (I μ)).clm_comp (R μ)

variable {r : ℝ}

theorem eigenvector (hT : PreservesReal T) {f : Lp ℝ 2 μ}
    (hf : Module.End.HasEigenvector (S T : Module.End ℝ (Lp ℝ 2 μ)) r f) :
    Module.End.HasEigenvector (T : Module.End ℂ (Lp ℂ 2 μ)) (r : ℂ) (I μ f) := by
  refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, I_ne_zero hf.2⟩
  have he : S T f = r • f := hf.apply_eq_smul
  change T (I μ f) = (r : ℂ) • I μ f
  rw [← I_S hT, he, map_smul]
  exact RCLike.real_smul_eq_coe_smul (K := ℂ) r (I μ f)

def extend (ℓ : StrongDual ℝ (Lp ℝ 2 μ)) : StrongDual ℂ (Lp ℂ 2 μ) :=
  StrongDual.extendRCLike (ℓ.comp (R μ))

theorem extend_apply (ℓ : StrongDual ℝ (Lp ℝ 2 μ)) (z : Lp ℂ 2 μ) :
    extend ℓ z = (ℓ (R μ z) : ℂ) + Complex.I * (ℓ (im μ z) : ℂ) := by
  change (ℓ (R μ z) : ℂ) - Complex.I * (ℓ (R μ (Complex.I • z)) : ℂ) = _
  rw [R_I_smul, map_neg, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]

@[simp]
theorem extend_I (ℓ : StrongDual ℝ (Lp ℝ 2 μ)) (f : Lp ℝ 2 μ) :
    extend ℓ (I μ f) = (ℓ f : ℂ) := by
  simp [extend_apply]

theorem extend_ne_zero {ℓ : StrongDual ℝ (Lp ℝ 2 μ)} (hℓ : ℓ ≠ 0) : extend ℓ ≠ 0 := by
  intro h
  apply hℓ
  apply ContinuousLinearMap.ext
  intro f
  apply Complex.ofReal_injective
  rw [← extend_I, h]
  simp

/-- A complex-linear functional is determined by its values on real functions. -/
theorem dual_ext {u v : StrongDual ℂ (Lp ℂ 2 μ)} (h : ∀ f, u (I μ f) = v (I μ f)) :
    u = v := by
  apply ContinuousLinearMap.ext
  intro z
  rw [← decompose z, map_add, map_add, map_smul, map_smul, h, h]

theorem dual_eigen (hT : PreservesReal T) {ℓ : StrongDual ℝ (Lp ℝ 2 μ)}
    (hℓ : ℓ.comp (S T) = r • ℓ) :
    (extend ℓ).comp T = (r : ℂ) • extend ℓ := by
  apply dual_ext
  intro f
  have he : ℓ (S T f) = r * ℓ f := DFunLike.congr_fun hℓ f
  rw [ContinuousLinearMap.comp_apply, ← I_S hT, extend_I, he, Complex.ofReal_mul,
    smul_apply, extend_I, smul_eq_mul]

theorem norm_R_le (z : Lp ℂ 2 μ) : ‖R μ z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [R_ae z] with x hx
  rw [hx, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

theorem norm_im_le (z : Lp ℂ 2 μ) : ‖im μ z‖ ≤ ‖z‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [im_ae z] with x hx
  rw [hx, Real.norm_eq_abs]
  exact Complex.abs_im_le_norm _

@[simp]
theorem norm_I (f : Lp ℝ 2 μ) : ‖I μ f‖ = ‖f‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) ?_
  · filter_upwards [I_ae f] with x hx
    rw [hx, Complex.norm_real]
  · simpa using norm_R_le (I μ f)

theorem norm_S_pow_le (hT : PreservesReal T) (n : ℕ) : ‖S T ^ n‖ ≤ ‖T ^ n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f => ?_
  rw [← norm_I ((S T ^ n) f), I_S_pow hT, ← norm_I f]
  exact (T ^ n).le_opNorm (I μ f)

/-- Estimate the real and imaginary contributions separately. The constant 2
is independent of n and therefore disappears in Gelfand's formula. -/
theorem norm_T_pow_le (hT : PreservesReal T) (n : ℕ) : ‖T ^ n‖ ≤ 2 * ‖S T ^ n‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z => ?_
  calc
    ‖(T ^ n) z‖ = ‖I μ ((S T ^ n) (R μ z)) +
        Complex.I • I μ ((S T ^ n) (im μ z))‖ := by
      rw [I_S_pow hT, I_S_pow hT, ← map_smul, ← map_add, decompose]
    _ ≤ ‖(S T ^ n) (R μ z)‖ + ‖(S T ^ n) (im μ z)‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Complex.norm_I, one_mul, norm_I, norm_I]
    _ ≤ ‖S T ^ n‖ * ‖z‖ + ‖S T ^ n‖ * ‖z‖ :=
      add_le_add (((S T ^ n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_R_le z) (norm_nonneg _)))
        (((S T ^ n).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_im_le z) (norm_nonneg _)))
    _ = 2 * ‖S T ^ n‖ * ‖z‖ := by rw [two_mul, add_mul]

theorem gelfandRadius_eq (hT : PreservesReal T) :
    gelfandRadius T = gelfandRadius (S T) :=
  le_antisymm (gelfandRadius_le_of_norm_pow_le 2 (norm_T_pow_le hT))
    (gelfandRadius_le_of_norm_pow_le 1 fun n => by rw [one_mul]; exact norm_S_pow_le hT n)

theorem spectralRadius_eq (hT : PreservesReal T) :
    spectralRadius ℂ T = ENNReal.ofReal (gelfandRadius (S T)) := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, gelfandRadius_eq hT]

end XXZ.AnnalsGibbs.Original.RealPart
