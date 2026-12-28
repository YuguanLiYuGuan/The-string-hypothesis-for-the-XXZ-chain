import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! The differentiation argument for the homogeneous specialization in §6.2
of the degree review. The polynomial expressions retain product order, so
no derivative of a matrix has to commute with the original matrices. -/

noncomputable section
open Matrix Filter
open scoped Matrix.Norms.Operator Topology
namespace XXZ.Step37

/-- A polynomial written with a specified order of its factors. -/
inductive FcExpr (κ : Type*) where
  | const (z : ℂ)
  | var (i : κ)
  | add (p q : FcExpr κ)
  | mul (p q : FcExpr κ)

variable {κ ι : Type*} [Fintype ι] [DecidableEq ι]

namespace FcExpr

def eval : FcExpr κ → (κ → ℂ) → ℂ
  | const a, _ => a
  | var i, x => x i
  | add p q, x => eval p x + eval q x
  | mul p q, x => eval p x * eval q x

def matrix : FcExpr κ → (κ → Matrix ι ι ℂ) → Matrix ι ι ℂ
  | const a, _ => a • 1
  | var i, X => X i
  | add p q, X => matrix p X + matrix q X
  | mul p q, X => matrix p X * matrix q X

theorem eigen (p : FcExpr κ) {A : κ → Matrix ι ι ℂ} {b : κ → ℂ} {l r : ι → ℂ}
    (hl : ∀ i, l ᵥ* A i = b i • l) (hr : ∀ i, A i *ᵥ r = b i • r) :
    l ᵥ* p.matrix A = p.eval b • l ∧ p.matrix A *ᵥ r = p.eval b • r := by
  induction p with
  | const a => simp [eval, matrix, vecMul_smul, smul_mulVec]
  | var i => exact ⟨hl i, hr i⟩
  | add p q hp hq =>
    simp only [eval, matrix, vecMul_add, add_mulVec, hp.1, hp.2, hq.1, hq.2, add_smul, and_self]
  | mul p q hp hq =>
    constructor
    · rw [matrix, ← vecMul_vecMul, hp.1, smul_vecMul, hq.1, eval, mul_smul]
    · rw [matrix, ← mulVec_mulVec, hq.2, mulVec_smul, hp.2, eval, mul_smul, smul_comm]

variable [Fintype κ]

/-- Evaluating an ordered product and differentiating inserts a single
matrix derivative in every term. The left and right eigenvectors evaluate
all other factors at the joint scalar value. -/
theorem compressed_derivative (p : FcExpr κ)
    {B : (κ → ℂ) → κ → Matrix ι ι ℂ} {C b : κ → ℂ} {l r : ι → ℂ}
    (hB : ∀ i, DifferentiableAt ℂ (fun x => B x i) C)
    (hl : ∀ i, l ᵥ* B C i = b i • l) (hr : ∀ i, B C i *ᵥ r = b i • r) :
    ∃ (d : (κ → ℂ) →L[ℂ] ℂ) (a : (κ → ℂ) →L[ℂ] Matrix ι ι ℂ),
      HasStrictFDerivAt p.eval d b ∧ HasFDerivAt (fun x => p.matrix (B x)) a C ∧
      ∀ z, l ⬝ᵥ ((a z) *ᵥ r) =
        d (fun j => l ⬝ᵥ ((fderiv ℂ (fun x => B x j) C z) *ᵥ r)) := by
  induction p with
  | const a =>
    refine ⟨0, 0, hasStrictFDerivAt_const a b, hasFDerivAt_const (a • (1 : Matrix ι ι ℂ)) C, ?_⟩
    intro z
    simp
  | var i =>
    exact ⟨_, _, hasStrictFDerivAt_apply i b, (hB i).hasFDerivAt, fun _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨d, a, hd, ha, hp⟩ := hp
    obtain ⟨e, c, he, hc, hq⟩ := hq
    refine ⟨_, _, hd.add he, ha.add hc, ?_⟩
    intro z
    let w := fun j => l ⬝ᵥ ((fderiv ℂ (fun x => B x j) C z) *ᵥ r)
    change l ⬝ᵥ ((a z + c z) *ᵥ r) = d w + e w
    rw [add_mulVec, dotProduct_add, hp, hq]
  | mul p q hp hq =>
    obtain ⟨d, a, hd, ha, hp⟩ := hp
    obtain ⟨e, c, he, hc, hq⟩ := hq
    refine ⟨_, _, hd.mul he, ha.mul' hc, ?_⟩
    intro z
    let w := fun j => l ⬝ᵥ ((fderiv ℂ (fun x => B x j) C z) *ᵥ r)
    change l ⬝ᵥ ((p.matrix (B C) * c z + a z * q.matrix (B C)) *ᵥ r) =
      p.eval b * e w + q.eval b * d w
    rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec l (p.matrix (B C)), (p.eigen hl hr).1, (q.eigen hl hr).2,
      mulVec_smul, smul_dotProduct, dotProduct_smul, hp, hq]
    rfl

end FcExpr

/-- The scalar value is a preimage of C whenever the matrix identity holds at C. -/
theorem fc_value_eq
    (F : (κ → ℂ) → κ → ℂ) (A : κ → Matrix ι ι ℂ)
    (P : κ → FcExpr κ) (C b : κ → ℂ) (l r : ι → ℂ)
    (hF : ∀ x i, F x i = (P i).eval x)
    (hid : ∀ i, (P i).matrix A = C i • (1 : Matrix ι ι ℂ))
    (hu : l ⬝ᵥ r = 1) (hl : ∀ i, l ᵥ* A i = b i • l)
    (hr : ∀ i, A i *ᵥ r = b i • r) : F b = C := by
  funext i
  have h := congrArg (fun v => l ⬝ᵥ v) ((P i).eigen hl hr).2
  rw [hid i, smul_mulVec, one_mulVec, dotProduct_smul, dotProduct_smul, hu,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h
  exact (hF b i).trans h.symm

variable [Fintype κ]

/-- Differentiating the matrix identities in all independent coefficient
directions gives a right inverse of the scalar derivative. -/
theorem fc_differential
    (F : (κ → ℂ) → κ → ℂ) (B : (κ → ℂ) → κ → Matrix ι ι ℂ)
    (P : κ → FcExpr κ) (C b : κ → ℂ) (l r : ι → ℂ)
    (hF : ∀ x i, F x i = (P i).eval x)
    (hB : ∀ i, DifferentiableAt ℂ (fun x => B x i) C)
    (hid : ∀ᶠ x in 𝓝 C, ∀ i, (P i).matrix (B x) = x i • (1 : Matrix ι ι ℂ))
    (hu : l ⬝ᵥ r = 1) (hl : ∀ i, l ᵥ* B C i = b i • l)
    (hr : ∀ i, B C i *ᵥ r = b i • r) :
    HasStrictFDerivAt F (fderiv ℂ F b) b ∧
      ∀ z, fderiv ℂ F b (fun i => l ⬝ᵥ ((fderiv ℂ (fun x => B x i) C z) *ᵥ r)) = z := by
  choose d a hd ha hcomp using fun i => (P i).compressed_derivative hB hl hr
  have hs : HasStrictFDerivAt F (ContinuousLinearMap.pi d) b := by
    rw [show F = fun x i => (P i).eval x from funext fun x => funext (hF x)]
    exact hasStrictFDerivAt_pi.mpr hd
  rw [hs.hasFDerivAt.fderiv]
  refine ⟨hs, ?_⟩
  intro z
  funext i
  change d i _ = _
  rw [← hcomp i z]
  have hid' : HasFDerivAt (𝕜 := ℂ) (fun x => (P i).matrix (B x))
      ((ContinuousLinearMap.proj i).smulRight (1 : Matrix ι ι ℂ)) C :=
    ((hasFDerivAt_apply i C).smul_const (1 : Matrix ι ι ℂ)).congr_of_eventuallyEq
      (hid.mono fun _ hx => hx i)
  rw [(ha i).unique hid', ContinuousLinearMap.smulRight_apply, smul_mulVec,
    one_mulVec, dotProduct_smul, hu, smul_eq_mul, mul_one]
  rfl

theorem fc_differential_bijective
    (F : (κ → ℂ) → κ → ℂ) (B : (κ → ℂ) → κ → Matrix ι ι ℂ)
    (P : κ → FcExpr κ) (C b : κ → ℂ) (l r : ι → ℂ)
    (hF : ∀ x i, F x i = (P i).eval x)
    (hB : ∀ i, DifferentiableAt ℂ (fun x => B x i) C)
    (hid : ∀ᶠ x in 𝓝 C, ∀ i, (P i).matrix (B x) = x i • (1 : Matrix ι ι ℂ))
    (hu : l ⬝ᵥ r = 1) (hl : ∀ i, l ᵥ* B C i = b i • l)
    (hr : ∀ i, B C i *ᵥ r = b i • r) :
    HasStrictFDerivAt F (fderiv ℂ F b) b ∧ Function.Bijective (fderiv ℂ F b) := by
  obtain ⟨hd, h⟩ := fc_differential F B P C b l r hF hB hid hu hl hr
  have hs : Function.Surjective (fderiv ℂ F b).toLinearMap := fun z => ⟨_, h z⟩
  exact ⟨hd, LinearMap.injective_iff_surjective.mpr hs, hs⟩

/-- Apply the inverse function theorem only at the given joint value. -/
theorem fc_local_inj
    (F : (κ → ℂ) → κ → ℂ) (B : (κ → ℂ) → κ → Matrix ι ι ℂ)
    (P : κ → FcExpr κ) (C b : κ → ℂ) (l r : ι → ℂ)
    (hF : ∀ x i, F x i = (P i).eval x)
    (hB : ∀ i, DifferentiableAt ℂ (fun x => B x i) C)
    (hid : ∀ᶠ x in 𝓝 C, ∀ i, (P i).matrix (B x) = x i • (1 : Matrix ι ι ℂ))
    (hu : l ⬝ᵥ r = 1) (hl : ∀ i, l ᵥ* B C i = b i • l)
    (hr : ∀ i, B C i *ᵥ r = b i • r) :
    ∃ U ∈ 𝓝 b, Set.InjOn F U := by
  obtain ⟨hd, hi, hs⟩ := fc_differential_bijective F B P C b l r hF hB hid hu hl hr
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ F b)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hs)
  have he : HasStrictFDerivAt F (e : (κ → ℂ) →L[ℂ] (κ → ℂ)) b := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  let U := {x | he.localInverse F e b (F x) = x}
  refine ⟨U, he.eventually_left_inverse, ?_⟩
  intro x hx y hy hxy
  exact hx.symm.trans ((congrArg (he.localInverse F e b) hxy).trans hy)

end XXZ.Step37
