import XXZ.PhaseFourDetSeparated
import XXZ.PhaseThreeAxisPolynomial

/-! At each positive real η the normalized Baxter polynomials separate
the D columns. We use the rank-one projectors in the transfer algebra
to relate coordinates of an operator to its eigenvalues. Coordinates
are taken in an actual saturated basis over ℚ[X], via the polynomial
projection of PhaseThreePrimitiveSplit. -/
noncomputable section
open Polynomial Complex Matrix Finset
namespace XXZ.Step65.Det
open Step33 Step37 Step61.Site Step61.Fixed Step61.Fixed.Comparison
open Arithmetic.Axis (coord atX coord_span basis_gram frame_pos frame_joint frame_action)
variable {n : ℕ}

structure Projection (n : ℕ) where
  basis : OrderBasis n
  forms : Word n → Form n
  evaluate : ∀ i j, forms i (matrices basis j) = if j = i then 1 else 0

namespace Projection

def actual (n : ℕ) : Projection n :=
  let a := rb_basis n (fullRank_all n)
  ⟨a,(exists_coordinates a).choose,(exists_coordinates a).choose_spec⟩

def coefficient (p : Projection n) (z : ℂ) (A : FcMat n) (i : Word n) :=
  coord (2*cosh z) (p.forms i) A

theorem real_columns (s : Frame n) :
    ∃ E : Word n → FcMat n, (∀ i, E i ∈ fcAlgebra n (2*cosh s.η)) ∧
      (∀ i j, E i *ᵥ s.basis j = if i = j then s.basis j else 0) ∧ traceGram E = 1 := by
  have hs := norm_exp_small (frame_pos s)
  obtain ⟨E,he,-⟩ := Arithmetic.Exterior.projectors_of_joint
    (Arithmetic.Exterior.samples n s.η)
    (fun j => Arithmetic.Exterior.value_mem _ hs _)
    s.basis _ s.basis.ne_zero (frame_joint s).1 (frame_action s)
  refine ⟨fun i => (E i).val,fun i => (E i).property,he,?_⟩
  rw [gram_basis _ s.basis 1,Matrix.det_one,one_pow]
  intro i j
  simp only [he,Matrix.one_apply,ite_smul,one_smul,zero_smul]

theorem project (s : Frame n) {E : Word n → FcMat n}
    (he : ∀ i j, E i *ᵥ s.basis j = if i = j then s.basis j else 0)
    {M : ℂ → FcMat n} {f : Line n → ℂ} (h : RealAction f M) :
    M s.η = ∑ i, f (s.line i) • E i := by
  apply sub_eq_zero.mp
  apply Step60.Fusion.zero_of_span _ s.basis s.basis.span_eq
  intro j
  have hh := h.2 (s.line j)
  rw [s.eta_eq,s.v_eq] at hh
  rw [sub_mulVec,hh,sum_mulVec]
  simp only [smul_mulVec,he,smul_ite,smul_zero,sum_ite_eq',mem_univ,ite_true,sub_self]

theorem coefficient_sum (p : Projection n) (z : ℂ) (E : Word n → FcMat n)
    (f : Word n → ℂ) (i : Word n) :
    p.coefficient z (∑ j, f j • E j) i = ∑ j, p.coefficient z (E j) i * f j := by
  simp only [coefficient,coord,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    Finset.sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem table (p : Projection n) (s : Frame n) :
    ∃ D : FcMat n, D.det^2 * traceGram (atX p.basis (2*cosh s.η)) = 1 ∧
      ∀ {M : ℂ → FcMat n} {f : Line n → ℂ}, RealAction f M → ∀ i,
      p.coefficient s.η (M s.η) i = ∑ j, D i j * f (s.line j) := by
  obtain ⟨E,hm,he,hg⟩ := real_columns s
  refine ⟨fun i j => p.coefficient s.η (E j) i,?_,?_⟩
  · exact (grm_traceGram_transition _ E _ (fun j => (coord_span _ p.evaluate (hm j)).symm)).symm.trans hg
  intro M f h i
  rw [project s he h,p.coefficient_sum]

end Projection
end XXZ.Step65.Det
