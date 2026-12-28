import XXZ.PhaseFourDetSource
import XXZ.PhaseFourDetKoszul

/-! Evaluating (F) on upper triangular block matrices. The two
diagonal blocks at homogeneous sites are the physical representation
constructed in PhaseFourDetSource. -/
noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Complex Matrix MvPolynomial
variable {n : ℕ} {α : ℂ} {κ : Type} [Fintype κ] [DecidableEq κ]

open scoped IsMulCommutative in
theorem polynomial_action (F : Index n → Koszul.Mat κ)
    (hc : ∀ i j, Commute (F i) (F j)) :
    ∃ σ : Inputs n →ₐ[ℂ] Koszul.Mat κ, ∀ i, σ (X i) = F i := by
  let S := Algebra.adjoin ℂ (Set.range F)
  have : IsMulCommutative S := Algebra.isMulCommutative_adjoin ℂ (by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ _
    exact hc i j)
  let y : Index n → S := fun i => ⟨F i,Algebra.subset_adjoin ⟨i,rfl⟩⟩
  refine ⟨S.val.comp (aeval y),?_⟩
  intro i
  rw [AlgHom.comp_apply,aeval_X]
  rfl

theorem eval_expression (σ : Inputs n →ₐ[ℂ] Koszul.Mat κ)
    (P : FcExpr (Index n)) :
    σ P.commutative = P.matrix (fun i => σ (X i)) := by
  induction P with
  | const c =>
    rw [FcExpr.commutative,←MvPolynomial.algebraMap_eq,σ.commutes,
      Algebra.algebraMap_eq_smul_one,FcExpr.matrix]
  | var i => rfl
  | add P Q hp hq => rw [FcExpr.commutative,map_add,hp,hq,FcExpr.matrix]
  | mul P Q hp hq => rw [FcExpr.commutative,map_mul,hp,hq,FcExpr.matrix]

theorem eval_coordinate (σ : Inputs n →ₐ[ℂ] Koszul.Mat κ)
    (z : ℂ) (i : Index n) :
    σ (coordinate z i) = (Universal.fixed n z i).matrix (fun j => σ (X j)) := by
  have h : coordinate z i = (Universal.fixed n z i).commutative := by
    apply MvPolynomial.funext
    intro x
    rw [coordinate_eval,Universal.fixed_eval,FcExpr.commutative_eval]
    rfl
  rw [h]
  exact eval_expression σ _

theorem block_shape (ρ : Inputs n →ₐ[ℂ] Koszul.Mat κ)
    (σ : Inputs n →ₐ[ℂ] Koszul.Mat (κ ⊕ κ)) (D : Index n → Koszul.Mat κ)
    (he : ∀ i, σ (X i) = Koszul.double (ρ (X i)) (D i)) (P : Inputs n) :
    ∃ Q, σ P = Koszul.double (ρ P) Q := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨0,?_⟩
    rw [←MvPolynomial.algebraMap_eq,ρ.commutes,σ.commutes,Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one]
    have h1 : (1 : Koszul.Mat (κ ⊕ κ)) = fromBlocks (1 : Koszul.Mat κ) 0 0
        (1 : Koszul.Mat κ) := fromBlocks_one.symm
    rw [h1,fromBlocks_smul,smul_zero]
    rfl
  | add P Q hp hq =>
    obtain ⟨R,hr⟩ := hp
    obtain ⟨S,hs⟩ := hq
    refine ⟨R+S,?_⟩
    rw [map_add,map_add,hr,hs]
    simp only [Koszul.double,fromBlocks_add,add_zero]
  | mul_X P i hp =>
    obtain ⟨R,hr⟩ := hp
    refine ⟨ρ P * D i + R * ρ (X i),?_⟩
    rw [map_mul,map_mul,hr,he]
    simp only [Koszul.double,fromBlocks_multiply,mul_zero,zero_mul,zero_add,add_zero]

end XXZ.Step65.Det

end

/-! Step 65 (5) away from the exceptional set. Use a separate
first-order solution in each site direction in the Koszul comparison.
The center is the same analytic transfer representation throughout. -/
noncomputable section
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Fixed.Comparison
open Complex Matrix MvPolynomial Finset
variable {n : ℕ} {α : ℂ}

namespace Pivots
variable (h : Pivots n α)

def jets : Prop :=
  ∀ k : Index n, ∃ D : Index n → FcMat n,
    let F := fun j => Koszul.double (h.representation (X j)) (D j)
    (∀ i j, Commute (F i) (F j)) ∧
    ∀ i, (Universal.fixed n (cosh α) i).matrix F =
      Koszul.double 0 ((if i = k then (1:ℂ) else 0) • (1 : FcMat n))

theorem response (hs : h.jets) (k : Index n) :
    Nonempty (Koszul.Response h.representation.toRingHom (coordinate (cosh α)) k) := by
  obtain ⟨D,hc,he⟩ := hs k
  obtain ⟨σ,hσ⟩ := polynomial_action _ hc
  refine ⟨⟨σ.toRingHom,block_shape h.representation σ D hσ,?_⟩⟩
  intro i
  change σ (coordinate (cosh α) i) = _
  rw [eval_coordinate]
  simp_rw [hσ]
  exact he i

theorem quotient_nonzero (hs : h.jets) {v : Word n → ℂ} {w : Index n → ℂ}
    (hv : v ≠ 0) (hw : ∀ j, EvalAt α v (fun p => p.w j) (w j))
    (he : site n (cosh α) w = Polynomial.X^(2*n)) :
    h.representation (quotientMatrix (cosh α) w).det ≠ 0 := by
  apply Koszul.nonzero (ρ:=h.representation.toRingHom) _ (translated w) v
    (quotient_mul _ _ he) h.equation (h.response hs) hv
  intro i
  obtain ⟨A,hA,ha⟩ := h.input i
  obtain ⟨M,hM,hm⟩ := hw i
  change h.representation.toRingHom (translated w i) *ᵥ v = 0
  have hc : h.representation.toRingHom (C (w i)) = w i • 1 := h.scalar _
  rw [translated,map_sub,hc,←ha,hA.eq hM,sub_mulVec,hm,smul_mulVec,one_mulVec,sub_self]

theorem nonzero_of_jets (hs : h.jets) : NonzeroAt n α := by
  intro v w hv hw he
  obtain ⟨M,hM,hm⟩ := AtInput.fixed_det (ρ:=h.representation.toRingHom) h.scalar h.input w
  exact ⟨M,hM,by rw [hm]; exact h.quotient_nonzero hs hv hw he⟩

theorem matches_of_jets (hs : h.jets) :
    (poly n).rootMultiplicity (2*cosh α) =
      (Arithmetic.polyC (Arithmetic.xxzPoly n)).rootMultiplicity (2*cosh α) :=
  h.matches (h.nonzero_of_jets hs)

end Pivots

theorem factorization_of_jets (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : AtPositive n) (hu : ∀ α, ∀ h : Pivots n α, h.jets) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = Polynomial.C c * Angle.corrected n :=
  factorization_of_differences n hi he (fun α h => h.nonzero_of_jets (hu α h))

end XXZ.Step65.Det

end
