import AnnalsGibbs.ClaudeTBAPress
import AnnalsGibbs.BondSite
import AnnalsGibbs.GibbsMiddle

/-! The normalized trace over the selected subsystem with the identity restored on a block,
thermal/03_gibbs.tex, lines 153–155. We use the Pauli matrices of
TBA.Chain and the physical tensor product of Gibbs.Bond. Mathlib4
v4.36.0 (Apache 2.0), Fintype.prod_sum factors the sum over Pauli words. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Matrix Finset Product Gibbs Gibbs.Bond Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator

variable {d n : ℕ}

def pauli : Fin 4 → Two := ![1, TBA.Chain.pauliX, TBA.Chain.pauliY, TBA.Chain.pauliZ]

def pauliTensor (p : Fin d → Fin 4) : Physical d := tensor (fun i => pauli (p i))

/-- The exterior factors are identities in either site order. -/
def pauliBlock (r : Bool) (l d k : ℕ) (p : Fin d → Fin 4) : Physical (l+d+k) :=
  join r (join r (1 : Physical l) (pauliTensor p)) (1 : Physical k)

theorem pauli_card (d : ℕ) : Fintype.card (Fin d → Fin 4) = 4^d := by simp

theorem pauli_unitary (p : Fin 4) : pauli p * (pauli p)ᴴ = 1 := by
  ext a b
  fin_cases p <;> cases a <;> cases b <;>
    norm_num [pauli, TBA.Chain.pauliX, TBA.Chain.pauliY, TBA.Chain.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.one_apply, Complex.star_def]

theorem pauliBlock_unitary (r : Bool) (l d k : ℕ) (p : Fin d → Fin 4) :
    pauliBlock r l d k p * (pauliBlock r l d k p)ᴴ = 1 := by
  have he : (pauliTensor p)ᴴ = tensor (fun i => (pauli (p i))ᴴ) := by
    ext x y
    simp only [pauliTensor, tensor, of_apply, conjTranspose_apply, star_prod]
  simp only [pauliBlock, join_adjoint, join_mul, conjTranspose_one, he, one_mul]
  simp only [pauliTensor, tensor_mul, pauli_unitary, tensor_one, join_one]

theorem pauli_complete (a b c e : Bool) :
    ∑ u : Fin 4, pauli u a b * star (pauli u c e) = 2 * (1 : Two) a c * (1 : Two) b e := by
  cases a <;> cases b <;> cases c <;> cases e <;>
    norm_num [Fin.sum_univ_succ, pauli, TBA.Chain.pauliX, TBA.Chain.pauliY,
      TBA.Chain.pauliZ, Matrix.one_apply, Complex.star_def]

theorem pauliTensor_complete (i j : Bits d × Bits d) :
    ∑ p : Fin d → Fin 4, pauliTensor p i.1 i.2 * star (pauliTensor p j.1 j.2) =
      if i = j then (2 : ℂ)^d else 0 := by
  simp only [pauliTensor, tensor, of_apply, star_prod, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (a : Fin d) (u : Fin 4) =>
      pauli u (i.1 a) (i.2 a) * star (pauli u (j.1 a) (j.2 a)))]
  simp only [pauli_complete, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have h (x y : Bits d) : ∏ a, (1 : Two) (x a) (y a) = (1 : Physical d) x y :=
    congrArg (fun A : Physical d => A x y) (tensor_one d)
  rw [h, h]
  by_cases h₁ : i.1 = j.1 <;> by_cases h₂ : i.2 = j.2 <;>
    simp [Matrix.one_apply, Prod.ext_iff, h₁, h₂]

theorem pauliBlock_expansion (r : Bool) (l d k : ℕ) (p : Fin d → Fin 4) :
    pauliBlock r l d k p = ∑ i : Bits d × Bits d,
      pauliTensor p i.1 i.2 • unitBlock r l d k i.1 i.2 := by
  ext x y
  simp only [pauliBlock, unitBlock, join, of_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  simp [ite_and, mul_ite, ite_mul]
  ring

private theorem sum_conjugations {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (a : κ → ι → ℂ) (w : ℂ) (h : ∀ i j, ∑ p, a p i * star (a p j) = if i = j then w else 0)
    (U : ι → Physical n) (X : Physical n) :
    ∑ p, (∑ i, a p i • U i) * X * (∑ i, a p i • U i)ᴴ =
      w • ∑ i, U i * X * (U i)ᴴ := by
  simp only [conjTranspose_sum, conjTranspose_smul, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Finset.smul_sum, smul_smul, mul_comm (star _) _]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, h, ite_smul, zero_smul]
  simp

/-- Average over all 4^d products. The factor 2^d in the completeness
relation leaves the factor 1/2^d in the normalized trace over the selected subsystem. -/
theorem replaceBlock_pauli (r : Bool) (l d k : ℕ) (X : Physical (l+d+k)) :
    replaceBlock r l d k X = ((4 : ℂ)^d)⁻¹ •
      ∑ p, pauliBlock r l d k p * X * (pauliBlock r l d k p)ᴴ := by
  have he := sum_conjugations (fun p (i : Bits d × Bits d) => pauliTensor p i.1 i.2)
    ((2 : ℂ)^d) pauliTensor_complete (fun i => unitBlock r l d k i.1 i.2) X
  simp_rw [pauliBlock_expansion]
  rw [he, Fintype.sum_prod_type, smul_smul, show (4 : ℂ) = 2 * 2 by norm_num,
    mul_pow, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero d (by norm_num : (2 : ℂ) ≠ 0)), mul_one]
  rfl

end XXZ.AnnalsGibbs.Original
