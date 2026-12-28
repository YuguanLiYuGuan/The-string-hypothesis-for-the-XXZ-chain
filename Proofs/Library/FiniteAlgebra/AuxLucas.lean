import XXZ.PhaseThreeAuxKernel
import XXZ.FcLeading

/-! Step 61 (5). Ordered monomials x₊^i x₋^j only occur symmetrically,
or in a divided difference. The two recurrences avoid division at coincident
arguments. Cf. FcLeading for the top coefficients of argSum and argProd. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Auxiliary
open Step37.FcWronskian

def lucas (z : ℂ) (U V : ℂ[X]) : ℕ → ℂ[X]
  | 0 => U
  | 1 => V
  | k+2 => lucas z U V (k+1) * argSum z - lucas z U V k * argProd z

theorem argSum_head (z : ℂ) : (argSum z).natDegree ≤ 1 ∧ (argSum z).coeff 1 = 2*z := by
  refine ⟨natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
    (by rw [natDegree_C]; exact Nat.zero_le 1),?_⟩
  rw [argSum,coeff_add,coeff_C_mul,coeff_X_one,coeff_C_of_ne_zero one_ne_zero,mul_one,add_zero]

theorem argProd_head (z : ℂ) (k : ℕ) :
    (argProd z ^ k).natDegree ≤ 2*k ∧ (argProd z ^ k).coeff (2*k) = 1 := by
  have he : (argProd z ^ k).natDegree = 2*k := by
    rw [argProd,← pow_mul, (monic_X_sub_C _).natDegree_pow,natDegree_X_sub_C, mul_one]
  exact ⟨he.le,by rw [← he]; exact (((monic_X_sub_C _).pow _).pow _).coeff_natDegree⟩

theorem lucas_head {z : ℂ} {U V : ℂ[X]} (d : Seq)
    (hu : U.natDegree ≤ 0) (hv : V.natDegree ≤ 1)
    (eu : U.coeff 0 = d 0) (ev : V.coeff 1 = d 1)
    (rec : ∀ i, d (i+2) = d (i+1) * (2*z) - d i) (j : ℕ) :
    (lucas z U V j).natDegree ≤ j ∧ (lucas z U V j).coeff j = d j := by
  induction j using Nat.twoStepInduction with
  | zero => exact ⟨hu,eu⟩
  | one => exact ⟨hv,ev⟩
  | more j h₀ h₁ =>
    have h := argSum_head z
    have g : (argProd z).natDegree ≤ 2 ∧ (argProd z).coeff 2 = 1 := by
      simpa using argProd_head z 1
    rw [lucas]
    constructor
    · exact (natDegree_sub_le_of_le (natDegree_mul_le_of_le h₁.1 h.1)
        (natDegree_mul_le_of_le h₀.1 g.1)).trans (le_of_eq (max_self _))
    · rw [coeff_sub, coeff_mul_add_eq_of_natDegree_le h₀.1 g.1,
        show j+2=j+1+1 by omega, coeff_mul_add_eq_of_natDegree_le h₁.1 h.1,
        h₀.2,h₁.2,g.2,h.2,mul_one]
      exact (rec j).symm

def pos (z : ℂ) := lucas z 1 (C (1/2) * argSum z)
def neg (z : ℂ) := lucas z 0 (1+X)

theorem pair_eval {v w y z : ℂ} (hs : (argSum z).eval y = v+w)
    (hp : (argProd z).eval y = v*w) (i : ℕ) :
    2 * (pos z i).eval y = v^i + w^i ∧
    (v-w) * (neg z i).eval y = (1+y)*(v^i-w^i) := by
  induction i using Nat.twoStepInduction with
  | zero => simp [pos,neg,lucas]; norm_num
  | one =>
    simp only [pos,neg,lucas,eval_mul,eval_C,eval_add,eval_one,eval_X,hs,pow_one]
    constructor <;> ring
  | more i h₀ h₁ =>
    unfold pos neg at *
    rw [lucas,lucas]
    simp only [eval_sub,eval_mul,hs,hp]
    constructor
    · linear_combination (v+w)*h₁.1 - v*w*h₀.1
    · linear_combination (v+w)*h₁.2 - v*w*h₀.2

end XXZ.Step61.Auxiliary

