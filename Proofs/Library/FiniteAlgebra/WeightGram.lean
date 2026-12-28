import XXZ.PhaseThreeUpper
import Mathlib.Algebra.BigOperators.Intervals

/-! Degree of the Gram determinant with a separate budget for every
column. In each determinant term each budget is used twice. -/
open Polynomial Matrix Finset
noncomputable section
namespace XXZ.Step37.Upper
open Step33
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem gram_degree_sum (A : κ → Matrix ι ι ℚ[X]) (d : κ → ℕ)
    (h : ∀ i, DegreeLE (A i) (d i)) :
    (traceGram A).natDegree ≤ 2 * ∑ i, d i := by
  let G : Matrix κ κ ℚ[X] := Matrix.of fun i j => trace (A i * A j)
  have hg (i j : κ) : (G i j).natDegree ≤ d i + d j := by
    rw [show G i j = trace (A i * A j) by rfl, trace]
    exact natDegree_sum_le_of_forall_le _ _ fun k _ => ((h i).mul (h j)) k k
  change G.det.natDegree ≤ _
  rw [det_apply]
  apply natDegree_sum_le_of_forall_le
  intro σ _
  have hp : (∏ i, G (σ i) i).natDegree ≤ 2 * ∑ i, d i := by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum (fun i _ => hg (σ i) i)).trans ?_)
    rw [sum_add_distrib,Equiv.sum_comp σ d,two_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs|hs
  · rwa [hs,one_smul]
  · rwa [hs,Units.neg_smul,one_smul,natDegree_neg]

theorem product_degree_sum (n : ℕ) (l : List ℕ) :
    DegreeLE (l.map (transferCoeff n)).prod l.sum := by
  induction l with
  | nil =>
    intro i j
    simp only [List.map_nil,List.prod_nil,Matrix.one_apply,List.sum_nil]
    split <;> simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.sum_cons]
    exact DegreeLE.mul (transferCoeff_natDegree_le n i) ih

theorem M_le_family_sum (n : ℕ) (l : Fin (orderBasis n).1 → List ℕ)
    (φ : ℚ[X] →+* ℂ)
    (hi : LinearIndependent ℂ (fun j => ((l j).map
      (fun k => (transferCoeff n k).map φ)).prod)) :
    M n ≤ 2 * ∑ i, (l i).sum := by
  let b := (orderBasis n).2
  let B : Fin (orderBasis n).1 → order n := fun i => ⟨_,product_mem n (l i)⟩
  have he : LinearIndependent ℂ (fun i => (B i).val.map φ) := by
    simp only [B,product_eval]
    exact hi
  have hd := transition_ne b B φ he
  have hg : traceGram (fun j => (B j).val) ≠ 0 := by
    rw [grm_traceGram_family (jointAlgebra n) b B]
    exact mul_ne_zero (pow_ne_zero _ hd) (grm_tracePoly_ne_zero n (coeffCommute_all n))
  exact (Polynomial.natDegree_le_of_dvd
    (grm_traceGram_dvd_family (jointAlgebra n) b B) hg).trans
      (gram_degree_sum _ _ (fun i => product_degree_sum n (l i)))

end XXZ.Step37.Upper

