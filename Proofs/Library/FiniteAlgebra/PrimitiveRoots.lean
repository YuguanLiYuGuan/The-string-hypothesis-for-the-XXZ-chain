import XXZ.PhaseThreePrimitiveLimit

/-! A common polynomial for all Baxter roots of a given chain.
This is the determinant of FusionPhysicalBaxterDeterminant.lean
from the Lean 4.19 project. Here the explicit triangular recursion
already supplies the common denominator, so the coefficients can be
assembled directly, before performing any physical specialization. -/

noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37

variable {n : ℕ} {q : ℂ}

def spectralMatrix (n : ℕ) : Sq n ℂ[X][X] :=
  Matrix.of fun i j => ∑ k ∈ range (2*n+1), monomial k
    (((cofactor n k (2*n) • cleared n k) i j).map (Int.castRingHom ℂ))

private theorem entry_scale (hq : q ≠ 0) (hs : ‖q‖ < 1) {k : ℕ} (hk : k ≤ 2*n)
    (i j : Word n) :
    (((cofactor n k (2*n) • cleared n k) i j).map (Int.castRingHom ℂ)).eval q =
      numericC q (denominator n (2*n)) * normalizedBaxter n q k i j := by
  rw [eval_map]
  change specializeC q (cofactor n k (2*n) • cleared n k) i j = _
  have h := congrArg (numericC q) (cofactor_mul (n := n) hk)
  rw [map_mul] at h
  rw [specializeC_smul,normalizedBaxter_map _ _ hq hs,smul_smul,h,Matrix.smul_apply,
    smul_eq_mul]

theorem spectralMatrix_det_eval (n : ℕ) (hq : q ≠ 0) (hs : ‖q‖ < 1) (y : ℂ) :
    ((spectralMatrix n).det.map (evalRingHom q)).eval y =
      (numericC q (denominator n (2*n)))^(Fintype.card (Word n)) * (A n q y).det := by
  let ρ : ℂ[X][X] →+* ℂ := (evalRingHom y).comp (mapRingHom (evalRingHom q))
  have he : (spectralMatrix n).map ρ = numericC q (denominator n (2*n)) • A n q y := by
    apply Matrix.ext
    intro i j
    simp only [spectralMatrix,Matrix.map_apply,of_apply,map_sum,ρ,RingHom.comp_apply,
      coe_mapRingHom,map_monomial,coe_evalRingHom,eval_monomial,A,Matrix.sum_apply,
      Matrix.smul_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := entry_scale hq hs (n := n) (Nat.le_of_lt_succ (mem_range.mp hk)) i j
    rw [Matrix.smul_apply,smul_eq_mul] at hk'
    rw [hk']
    ring
  change ρ (spectralMatrix n).det = _
  rw [RingHom.map_det]
  change ((spectralMatrix n).map ρ).det = _
  rw [he,det_smul]

theorem spectralMatrix_det_ne (n : ℕ) : (spectralMatrix n).det ≠ 0 := by
  intro h
  have hn := Complex.exp_ne_zero (-(1:ℂ))
  have hl : ‖Complex.exp (-(1:ℂ))‖ < 1 := by
    simpa using norm_exp_small (η := 1) zero_lt_one
  have he := spectralMatrix_det_eval n hn hl 0
  have hz : A n (Complex.exp (-(1:ℂ))) 0 = 1 := by
    rw [A,sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
    · rw [pow_zero,one_smul,normalizedBaxter_zero]
    · intro k _ hk
      rw [zero_pow hk,zero_smul]
  rw [h,Polynomial.map_zero,eval_zero,hz,det_one,mul_one] at he
  exact pow_ne_zero _ (denominator_ne_complex n (2*n) hn hl) he.symm

theorem spectralMatrix_detects (p : Line n) {z : ℂ} (hz : p.baxter z = 0) :
    ((spectralMatrix n).det.map (evalRingHom p.q)).eval z = 0 := by
  have he : (A n p.q z).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨p.v,p.ne,by rw [p.eigen_A,hz,zero_smul]⟩
  rw [spectralMatrix_det_eval _ p.q_ne p.q_lt,he,mul_zero]

/-- The same numbering of a finite multiset as in FcSitesRoots.number_roots. -/
private theorem enumerate {d : ℕ} (m : Multiset ℂ) (h : m.card = d) :
    ∃ v : Fin d → ℂ, Finset.univ.val.map v = m := by
  subst d
  induction m using Quotient.inductionOn with
  | _ l =>
    change ∃ v : Fin l.length → ℂ, Finset.univ.val.map v = (l : Multiset ℂ)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

theorem numbered_baxter (p : Line n) :
    ∃ v : Fin (2*n) → ℂ, (∀ z, p.baxter z = ∏ i, (z - v i)) ∧
      ∀ i, v i ≠ 0 ∧ ((spectralMatrix n).det.map (evalRingHom p.q)).eval (v i) = 0 := by
  let A := FcWronskian.A n p.w
  obtain ⟨hm,hd,ho⟩ := FcWronskian.A_leading n p.w
  obtain ⟨v,hv⟩ := enumerate A.roots ((IsAlgClosed.splits A).natDegree_eq_card_roots.symm.trans hd)
  have hz (i) : p.baxter (v i) = 0 := by
    change A.IsRoot (v i)
    rw [← mem_roots hm.ne_zero,← hv]
    exact Multiset.mem_map.mpr ⟨i,Finset.mem_def.mp (mem_univ i),rfl⟩
  refine ⟨v,?_,fun i => ⟨?_,spectralMatrix_detects p (hz i)⟩⟩
  · intro z
    have h := (IsAlgClosed.splits A).eval_eq_prod_roots_of_monic hm z
    rw [← hv] at h
    simpa only [Line.baxter,A,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using h
  · intro he
    rw [coeff_zero_eq_eval_zero,← he] at ho
    exact one_ne_zero (ho.symm.trans (hz i))

end XXZ.Step61.Fixed.Comparison
