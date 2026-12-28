/- Port of this project's lean/XXZ/BetheCommonPolynomial.lean to Lean 4.36. -/
import XXZ.BetheJointStability

/-! Pointwise spectral membership of a polynomial in a commuting matrix
family on infinitely many parameters gives a single common eigenvector. -/

noncomputable section
open Matrix Polynomial Finset
open scoped Polynomial
namespace XXZ.Bethe

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def polyValue (P : Matrix ι ι ℂ[X]) (x : ℂ) : Matrix ι ι ℂ :=
  P.map (evalRingHom x)

private def polyCoeff (P : Matrix ι ι ℂ[X]) (i : ℕ) : Matrix ι ι ℂ :=
  fun r s => (P r s).coeff i

omit [DecidableEq ι] in
private theorem coeff_commutes (P : Matrix ι ι ℂ[X]) (K : Matrix ι ι ℂ)
    {S : Set ℂ} (inf : S.Infinite) (h : ∀ x ∈ S, Commute (polyValue P x) K) (i : ℕ) :
    Commute (polyCoeff P i) K := by
  ext r s
  let f := ∑ l, P r l * C (K l s)
  let g := ∑ l, C (K r l) * P l s
  have eq : f=g := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply inf.mono
    intro x hx
    change f.eval x = g.eval x
    simpa only [f,g,eval_finsetSum,eval_mul,eval_C,Matrix.mul_apply,polyValue,
      Matrix.map_apply,coe_evalRingHom] using congrFun (congrFun (h x hx).eq r) s
  have c := congrArg (fun p : ℂ[X] => p.coeff i) eq
  simpa only [f,g,finsetSum_coeff,coeff_mul_C,coeff_C_mul,polyCoeff,Matrix.mul_apply] using c



/-- If a polynomial is a pointwise eigenvalue on an infinite set of commuting
evaluations, some nonzero vector has that eigenvalue for every evaluation.
Defective matrices are allowed. -/
theorem common_vector_of_polynomial_spectrum (d : ℕ) (P : Matrix ι ι ℂ[X]) (p : ℂ[X])
    (bound : ∀ r s, (P r s).natDegree≤d)
    {S : Set ℂ} (inf : S.Infinite)
    (comm : ∀ x ∈ S, ∀ y ∈ S, Commute (P.map (evalRingHom x)) (P.map (evalRingHom y)))
    (spectral : ∀ x ∈ S, p.eval x ∈ spectrum ℂ (P.map (evalRingHom x))) :
    ∃ v : ι → ℂ, v≠0 ∧ ∀ x : ℂ, (P.map (evalRingHom x)).mulVec v=p.eval x • v := by
  classical
  let A (i : Fin (d+1)) := polyCoeff P i.val
  have coefComm (i j : Fin (d+1)) : Commute (A i) (A j) := by
    apply coeff_commutes P _ inf
    intro y hy
    exact (coeff_commutes P _ inf (fun x hx => comm x hx y hy) j).symm
  have mat (x : ℂ) : P.map (evalRingHom x) = ∑ i, x^i.val • A i := by
    ext r s
    change (P r s).eval x = _
    rw [eval_eq_sum_range' (by have := bound r s; omega : (P r s).natDegree<d+1),←Fin.sum_univ_eq_sum_range]
    simp [Matrix.sum_apply, A, polyCoeff, smul_eq_mul, mul_comm]
  let tuple (b : Fin (d+1) → ℂ) : ℂ[X] := ∑ i, monomial i.val (b i)
  have ev (b : Fin (d+1) → ℂ) (x : ℂ) : (tuple b).eval x = ∑ i, x^i.val*b i := by
    simp [tuple, eval_finsetSum, mul_comm]
  let vals (i : Fin (d+1)) := (A i).charpoly.roots.toFinset
  let bad := (Fintype.piFinset vals).biUnion fun b => ((tuple b)-p).roots.toFinset
  obtain ⟨x,hx,good⟩ := inf.exists_notMem_finset bad
  obtain ⟨b,v,vn,he,w⟩ := joint_for_combination A coefComm x (p.eval x) (mat x ▸ spectral x hx)
  have mb : b ∈ Fintype.piFinset vals := by
    apply Fintype.mem_piFinset.mpr
    intro i
    exact Multiset.mem_toFinset.mpr ((spectral_root_iff _ _).mpr
      ((WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,vn,he i⟩))
  have eq : tuple b=p := by
    by_contra ne
    apply good
    apply mem_biUnion.mpr
    refine ⟨b,mb,Multiset.mem_toFinset.mpr ((mem_roots (sub_ne_zero.mpr ne)).mpr ?_)⟩
    simp only [IsRoot.def, eval_sub, ev,w,sub_self]
  refine ⟨v,vn,fun y => ?_⟩
  rw [mat,weighted_mulVec A y v b he, ←ev,eq]

end XXZ.Bethe
