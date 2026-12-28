import XXZ.Paper93BGAReal
import XXZ.Paper93BGBReal

/-! Every solution of the homogeneous Wronskian equations on the
regular real axis occurs on a physical joint eigenline. -/
noncomputable section
open Matrix MvPolynomial
namespace XXZ.Paper93B.HR
open Step33 Step37 FcWronskian Step61.Site Step65.Det
variable {n : ℕ} {α : ℂ} {x : ℝ} {w : Index n → ℂ}

theorem regular_parameter (hx : x ∈ Set.Ioo (-2:ℝ) 2) (he : x ∉ GB.exceptions n) :
    Flat.Regular n (x:ℂ) := by
  refine ⟨?_,?_,?_⟩
  · norm_cast
    exact ne_of_gt hx.1
  · norm_cast
    exact ne_of_lt hx.2
  intro s hs hsn
  rw [Step65.Angle.psi,Polynomial.eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro r hr
  rw [Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,sub_ne_zero]
  intro hz
  obtain ⟨hp,hq,hc⟩ := Step65.Angle.valid hs hr
  have hm : x ∈ Step70.Shift.grid n := by
    refine Finset.mem_biUnion.mpr ⟨s,Finset.mem_range.mpr (by omega),?_⟩
    exact Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨hp,hq⟩,hc.symm⟩,(Complex.ofReal_injective hz).symm⟩
  exact he (by simp [GB.exceptions,hm])

private theorem vanishes (h : Flat.Regular n (2*Complex.cosh α))
    (hw : site n (Complex.cosh α) w = Polynomial.X^(2*n))
    {P : Inputs n} (hp : (GA.pivots h).representation P = 0) :
    eval w P = 0 := by
  have hk : GA.equations n (Complex.cosh α) ≤ RingHom.ker (eval w) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : (finSumFinEquiv i).val < 2*n := by
      rw [two_mul]; exact (finSumFinEquiv i).isLt
    apply RingHom.mem_ker.mpr
    rw [coordinate_eval,mapCoeff,hw,Polynomial.coeff_X_pow,ite_eq_right hi.ne]
  rw [← GA.faithful h] at hk
  exact RingHom.mem_ker.mp (hk (RingHom.mem_ker.mpr hp))

/-- A product of linear polynomials would separate a missing point
from all diagonal characters, contradicting faithfulness. -/
private theorem occurs (h : Flat.Regular n (2*Complex.cosh α))
    (hw : site n (Complex.cosh α) w = Polynomial.X^(2*n))
    {W : FcMat n} {F : Inputs n →ₐ[ℂ] (Word n → ℂ)} (hu : IsUnit W)
    (he : ∀ P, (GA.pivots h).representation P * W = W * diagonal (F P)) :
    ∃ i, ∀ j, w j = F (X j) i := by
  classical
  by_contra! hm
  choose j hj using hm
  let A (i : Word n) : Inputs n := X (j i) - C (F (X (j i)) i)
  let P := ∏ i, A i
  have hz : F P = 0 := by
    funext i
    simp only [P,map_prod,Finset.prod_apply,Pi.zero_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [A,←MvPolynomial.algebraMap_eq]
  have hp : (GA.pivots h).representation P = 0 := by
    apply hu.mul_left_inj.mp
    rw [he,hz,show diagonal (0:Word n → ℂ) = 0 from diagonal_zero,mul_zero,zero_mul]
  have hn : eval w P ≠ 0 := by
    rw [show P = ∏ i, A i from rfl,map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa [A,sub_ne_zero] using hj i
  exact hn (vanishes h hw hp)

theorem physical_line (h : Flat.Regular n (2*Complex.cosh α))
    (hx : (x:ℂ) = 2*Complex.cosh α)
    (hw : site n (Complex.cosh α) w = Polynomial.X^(2*n)) :
    ∃ v : Word n → ℂ, v ≠ 0 ∧ ∀ j, EvalAt α v (fun p => p.w j) (w j) := by
  obtain ⟨W,F,hu,he⟩ := GA.diagonal_action (GA.pivots h) hx
  obtain ⟨i,hi⟩ := occurs h hw hu he
  refine ⟨W.col i,?_,?_⟩
  · intro hz
    have h0 : W *ᵥ Pi.single i 1 = W *ᵥ 0 := by rw [mulVec_single_one,hz,mulVec_zero]
    have hh := Matrix.mulVec_injective_iff_isUnit.mpr hu h0
    simpa using congrFun hh i
  intro j
  obtain ⟨M,hM,hv⟩ := (GA.pivots h).input j
  refine ⟨M,hM,?_⟩
  rw [hv,hi]
  funext k
  change ((GA.pivots h).representation (X j) * W) k i = F (X j) i * W k i
  rw [he,mul_diagonal,mul_comm]

end XXZ.Paper93B.HR
