import XXZ.Paper93BGAReal

/-! Appendix A.3. The homogeneous recovered matrices have distinct
joint characters at every regular real point. Cyclicity ensures that
their diagonal entries separate every pair of columns. -/
noncomputable section
open Matrix MvPolynomial
namespace XXZ.Paper93B.HR
open Step33 Step37 FcWronskian Step61.Site Step65.Det
variable {n : ℕ} {α : ℂ} {x : ℝ} {P : Formula n} {θ : FcSite n}

theorem recovered_commute (he : Eligible P α θ) (j k : Index n) :
    Commute (recovered P (α,θ) j) (recovered P (α,θ) k) :=
  applied_commute (P j) (P k) he.1 θ

/-- A diagonal representation with a cyclic vector separates the
coordinate lines. The argument refines the surjectivity step of GA.real_split. -/
private theorem diagonal_separates (h : Pivots n α)
    {W : FcMat n} {F : Inputs n →ₐ[ℂ] (Word n → ℂ)} (hu : IsUnit W)
    (he : ∀ A, h.representation A * W = W * diagonal (F A)) :
    Function.Injective (fun i : Word n => fun j : Index n => F (X j) i) := by
  obtain ⟨v,hv⟩ := GA.cyclic h
  obtain ⟨w,hw⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  have ha (a : Word n → ℂ) : ∃ Q, ∀ i, F Q i * w i = a i := by
    obtain ⟨_,⟨⟨Q,rfl⟩,hq⟩,_⟩ := hv (W *ᵥ a)
    change h.representation Q *ᵥ v = W *ᵥ a at hq
    rw [←hw,mulVec_mulVec,he,←mulVec_mulVec] at hq
    have hqa := Matrix.mulVec_injective_iff_isUnit.mpr hu hq
    exact ⟨Q,fun i => (mulVec_diagonal _ _ i).symm.trans (congrFun hqa i)⟩
  intro i k hik
  have hv' (Q : Inputs n) : F Q i = F Q k := by
    induction Q using MvPolynomial.induction_on with
    | C c => simp [←MvPolynomial.algebraMap_eq]
    | add A B hA hB => rw [map_add,Pi.add_apply,Pi.add_apply,hA,hB]
    | mul_X A j hA =>
      have hj : F (X j) i = F (X j) k := congrFun hik j
      rw [map_mul,Pi.mul_apply,Pi.mul_apply,hA,hj]
  by_contra hne
  obtain ⟨Q,hQ⟩ := ha 1
  have hk : w k ≠ 0 := right_ne_zero_of_mul_eq_one (hQ k)
  obtain ⟨A,hA⟩ := ha (Pi.single i 1)
  have hi : F A i ≠ 0 := left_ne_zero_of_mul_eq_one (by simpa using hA i : F A i * w i = 1)
  have hz : F A k * w k = 0 := by simpa [Ne.symm hne] using hA k
  exact mul_ne_zero ((hv' A) ▸ hi) hk hz

theorem diagonal_frame (h : Flat.Regular n (2*Complex.cosh α))
    (hx : (x:ℂ) = 2*Complex.cosh α) (hr : UnscaledRead P) (he : Eligible P α 0) :
    ∃ W : FcMat n, ∃ w : Word n → Index n → ℂ, IsUnit W.det ∧ Function.Injective w ∧
      ∀ j, recovered P (α,0) j * W = W * Matrix.diagonal (fun i => w i j) := by
  obtain ⟨W,F,hu,hd⟩ := GA.diagonal_action (GA.pivots h) hx
  refine ⟨W,fun i j => F (X j) i,(Matrix.isUnit_iff_isUnit_det W).mp hu,
    diagonal_separates (GA.pivots h) hu hd,?_⟩
  intro j
  obtain ⟨M,hM,hj⟩ := (GA.pivots h).input j
  have hh : recovered P (α,0) j = (GA.pivots h).representation (X j) :=
    ((hr.atCenter he j).eq hM).trans hj
  rw [hh]
  exact hd _

end XXZ.Paper93B.HR
