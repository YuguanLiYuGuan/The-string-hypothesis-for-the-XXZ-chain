import XXZ.Paper93BGAQuotient
import XXZ.PhaseFourSiteFrame

/-! Over a real nonexceptional X the entire homogeneous fibre algebra
splits as a product of D copies of the ground field. -/
noncomputable section
open Complex Matrix Finset MvPolynomial
namespace XXZ.Paper93B.GA
open Step33 Step37 FcWronskian Step61.Site Step65.Det Bethe

variable {n : ℕ} {α : ℂ}

theorem diagonal_action (h : Pivots n α) {x : ℝ} (hx : (x:ℂ) = 2*cosh α) :
    ∃ (W : FcMat n) (F : Inputs n →ₐ[ℂ] (Word n → ℂ)), IsUnit W ∧
      ∀ Q, h.representation Q * W = W * diagonal (F Q) := by
  obtain ⟨U,H,hU⟩ := frame_exists n x
  have hh := hU.action.self_of_nhds
  rw [hx] at hh
  let W := H (2*cosh α)
  let p := Projection.actual n
  have hp (i : Word n) : ∃ a, p.member α i * W = W * diagonal a :=
    ⟨_,hh.2 _ (p.basis i).property⟩
  choose a ha using hp
  have hv (i : Index n) : ∃ e, h.representation (X i) * W = W * diagonal e := by
    let M := h.representation (X i)
    have hM : (∑ j, p.coefficient α M j • p.member α j) = M :=
      (image h p M).mp ⟨X i,rfl⟩
    refine ⟨∑ j, p.coefficient α M j • a j,?_⟩
    change M * W = W * (diagonalLinearMap (Word n) ℂ ℂ) _
    conv_lhs => lhs;rw [← hM]
    simp only [Matrix.sum_mul,Matrix.smul_mul,ha,map_sum,map_smul,
      Matrix.mul_sum,Matrix.mul_smul,diagonalLinearMap_apply]
    rfl
  choose e he using hv
  let F : Inputs n →ₐ[ℂ] (Word n → ℂ) := MvPolynomial.aeval e
  refine ⟨W,F,(Matrix.isUnit_iff_isUnit_det _).mpr hh.1,fun Q => ?_⟩
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have hc : F (C c) = c • (1 : Word n → ℂ) := by
      rw [←MvPolynomial.algebraMap_eq,F.commutes,Algebra.algebraMap_eq_smul_one]
    rw [h.scalar,hc,diagonal_smul,show diagonal (1:Word n → ℂ) = 1 from diagonal_one,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one]
  | add A B ha hb => rw [map_add,add_mul,ha,hb,map_add,←mul_add,diagonal_add] <;> rfl
  | mul_X A i ha =>
    rw [map_mul,Matrix.mul_assoc,he,←Matrix.mul_assoc,ha,Matrix.mul_assoc,
      diagonal_mul_diagonal,map_mul,show F (X i) = e i by simp [F]]
    rfl

theorem real_split (h : Flat.Regular n (2*cosh α)) {x : ℝ} (hx : (x:ℂ) = 2*cosh α) :
    Nonempty ((Inputs n ⧸ equations n (cosh α)) ≃ₐ[ℂ] (Word n → ℂ)) := by
  let ρ := (pivots h).representation
  obtain ⟨W,F,hu,he⟩ := diagonal_action (pivots h) hx
  have hk : RingHom.ker F = equations n (cosh α) := by
    rw [←faithful h]
    ext Q
    change F Q = 0 ↔ ρ Q = 0
    have hQ : ρ Q * W = W * diagonal (F Q) := he Q
    constructor
    · intro hz
      apply hu.mul_left_inj.mp
      rw [hQ,hz,show diagonal (0:Word n → ℂ) = 0 from diagonal_zero,mul_zero,zero_mul]
    intro hz
    apply diagonal_injective
    apply hu.mul_right_inj.mp
    rw [←hQ,hz,zero_mul,show diagonal (0:Word n → ℂ) = 0 from diagonal_zero,mul_zero]
  obtain ⟨v,hv⟩ := cyclic (pivots h)
  obtain ⟨w,rfl'⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu v
  have hp (a : Word n → ℂ) : ∃ Q, ∀ i, F Q i * w i = a i := by
    obtain ⟨M,⟨⟨Q,rfl⟩,hq⟩,_⟩ := hv (W *ᵥ a)
    change ρ Q *ᵥ v = W *ᵥ a at hq
    have hQ : ρ Q * W = W * diagonal (F Q) := he Q
    rw [←rfl',mulVec_mulVec,hQ,←mulVec_mulVec] at hq
    have hqa := Matrix.mulVec_injective_iff_isUnit.mpr hu hq
    exact ⟨Q,fun i => (mulVec_diagonal _ _ i).symm.trans (congrFun hqa i)⟩
  obtain ⟨Q,hQ⟩ := hp 1
  have hw (i) : w i ≠ 0 := right_ne_zero_of_mul_eq_one (hQ i)
  have hf : Function.Surjective F := by
    intro b
    obtain ⟨P,hP⟩ := hp (fun i => b i * w i)
    exact ⟨P,funext fun i => mul_right_cancel₀ (hw i) (hP i)⟩
  rw [←hk]
  exact ⟨Ideal.quotientKerAlgEquivOfSurjective hf⟩

end XXZ.Paper93B.GA
