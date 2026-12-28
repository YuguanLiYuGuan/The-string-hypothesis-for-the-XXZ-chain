import XXZ.PhaseThreeBaxter
import XXZ.PhaseThreeImaginary

/-! Positive real anisotropy. Use the homogeneous maximal minors from
PhaseThreeBaxterGeneric directly on the simultaneous basis from
PhaseThreeImaginary. The coefficient polynomial is in sinh²(v). -/

noncomputable section
open Polynomial Matrix Complex
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℝ}

theorem real_basis (n : ℕ) (hη : 0 < η) :
    ∃ (v : Module.Basis (Word n) ℂ (Word n → ℂ)) (τ : FcParameter → Word n → ℂ),
      ∀ u i, T n η u.val *ᵥ v i = τ u i • v i := by
  obtain ⟨v,hv⟩ := fc_real_basis n (2*Real.cosh η)
  have hn : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh, ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  have hm (u : FcParameter) :
      T n η u.val ∈ fcAlgebra n ((2*Real.cosh η : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_cosh]
    exact fc_homogeneous_complex_mem n hn u.val
  choose τ hτ using fun u => hv _ (hm u)
  exact ⟨v,τ,hτ⟩

def SolvesOnRay (n : ℕ) (η : ℝ) (τ : FcParameter → ℂ) (p : ℂ[X]) : Prop :=
  ∀ u : FcParameter, τ u * normDen n η u.val * p.eval (s (u.val+(η:ℂ)/2)) =
    numeratorA (n := n) 0 η u.val * p.eval (s ((u.val:ℂ)-(η:ℂ)/2)) +
    numeratorD (n := n) 0 η u.val * p.eval (s (u.val+3*(η:ℂ)/2))

theorem real_baxter (hη : 0 < η) {v : Word n → ℂ} (hv : v ≠ 0)
    (τ : FcParameter → ℂ) (he : ∀ u : FcParameter, T n η u.val *ᵥ v = τ u • v) :
    ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ SolvesOnRay n η τ p := by
  unfold Step60.Fusion.T at he
  let A (u : FcParameter) (j : Fin (n+1)) := rowValue η u.val (normDen n η u.val * τ u)
    (numeratorA (n := n) 0 η u.val) (numeratorD (n := n) 0 η u.val) j.val
  have hd (w : Fin (n+1) → FcParameter) :
      (Matrix.of fun i j => A (w i) j).det = 0 := by
    have hm := alt_eigen (fun i => siteRow 0 η (w i).val) (fun i => A (w i)) v
      (fun i j => rowOp_eigen _ _ _ _ _ _ _ (by rw [smul_mulVec,he,smul_smul]) _)
    rw [homogeneous_minor n hη w,zero_mulVec] at hm
    exact (smul_eq_zero.mp hm.symm).resolve_right hv
  obtain ⟨c,hc,h⟩ := common_kernel A hd
  refine ⟨ofCoeffs c,ofCoeffs_ne c hc,ofCoeffs_degree c,?_⟩
  intro u
  have h' := h u
  unfold A at h'
  rw [row_sum,sub_eq_zero] at h'
  simp only [ofCoeffs_eval,mul_comm (τ u)]
  exact h'

theorem real_basis_baxter (n : ℕ) (hη : 0 < η) :
    ∃ (v : Module.Basis (Word n) ℂ (Word n → ℂ))
      (τ : Word n → FcParameter → ℂ) (P : Word n → ℂ[X]),
      ∀ i, P i ≠ 0 ∧ (P i).natDegree ≤ n ∧ SolvesOnRay n η (τ i) (P i) ∧
        ∀ u : FcParameter, T n η u.val *ᵥ v i = τ i u • v i := by
  obtain ⟨v,τ,he⟩ := real_basis n hη
  choose P hP hd hs using fun i =>
    real_baxter hη (v.ne_zero i) (fun u => τ u i) (fun u => he u i)
  exact ⟨v,fun i u => τ u i,P,fun i => ⟨hP i,hd i,hs i,fun u => he u i⟩⟩

end XXZ.Step61.Fixed.Comparison
