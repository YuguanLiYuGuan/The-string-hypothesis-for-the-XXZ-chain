import XXZ.PhaseThreePrimitiveRead
import XXZ.PhaseThreePrimitiveOperator

/-! The Wronskian data on the homogeneous simultaneous basis. At positive
real anisotropy, identify the reconstructed operator with the reciprocal
polynomial in (F) on every line, including at zeros of the polynomial. -/

noncomputable section
open Polynomial Matrix Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Fixed.Comparison
open Step33 Step37 FcWronskian Step60.Fusion

variable {n : ℕ} {η : ℝ}

theorem real_basis_wronskian (n : ℕ) (hη : 0 < η) :
    ∃ (v : Module.Basis (Word n) ℂ (Word n → ℂ))
      (τ : Word n → FcParameter → ℂ) (w : Word n → Index n → ℂ),
      (∀ M ∈ fcAlgebra n ((2*Real.cosh η : ℝ) : ℂ), ∀ i, ∃ μ : ℂ, M *ᵥ v i = μ • v i) ∧
      ∀ i, site n (cosh η) (w i) = X^(2*n) ∧ SolvesOnRay n η (τ i) (Q n (w i)) ∧
        ∀ u : FcParameter, T n η u.val *ᵥ v i = τ i u • v i := by
  obtain ⟨p,hp⟩ := fc_read_eigen_at_sites hη (paired_physical n hη)
  have h0 := mem_of_mem_nhds hp
  have hg : 0 ∈ closure {θ | fcReadGood n η p θ} := by
    refine closure_mono ?_ h0
    rintro θ ⟨v,w,τ,hv,hw,hs,_,_,he⟩
    exact ⟨v,w,hv,hw,hs,he⟩
  obtain ⟨v,hv⟩ := fc_real_basis n (2*Real.cosh η)
  have hn : sinh (η:ℂ) ≠ 0 := by
    rw [← ofReal_sinh, ofReal_ne_zero]
    exact (Real.sinh_pos_iff.mpr hη).ne'
  have hm (u : FcParameter) :
      T n η u.val ∈ fcAlgebra n ((2*Real.cosh η : ℝ) : ℂ) := by
    rw [ofReal_mul, ofReal_ofNat, ofReal_cosh]
    exact fc_homogeneous_complex_mem n hn u.val
  choose w hw using fun i j => hv _ (fcRead_mem hη p j) i
  choose τ hτ using fun i u => hv _ (hm u) i
  refine ⟨v,τ,w,hv,fun i => ⟨?_,read_solve hη h0 (v.ne_zero i) (hτ i) (hw i),hτ i⟩⟩
  have h : mapCoeff n (cosh η) (w i) = fcSiteCoordinates n 0 := by
    funext j
    have hx := ((expressions n (cosh η) j).eigen (l := 0) (by intro; simp) (hw i)).2
    rw [fcRead_identity p 0 hg j,smul_mulVec,one_mulVec,←mapCoeff_eq] at hx
    exact (smul_left_injective ℂ (v.ne_zero i) hx).symm
  simpa using (fcSiteCoordinates_iff n 0 (cosh η) _).mp h

theorem A_centered (n : ℕ) (x : Index n → ℂ) :
    FcWronskian.A n x = C ((4:ℂ)^n) * centered n (Q n x) := by
  apply eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Filter.Eventually.frequently
  filter_upwards [eventually_cofinite_ne (0:ℂ)] with z hz
  have e : (z-1)^2/(4*z) = (z+z⁻¹-2)/4 := by field_simp; ring
  rw [FcWronskian.A_eval n x hz, eval_mul, eval_C, centered_eval (Q_leading n x).2.le hz,
    mul_pow, e, mul_assoc]

theorem A_eigen (hη : 0 < η) {v : Word n → ℂ} {τ : FcParameter → ℂ}
    {x : Index n → ℂ} (hs : SolvesOnRay n η τ (Q n x))
    (he : ∀ u : FcParameter, T n η u.val *ᵥ v = τ u • v) (y : ℂ) :
    Comparison.A n (exp (-(η:ℂ))) y *ᵥ v = (FcWronskian.A n x).eval y • v := by
  have hr := residual_of_ray η (onLine_ray hη (Q_leading n x).2.le hs he)
  have h := reconstructed_value (exp_ne_zero _) (norm_exp_small hη) hr
    (centered_degree n (Q n x)) y
  have h0 := (A_leading n x).2.2
  rw [A_centered,coeff_C_mul] at h0
  rw [A_centered,eval_mul,eval_C,← smul_smul,← h,smul_smul,h0,one_smul]

theorem A_square (n : ℕ) (hη : 0 < η) :
    Comparison.A n (exp (-(η:ℂ))) (-exp (-(η:ℂ))) ^ 2 =
      (4*exp (-(η:ℂ)))^(2*n) • (1 : Sq n ℂ) := by
  obtain ⟨v,τ,w,_,hw⟩ := real_basis_wronskian n hη
  apply sub_eq_zero.mp
  apply zero_of_span _ v v.span_eq
  intro i
  obtain ⟨hf,hs,he⟩ := hw i
  rw [sub_mulVec,smul_mulVec,one_mulVec,sq,← mulVec_mulVec,A_eigen hη hs he,
    mulVec_smul,A_eigen hη hs he,smul_smul,← sq,A_homogeneous_sq n (w i) η hf,sub_self]

end XXZ.Step61.Fixed.Comparison
