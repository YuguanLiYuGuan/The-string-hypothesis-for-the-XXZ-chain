import AnnalsGibbs.ClaudeTBATayA
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Mixed derivatives in the inverse temperatures and Taylor coefficients in the total inverse temperature (12_endpoints.tex:236-237,
"these identities hold modulo each β_i²").

For a smooth function Φ on a Banach space and a curve S with S(0) = 0, S'(0) = v, the mixed derivative of Φ(Σ_i S(β_i)) at
β = 0 is the n-th derivative of Φ(bv) at b = 0.  The implicit function theorem in a commutative Banach algebra shows that the
solution of e^H = 1 - b₁ - b₂ + b₁ e^L + b₂ e^{2L}, L = 𝒦H + S, and its linear response C are analytic functions of the source S
near S = 0.  So the mixed derivatives of a functional of C for a chain with n pairs of sites are the Taylor coefficients for the
integral equations.
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Term

/-! ### Mixed derivatives at zero -/

section Mix
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The mixed derivative as a Taylor coefficient**: for S(0) = 0 and S'(0) = v the mixed derivative of Φ(Σ_i S(β_i)) at β = 0 is
the n-th derivative of Φ(bv) at b = 0.  Only the derivative of S at 0 enters. -/
theorem mixed_curve {S : ℝ → E} {v : E} (S0 : S 0 = 0) (hS : HasDerivAt S v 0) (n : ℕ) : ∀ {Φ : E → F}, ContDiffAt ℝ ω Φ 0 →
    Taylor.mixed n (fun β : Fin n → ℝ => Φ (∑ i, S (β i))) = iteratedDeriv n (fun b : ℝ => Φ (b • v)) 0 := by
  induction n with
  | zero => intro Φ _; simp [Taylor.mixed]
  | succ n ih =>
    intro Φ h
    have hd : ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ Φ x :=
      (h.eventually (by simp)).mono fun x hx => hx.differentiableAt (by simp)
    have h1 : ContDiffAt ℝ ω (fun x => fderiv ℝ Φ x v) 0 := (h.fderiv_right (m := ω) le_top).clm_apply contDiffAt_const
    have c1 : Tendsto (fun β : Fin n → ℝ => ∑ i, S (β i)) (𝓝 0) (𝓝 0) := by
      have h4 : Tendsto (fun β : Fin n → ℝ => ∑ i, S (β i)) (𝓝 0) (𝓝 (∑ _i : Fin n, (0:E))) := by
        refine tendsto_finsetSum _ fun i _ => ?_
        have h5 : Tendsto S (𝓝 0) (𝓝 0) := by simpa [S0] using hS.continuousAt.tendsto
        exact h5.comp ((continuous_apply i).tendsto' _ _ rfl)
      simpa using h4
    have c2 : Tendsto (fun b : ℝ => b • v) (𝓝 0) (𝓝 0) := by
      have : Continuous fun b : ℝ => b • v := continuous_id.smul continuous_const
      simpa using this.tendsto 0
    have e1 : Taylor.d1 (fun β : Fin (n+1) → ℝ => Φ (∑ i, S (β i))) =ᶠ[𝓝 0] fun β : Fin n → ℝ => fderiv ℝ Φ (∑ i, S (β i)) v := by
      filter_upwards [c1.eventually hd] with β hβ
      have h2 : HasFDerivAt Φ (fderiv ℝ Φ (∑ i, S (β i))) (S 0 + ∑ i, S (β i)) := by
        rw [S0, zero_add]; exact hβ.hasFDerivAt
      have h3 := h2.comp_hasDerivAt (0:ℝ) (hS.add_const (∑ i, S (β i)))
      refine Eq.trans ?_ h3.deriv
      unfold Taylor.d1
      congr 1
      funext t
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Function.comp_apply]
    have e2 : deriv (fun b : ℝ => Φ (b • v)) =ᶠ[𝓝 0] fun b => fderiv ℝ Φ (b • v) v := by
      filter_upwards [c2.eventually hd] with b hb
      have h4 : HasDerivAt (fun b : ℝ => b • v) v b := by simpa using (hasDerivAt_id b).smul_const v
      exact (hb.hasFDerivAt.comp_hasDerivAt b h4).deriv
    change Taylor.mixed n (Taylor.d1 _) = _
    rw [Taylor.mixed_congr e1, ih h1, iteratedDeriv_succ', e2.iteratedDeriv_eq n]

end Mix

/-! ### The response to a small source as an analytic function of the source -/

section Local
variable {𝔸 : Type*} [NormedCommRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

theorem exp_smooth : ContDiff ℝ ω (NormedSpace.exp : 𝔸 → 𝔸) :=
  contDiff_iff_contDiffAt.2 fun x => (NormedSpace.exp_analytic (𝕂 := ℝ) x).contDiffAt

/-- e^h as a function of l, relative to the constant solution: 1 - b₁ - b₂ + b₁ e^L + b₂ e^{2L}. -/
def denA (b₁ b₂ L : 𝔸) : 𝔸 := 1 - b₁ - b₂ + b₁ * NormedSpace.exp L + b₂ * NormedSpace.exp ((2:ℝ) • L)

/-- The filling q = (b₁ e^L + 2 b₂ e^{2L}) e^{-H}. -/
def filA (b₁ b₂ L H : 𝔸) : 𝔸 :=
  (b₁ * NormedSpace.exp L + (2:ℝ) • (b₂ * NormedSpace.exp ((2:ℝ) • L))) * NormedSpace.exp (-H)

/-- The equations of a source S and of a linear response to a source w e^{l-h} in the equation for δh: e^H is the function `denA`
of L = 𝒦H + S, and C = q 𝒦C + w e^L e^{-H}. -/
structure Resp (K : 𝔸 →L[ℝ] 𝔸) (b₁ b₂ w S H C : 𝔸) : Prop where
  nl : NormedSpace.exp H = denA b₁ b₂ (K H + S)
  lin : C = filA b₁ b₂ (K H + S) H * K C + w * NormedSpace.exp (K H + S) * NormedSpace.exp (-H)

variable (K : 𝔸 →L[ℝ] 𝔸) (b₁ b₂ w : 𝔸)

theorem denA_smooth : ContDiff ℝ ω (denA b₁ b₂) := by
  unfold denA
  have h := exp_smooth (𝔸 := 𝔸)
  exact (contDiff_const.add (contDiff_const.mul h)).add (contDiff_const.mul (h.comp (contDiff_id.const_smul (2:ℝ))))

/-- The derivative at 0 in H of e^H - den(𝒦H + S). -/
theorem residual_deriv : HasFDerivAt (fun H : 𝔸 => NormedSpace.exp H - denA b₁ b₂ (K H + 0))
    (ContinuousLinearMap.id ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸 (b₁ + (2:ℝ) • b₂)).comp K) 0 := by
  have e0 : HasFDerivAt (NormedSpace.exp : 𝔸 → 𝔸) (1 : 𝔸 →L[ℝ] 𝔸) 0 := hasFDerivAt_exp_zero
  have h1 : HasFDerivAt (fun H : 𝔸 => K H + 0) K 0 := K.hasFDerivAt.add_const 0
  have h2 : HasFDerivAt (fun H : 𝔸 => (2:ℝ) • (K H + 0)) ((2:ℝ) • K) 0 := h1.fun_const_smul 2
  have h3 : HasFDerivAt (fun H : 𝔸 => NormedSpace.exp (K H + 0)) ((1 : 𝔸 →L[ℝ] 𝔸).comp K) 0 := by
    refine HasFDerivAt.comp (g := (NormedSpace.exp : 𝔸 → 𝔸)) (0:𝔸) ?_ h1
    rw [map_zero, add_zero]; exact e0
  have h4 : HasFDerivAt (fun H : 𝔸 => NormedSpace.exp ((2:ℝ) • (K H + 0))) ((1 : 𝔸 →L[ℝ] 𝔸).comp ((2:ℝ) • K)) 0 := by
    refine HasFDerivAt.comp (g := (NormedSpace.exp : 𝔸 → 𝔸)) (0:𝔸) ?_ h2
    rw [map_zero, add_zero, smul_zero]; exact e0
  have h5 := e0.sub (((h3.const_mul b₁).const_add (1 - b₁ - b₂)).add (h4.const_mul b₂))
  refine h5.congr_fderiv ?_
  ext d
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, one_apply_eq_self, ContinuousLinearMap.id_apply, ContinuousLinearMap.mul_apply',
    smul_eq_mul, mul_smul_comm, add_mul, smul_mul_assoc]

/-- **The germ of the response.**  If d ↦ d - (b₁ + 2b₂)𝒦d is bijective, then for small S and H the response C is an analytic
function of S. -/
theorem resp_germ (hK : Function.Bijective fun d : 𝔸 => d - (b₁ + (2:ℝ) • b₂) * K d) :
    ∃ Φ : 𝔸 → 𝔸, ContDiffAt ℝ ω Φ 0 ∧
      ∀ᶠ p : 𝔸 × 𝔸 in 𝓝 (0, 0), ∀ C, Resp K b₁ b₂ w p.1 p.2 C → C = Φ p.1 := by
  set F : 𝔸 × 𝔸 → 𝔸 := fun p => NormedSpace.exp p.2 - denA b₁ b₂ (K p.2 + p.1) with hF
  have cF : ContDiff ℝ ω F := (exp_smooth.comp contDiff_snd).sub
    ((denA_smooth b₁ b₂).comp ((K.contDiff.comp contDiff_snd).add contDiff_fst))
  have F0 : F (0, 0) = 0 := by
    rw [hF]; beta_reduce
    unfold denA
    rw [map_zero, add_zero, smul_zero, NormedSpace.exp_zero]; ring
  set A : 𝔸 →L[ℝ] 𝔸 := ContinuousLinearMap.id ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸 (b₁ + (2:ℝ) • b₂)).comp K with hA
  have hAi : A.IsInvertible := ⟨ContinuousLinearEquiv.ofBijective A (LinearMap.ker_eq_bot.2 hK.1) (LinearMap.range_eq_top.2 hK.2),
    ContinuousLinearMap.ext fun _ => rfl⟩
  have c0 : ContDiffAt ℝ ω F (0, 0) := cF.contDiffAt
  have hd : fderiv ℝ F (0, 0) ∘L .inr ℝ 𝔸 𝔸 = A := by
    have h3 : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) := (cF.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h4 := h3.comp (0:𝔸) (hasFDerivAt_prodMk_right (𝕜 := ℝ) (0:𝔸) (0:𝔸))
    exact h4.unique (residual_deriv K b₁ b₂)
  have hi : (fderiv ℝ F (0, 0) ∘L .inr ℝ 𝔸 𝔸).IsInvertible := by rw [hd]; exact hAi
  set ψ : 𝔸 → 𝔸 := c0.implicitFunction (by simp) hi with hψ
  have cψ : ContDiffAt ℝ ω ψ 0 := c0.contDiffAt_implicitFunction (by simp) hi
  have ψ0 : ψ 0 = 0 := c0.implicitFunction_apply_self (by simp) hi
  have uψ : ∀ᶠ p in 𝓝 ((0:𝔸), (0:𝔸)), F p = 0 → ψ p.1 = p.2 := by
    filter_upwards [c0.eventually_apply_eq_iff_implicitFunction (by simp) hi] with p hp h0
    exact hp.1 (h0.trans F0.symm)
  -- the linear equation
  set L : 𝔸 → 𝔸 := fun S => K (ψ S) + S with hL
  have cL : ContDiffAt ℝ ω L 0 := (K.contDiff.contDiffAt.comp (0:𝔸) cψ).add contDiffAt_id
  have L0 : L 0 = 0 := by rw [hL]; beta_reduce; rw [ψ0, map_zero, add_zero]
  have cE : ∀ {g : 𝔸 → 𝔸}, ContDiffAt ℝ ω g 0 → ContDiffAt ℝ ω (fun S => NormedSpace.exp (g S)) 0 := fun hg =>
    exp_smooth.contDiffAt.comp (0:𝔸) hg
  have cq : ContDiffAt ℝ ω (fun S => filA b₁ b₂ (L S) (ψ S)) 0 := by
    unfold filA
    exact ((contDiffAt_const.mul (cE cL)).add ((contDiffAt_const.mul (cE (cL.const_smul (2:ℝ)))).const_smul (2:ℝ))).mul
      (cE cψ.neg)
  set M : 𝔸 → 𝔸 →L[ℝ] 𝔸 := fun S =>
    ContinuousLinearMap.id ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸 (filA b₁ b₂ (L S) (ψ S))).comp K with hM
  have cM : ContDiffAt ℝ ω M 0 :=
    contDiffAt_const.sub (((ContinuousLinearMap.mul ℝ 𝔸).contDiff.contDiffAt.comp (0:𝔸) cq).clm_comp contDiffAt_const)
  have M0 : M 0 = A := by
    rw [hM, hA]; beta_reduce
    rw [L0, ψ0]
    unfold filA
    rw [smul_zero, neg_zero, NormedSpace.exp_zero, mul_one, mul_one, mul_one]
  have hMi : ∀ᶠ S in 𝓝 (0:𝔸), (M S).IsInvertible := by
    obtain ⟨e, he⟩ := hAi
    have h1 := ContinuousLinearEquiv.nhds e
    rw [he, ← M0] at h1
    filter_upwards [cM.continuousAt h1] with S hS using hS
  refine ⟨fun S => (M S).inverse (w * NormedSpace.exp (L S) * NormedSpace.exp (-ψ S)), ?_, ?_⟩
  · have c1 : ContDiffAt ℝ ω (fun S => (M S).inverse) 0 := by
      refine ContDiffAt.comp (g := ContinuousLinearMap.inverse) (0:𝔸) ?_ cM
      rw [M0]; exact hAi.contDiffAt_map_inverse
    exact c1.clm_apply ((contDiffAt_const.mul (cE cL)).mul (cE cψ.neg))
  · filter_upwards [uψ, (continuous_fst.tendsto ((0:𝔸), (0:𝔸))).eventually hMi] with p h1 h2 C hC
    have h3 : ψ p.1 = p.2 := h1 (sub_eq_zero.2 hC.nl)
    have h4 : L p.1 = K p.2 + p.1 := by rw [hL]; beta_reduce; rw [h3]
    have h5 : M p.1 C = w * NormedSpace.exp (L p.1) * NormedSpace.exp (-ψ p.1) := by
      change C - filA b₁ b₂ (L p.1) (ψ p.1) * K C = _
      rw [h4, h3]
      exact sub_eq_of_eq_add' hC.lin
    obtain ⟨e, he⟩ := h2
    beta_reduce
    rw [← h5, ← he, ContinuousLinearMap.inverse_equiv]
    exact (e.symm_apply_apply C).symm

/-- **Mixed derivatives of a response.**  Let S(0) = 0 and S'(0) = v.  A solution C_c(β) of the equations with the source
Σ_i S(β_i) and a solution C_t(b) with the source b v, both near the constant solution, satisfy
∂_{β_1} ⋯ ∂_{β_n} ℓ(C_c(β)) = d^n/db^n ℓ(C_t(b)) at zero, for every bounded functional ℓ. -/
theorem mixed_resp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {K : 𝔸 →L[ℝ] 𝔸} {b₁ b₂ w : 𝔸}
    (hK : Function.Bijective fun d : 𝔸 => d - (b₁ + (2:ℝ) • b₂) * K d) {S : ℝ → 𝔸} {v : 𝔸} (S0 : S 0 = 0)
    (hS : HasDerivAt S v 0) (n : ℕ) {Hc Cc : (Fin n → ℝ) → 𝔸} (hc0 : Tendsto Hc (𝓝 0) (𝓝 0))
    (hc : ∀ᶠ β in 𝓝 (0 : Fin n → ℝ), Resp K b₁ b₂ w (∑ i, S (β i)) (Hc β) (Cc β))
    {Ht Ct : ℝ → 𝔸} (ht0 : Tendsto Ht (𝓝 0) (𝓝 0))
    (ht : ∀ᶠ b in 𝓝 (0:ℝ), Resp K b₁ b₂ w (b • v) (Ht b) (Ct b)) (ℓ : 𝔸 →L[ℝ] G) :
    Taylor.mixed n (fun β => ℓ (Cc β)) = iteratedDeriv n (fun b => ℓ (Ct b)) 0 := by
  obtain ⟨Φ, h1, h2⟩ := resp_germ K b₁ b₂ w hK
  have h3 : ContDiffAt ℝ ω (fun S => ℓ (Φ S)) 0 := ℓ.contDiff.contDiffAt.comp (0:𝔸) h1
  have c1 : Tendsto (fun β : Fin n → ℝ => ∑ i, S (β i)) (𝓝 0) (𝓝 0) := by
    have h4 : Tendsto (fun β : Fin n → ℝ => ∑ i, S (β i)) (𝓝 0) (𝓝 (∑ _i : Fin n, (0:𝔸))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have h5 : Tendsto S (𝓝 0) (𝓝 0) := by simpa [S0] using hS.continuousAt.tendsto
      exact h5.comp ((continuous_apply i).tendsto' _ _ rfl)
    simpa using h4
  have c2 : Tendsto (fun b : ℝ => b • v) (𝓝 0) (𝓝 0) := by
    have : Continuous fun b : ℝ => b • v := continuous_id.smul continuous_const
    simpa using this.tendsto 0
  have e1 : (fun β => ℓ (Cc β)) =ᶠ[𝓝 0] fun β => ℓ (Φ (∑ i, S (β i))) := by
    filter_upwards [hc, (c1.prodMk_nhds hc0).eventually h2] with β a1 a2
    rw [a2 _ a1]
  have e2 : (fun b => ℓ (Ct b)) =ᶠ[𝓝 0] fun b => ℓ (Φ (b • v)) := by
    filter_upwards [ht, (c2.prodMk_nhds ht0).eventually h2] with b a1 a2
    rw [a2 _ a1]
  rw [Taylor.mixed_congr e1, e2.iteratedDeriv_eq n]
  exact mixed_curve S0 hS n h3

end Local

#print axioms mixed_curve
#print axioms resp_germ
#print axioms mixed_resp
end XXZ.AnnalsGibbs.TBA.Plane.Term
end
