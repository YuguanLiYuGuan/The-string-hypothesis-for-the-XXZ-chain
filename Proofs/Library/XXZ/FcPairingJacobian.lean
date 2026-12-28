import XXZ.FcPairingFactors
import Mathlib.Analysis.Calculus.LogDeriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Block

/-! Elimination at a regular solution of (F). In coordinates v and
b_j = T(z_j), the two residuals at j are C_± + b_j A_±. Both derivatives
of their ratio include the moving evaluation nodes. The determinant
hypothesis here concerns these evaluated residuals. -/

noncomputable section
open Polynomial Complex Matrix
namespace XXZ.Step37.FcPairing
open FcWronskian
variable {n : ℕ}

/-- The v partial derivatives of the evaluated residual at fixed b. -/
def residualJacobian (P : ℂ[X]) (η : ℂ) (v b : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => deriv (fun t =>
    siteValue P η (Function.update v j t) i + b i * factor η (Function.update v j t) i) (v j)

/-- Jacobian of the two evaluated residuals, with columns v then b. -/
def jointJacobian (P : ℂ[X]) (η : ℂ) (v b : Fin n → ℂ) : Matrix (Index n) (Index n) ℂ :=
  fromBlocks (residualJacobian P η v b) (diagonal (factor η v))
    (residualJacobian P (-η) v b) (diagonal (factor (-η) v))

/-- Rows are derivative indices and columns are equation indices, as in
the mixed scalar product. A logarithmic derivative means f'/f. -/
def gaudin (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j i => logDeriv (fun t =>
    Y P (-η) (Function.update v j t) i / Y P η (Function.update v j t) i) (v j)

private theorem ratio_deriv (f g a b : ℂ → ℂ) (w u : ℂ)
    (hf : DifferentiableAt ℂ f u) (hg : DifferentiableAt ℂ g u)
    (ha : DifferentiableAt ℂ a u) (hb : DifferentiableAt ℂ b u)
    (hf0 : f u ≠ 0) (hg0 : g u ≠ 0) (ha0 : a u ≠ 0) (hb0 : b u ≠ 0)
    (he : f u = -(w * a u)) (hk : g u = -(w * b u)) :
    logDeriv (fun t => -(g t * a t) / -(f t * b t)) u =
      deriv (fun t => g t + w * b t) u / g u -
      deriv (fun t => f t + w * a t) u / f u := by
  simp only [neg_div_neg_eq]
  rw [logDeriv_fun_div (f := fun t => g t * a t) (g := fun t => f t * b t) u (mul_ne_zero hg0 ha0) (mul_ne_zero hf0 hb0) (hg.mul ha) (hf.mul hb),
      logDeriv_fun_mul u hg0 ha0 hg ha, logDeriv_fun_mul u hf0 hb0 hf hb,
      deriv_fun_add hg (hb.const_mul w), deriv_fun_add hf (ha.const_mul w),
      deriv_const_mul _ hb, deriv_const_mul _ ha]
  simp only [logDeriv_apply]
  field_simp
  rw [he, hk]
  ring

private theorem update_diff (v : Fin n → ℂ) (i j : Fin n) :
    DifferentiableAt ℂ (fun t => Function.update v j t i) (v j) := by
  by_cases hij : i = j
  · subst i
    simp
  · simp only [Function.update_of_ne hij]
    exact differentiableAt_const _

private theorem site_diff (P : ℂ[X]) (η : ℂ) (v : Fin n → ℂ) (i j : Fin n) :
    DifferentiableAt ℂ (fun t => siteValue P η (Function.update v j t) i) (v j) :=
  P.differentiableAt.comp _ (((update_diff v i j).add_const (η/2)).csinh.pow 2)

private theorem factor_diff (η : ℂ) (v : Fin n → ℂ) (i j : Fin n) :
    DifferentiableAt ℂ (fun t => factor η (Function.update v j t) i) (v j) := by
  refine (((update_diff v i j).add_const (η/2)).ccosh.pow 2).mul ?_
  exact DifferentiableAt.fun_finsetProd fun k _ =>
    (((update_diff v i j).add_const η).csinh.pow 2).sub ((update_diff v k j).csinh.pow 2)

variable {η : ℂ} {θ : Fin (2*n) → ℂ} {x : Index n → ℂ} {v : Fin n → ℂ}

/-- Divide each residual row by its site value and subtract the positive
row from the negative row. The b derivatives cancel. -/
private theorem gaudin_derivative (P : ℂ[X]) (η : ℂ) (v b : Fin n → ℂ) (j i : Fin n)
    (h₁ : siteValue P η v i ≠ 0) (h₂ : siteValue P (-η) v i ≠ 0)
    (ha : factor η v i ≠ 0) (hb : factor (-η) v i ≠ 0)
    (h₃ : siteValue P η v i = -(b i * factor η v i))
    (h₄ : siteValue P (-η) v i = -(b i * factor (-η) v i)) :
    gaudin P η v j i = residualJacobian P (-η) v b i j / siteValue P (-η) v i -
      residualJacobian P η v b i j / siteValue P η v i := by
  have h := ratio_deriv (fun t => siteValue P η (Function.update v j t) i)
    (fun t => siteValue P (-η) (Function.update v j t) i)
    (fun t => factor η (Function.update v j t) i)
    (fun t => factor (-η) (Function.update v j t) i) (b i) (v j)
    (site_diff P η v i j) (site_diff P (-η) v i j)
    (factor_diff η v i j) (factor_diff (-η) v i j)
    (by simpa only [Function.update_eq_self] using h₁)
    (by simpa only [Function.update_eq_self] using h₂)
    (by simpa only [Function.update_eq_self] using ha)
    (by simpa only [Function.update_eq_self] using hb)
    (by simpa only [Function.update_eq_self] using h₃)
    (by simpa only [Function.update_eq_self] using h₄)
  simpa only [gaudin, of_apply, Y, neg_neg, residualJacobian, Function.update_eq_self] using h

theorem Regular.gaudin_entry (h : Regular η θ x v) (j i : Fin n) :
    let P := site n (cosh η) x
    gaudin P η v j i =
      residualJacobian P (-η) v (values x v) i j / siteValue P (-η) v i -
      residualJacobian P η v (values x v) i j / siteValue P η v i :=
  gaudin_derivative _ _ _ _ j i
    (h.site_ne (Or.inl rfl) i) (h.site_ne (Or.inr rfl) i)
    (h.factor_ne (Or.inl rfl) i) (h.factor_ne (Or.inr rfl) i)
    (h.site_eval (Or.inl rfl) i) (h.site_eval (Or.inr rfl) i)

private theorem eliminate (A B G : Matrix (Fin n) (Fin n) ℂ) (a b c d : Fin n → ℂ)
    (hc : ∀ i, c i ≠ 0) (hd : ∀ i, d i ≠ 0) (hab : ∀ i, b i*c i = a i*d i)
    (hg : ∀ j i, G j i = B i j / d i - A i j / c i)
    (h : (fromBlocks A (diagonal a) B (diagonal b)).det ≠ 0) : G.det ≠ 0 := by
  rw [← det_transpose, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.mulVec_surjective_iff_isUnit]
  intro z
  have hs := Matrix.mulVec_surjective_iff_isUnit.mpr
    ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h))
  obtain ⟨u,hu⟩ := hs (Sum.elim 0 (fun i => d i * z i))
  rw [fromBlocks_mulVec] at hu
  refine ⟨u ∘ Sum.inl, ?_⟩
  funext i
  have h₁ := congrFun hu (.inl i)
  have h₂ := congrFun hu (.inr i)
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Pi.add_apply, mulVec_diagonal] at h₁ h₂
  have he : (Gᵀ *ᵥ (u ∘ Sum.inl)) i =
      (B *ᵥ (u ∘ Sum.inl)) i / d i - (A *ᵥ (u ∘ Sum.inl)) i / c i := by
    simp only [mulVec, dotProduct, transpose_apply, hg, sub_mul, div_mul_eq_mul_div,
      Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [he]
  have hi := hc i
  have hj := hd i
  field_simp
  linear_combination c i * h₂ - d i * h₁ - (u ∘ Sum.inr) i * hab i

/-- Nonsingularity survives the elimination of the diagonal T(z_j)
columns and passage to logarithmic derivatives. -/
theorem Regular.gaudin_det_ne (h : Regular η θ x v)
    (hj : (jointJacobian (site n (cosh η) x) η v (values x v)).det ≠ 0) :
    (gaudin (site n (cosh η) x) η v).det ≠ 0 := by
  exact eliminate _ _ _ _ _ _ _ (h.site_ne (Or.inl rfl)) (h.site_ne (Or.inr rfl))
    (fun i => by rw [h.site_eval (Or.inl rfl), h.site_eval (Or.inr rfl)]; ring)
    h.gaudin_entry hj

end XXZ.Step37.FcPairing
