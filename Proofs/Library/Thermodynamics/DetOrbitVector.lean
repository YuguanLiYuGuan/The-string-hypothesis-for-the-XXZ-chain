import XXZ.PhaseFourDetOrbitScale

/-! Step 65 orbit §2. Weighted Hermitian projection. The estimates on
R and R' enter here. -/
noncomputable section
open Complex Polynomial Finset
open scoped Real ComplexConjugate
namespace XXZ.Step65.Orbits.Annulus
variable {s : ℕ} {z : ℂ} {R G : Rows s} {U V K H δ : ℝ}

def conjugated (R : Rows s) (i : Fin s) :=
  weight ((i.val:ℝ)/s) * (fun z => conj ((R i).eval z))

theorem poly_conj_smooth (P : ℂ[X]) : ContDiff ℝ 1 (fun z => conj (P.eval z)) := by
  have h : ContDiff ℝ 1 (fun z => P.eval z) := by
    simp only [eval_eq_sum,Polynomial.sum]
    fun_prop
  exact conjCLE.toContinuousLinearMap.contDiff.comp h

theorem conjugated_smooth (R : Rows s) (i : Fin s) : ContDiff ℝ 1 (conjugated R i) :=
  (weight_smooth _).mul (poly_conj_smooth _)

theorem conjugated_norm (R : Rows s) (i : Fin s) (z : ℂ) :
    ‖conjugated R i z‖ = (b s z^i.val)^2 * ‖(R i).eval z‖ := by
  rw [conjugated,Pi.mul_apply,norm_mul,weight_norm i,norm_conj]

theorem pairing_norm (R : Rows s) (z : ℂ) :
    ‖pairing (conjugated R) R z‖ = ∑ i, (b s z^i.val * ‖(R i).eval z‖)^2 := by
  have he : pairing (conjugated R) R z =
      ((∑ i, (b s z^i.val * ‖(R i).eval z‖)^2 : ℝ) : ℂ) := by
    rw [pairing,ofReal_sum]
    refine sum_congr rfl fun i _ => ?_
    have hw : weight ((i.val:ℝ)/s) z = (((b s z^i.val)^2 : ℝ) : ℂ) := by
      rw [←weight_norm i,weight,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    rw [conjugated,Pi.mul_apply,hw,mul_assoc,mul_comm (conj _),Complex.mul_conj,
      Complex.normSq_eq_norm_sq,mul_pow,ofReal_mul]
  rw [he,norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]

theorem conjugated_area (i : Fin s)
    (h : b s z^i.val * ‖(R i).eval z‖ ≤ K*U)
    (h' : (1+‖z‖) * (b s z^i.val * ‖(derivative (R i)).eval z‖) ≤ K*U) :
    (1+‖z‖) * ‖area (conjugated R i) z‖ ≤ 10*K*U*(b s z^i.val) := by
  have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
  have hp : (i.val:ℝ)/s ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast i.isLt.le)
  have hb := pow_nonneg (b_pos s z).le i.val
  rw [conjugated,area_mul ((weight_smooth _).differentiable one_ne_zero z)
    ((poly_conj_smooth _).differentiable one_ne_zero z)]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity : 0 ≤ 1+‖z‖)).trans
  rw [norm_mul,norm_mul,norm_conj,weight_norm i]
  have hw := weight_area (by positivity) hp z
  rw [weight_norm i] at hw
  have h₁ := mul_le_mul_of_nonneg_left (poly_conj_area (R i) z)
    (show 0 ≤ (1+‖z‖)*(b s z^i.val)^2 by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hw (norm_nonneg ((R i).eval z))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right h hb,mul_le_mul_of_nonneg_right h' hb]

structure AtPoint (R G : Rows s) (z : ℂ) (U V K H δ : ℝ) : Prop where
  positive : 0 < U
  nonneg : 0 ≤ K
  lower : U^2 ≤ K * ∑ i, (b s z^i.val * ‖(R i).eval z‖)^2
  upper : ∀ i, b s z^i.val * ‖(R i).eval z‖ ≤ K*U
  derivative : ∀ i, (1+‖z‖) * (b s z^i.val * ‖(Polynomial.derivative (R i)).eval z‖) ≤ K*U
  size : ∀ i, b s z^i.val * ‖(G i).eval z‖ ≤ H*V
  wedge : ∀ i j, (b s z^i.val*b s z^j.val) *
    ‖(R i).eval z * (G j).eval z - (G i).eval z * (R j).eval z‖ ≤ δ*(U*V)

theorem AtPoint.estimate (h : AtPoint R G z U V K H δ) :
    Estimate (conjugated R) R G z (fun i => b s z^i.val) U V (10*K^2) H δ := by
  have hl := h.lower
  rw [←pairing_norm] at hl
  have hu := h.positive
  have hk := h.nonneg
  have hn : pairing (conjugated R) R z ≠ 0 := by
    intro he
    rw [he,norm_zero,mul_zero] at hl
    exact (sq_pos_of_pos hu).not_ge hl
  have hb (i : Fin s) := pow_nonneg (b_pos s z).le i.val
  refine ⟨hn,hu,by positivity,hb,?_,?_,h.size,h.wedge⟩
  · intro i
    rw [conjugated_norm]
    have h₁ := mul_le_mul_of_nonneg_left (h.upper i) (mul_nonneg hu.le (hb i))
    have h₂ := mul_le_mul_of_nonneg_left hl (mul_nonneg hk (hb i))
    have h₃ : 0 ≤ K^2*‖pairing (conjugated R) R z‖*(b s z^i.val) :=
      mul_nonneg (by positivity) (hb i)
    linarith only [h₁,h₂,h₃]
  intro i
  have h₁ := mul_le_mul_of_nonneg_left (conjugated_area i (h.upper i) (h.derivative i)) hu.le
  have h₂ := mul_le_mul_of_nonneg_left hl (mul_nonneg hk (hb i))
  linarith only [h₁,h₂]

end XXZ.Step65.Orbits.Annulus
