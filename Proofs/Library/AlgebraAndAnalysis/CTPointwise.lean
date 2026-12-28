import XXZ.Paper93BCTIntegral
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The conditional Cauchy transform estimate in Lemma 5.4

The only operator estimate used below is the bound on the sum of
the absolute values of Λ at fixed z. All other estimates are applied
directly to the two indexed families of roots, with repetitions.
-/

noncomputable section
open Finset MeasureTheory Real
open scoped ENNReal
namespace XXZ.Paper93B.CT

variable {ι κ Ω : Type} [Fintype ι] [Fintype κ] [Fintype Ω]

def transform (a : ι → ℂ) (z : ℂ) := ∑ i, (z-a i)⁻¹

def delta (l : ι → ℂ) (b : κ → ℂ) (z : ℂ) :=
  transform b z - transform l z / 2

def chi (l : ι → ℂ) (b : κ → ℂ) (z : ℂ) :=
  (transform l z - z⁻¹) / 2 - transform b z

def Lambda (l : ι → ℂ) (b : κ → ℂ) (z : ℂ) :=
  (chi l b z)^2 - deriv (chi l b) z

/-- Unnormalized form of the last inequality on lines 195–196. -/
def TraceBound (l : ι → ℂ) (b : Ω → κ → ℂ) (C : ℝ) : Prop :=
  0 < Fintype.card κ → ∀ᵐ z ∂(volume : Measure ℂ),
    (∑ w, ‖Lambda l (b w) z‖) ≤
      (Fintype.card Ω:ℝ) * (C * (squareSum l z + (Fintype.card κ:ℝ)*‖z⁻¹‖^2))

private def slope (a : ι → ℂ) (z : ℂ) := ∑ i, -((z-a i)⁻¹)^2

private theorem hasDeriv_transform (a : ι → ℂ) {z : ℂ} (ha : ∀ i, z ≠ a i) :
    HasDerivAt (transform a) (slope a z) z := by
  unfold slope transform
  refine HasDerivAt.fun_sum (u:=univ) fun i _ => ?_
  have h := ((hasDerivAt_id' z).sub_const (a i)).inv (sub_ne_zero.mpr (ha i))
  simpa only [Pi.inv_apply,neg_div,one_div,inv_pow] using! h

private theorem slope_bound (a : ι → ℂ) (z : ℂ) : ‖slope a z‖ ≤ squareSum a z := by
  unfold slope squareSum
  exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun i _ => by rw [norm_neg,norm_pow])

/-- The derivative term, with no distinctness condition on either list. -/
theorem chi_deriv_bound (l : ι → ℂ) (b : κ → ℂ) {z : ℂ} (hz : z ≠ 0)
    (hl : ∀ i, z ≠ l i) (hb : ∀ i, z ≠ b i) :
    ‖deriv (chi l b) z‖ ≤ (squareSum l z + ‖z⁻¹‖^2)/2 + squareSum b z := by
  have hi : HasDerivAt (fun w : ℂ => w⁻¹) (-(z⁻¹)^2) z := by
    simpa only [Pi.inv_apply,neg_div,one_div,inv_pow] using! (hasDerivAt_id' z).inv hz
  have hd := (((hasDeriv_transform l hl).sub hi).div_const 2).sub (hasDeriv_transform b hb)
  rw [show deriv (chi l b) z = _ from hd.deriv]
  refine (norm_sub_le _ _).trans (add_le_add ?_ (slope_bound b z))
  rw [norm_div,Complex.norm_ofNat]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (slope_bound l z)
    (by rw [norm_neg,norm_pow]))) (by norm_num)

/-- The index type has size 2k+k+k. The second block repeats zero k times. -/
def poles (l : ι → ℂ) (b : κ → ℂ) : (ι ⊕ κ) ⊕ κ → ℂ :=
  Sum.elim (Sum.elim l (fun _ => 0)) b

theorem poles_squareSum (l : ι → ℂ) (b : κ → ℂ) (z : ℂ) :
    squareSum (poles l b) z =
      squareSum l z + (Fintype.card κ:ℝ)*‖z⁻¹‖^2 + squareSum b z := by
  simp [squareSum,poles,Fintype.sum_sum_type]

private theorem quadratic (x y : ℂ) {a : ℝ} (ha : 0 ≤ a) (hy : ‖y‖ ≤ a) :
    ‖x‖ ≤ √‖x^2-y‖ + √a := by
  have h := norm_add_le (x^2-y) y
  rw [sub_add_cancel,norm_pow] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,sq_sqrt (norm_nonneg _),sq_sqrt ha]
  linarith only [h,hy,show 0 ≤ 2 * √‖x^2-y‖ * √a by positivity]

theorem delta_bound (l : ι → ℂ) (b : κ → ℂ) (hk : 0 < Fintype.card κ) {z : ℂ}
    (hz : z ≠ 0) (hl : ∀ i, z ≠ l i) (hb : ∀ i, z ≠ b i) :
    ‖delta l b z‖ ≤ √‖Lambda l b z‖ + 2 * energy (poles l b) z := by
  have hk' : 1 ≤ (Fintype.card κ:ℝ) := by exact_mod_cast hk
  have hc := mul_le_mul_of_nonneg_right hk' (sq_nonneg ‖z⁻¹‖)
  have h₀ := squareSum_nonneg l z
  have h₁ := squareSum_nonneg b z
  have hd : ‖deriv (chi l b) z‖ ≤ squareSum (poles l b) z := by
    rw [poles_squareSum]
    linarith [chi_deriv_bound l b hz hl hb,sq_nonneg ‖z⁻¹‖]
  have ht : ‖z⁻¹‖ ≤ energy (poles l b) z := by
    rw [energy,poles_squareSum]
    exact le_sqrt_of_sq_le (by linarith)
  have h := quadratic (chi l b z) _ (squareSum_nonneg _ _) hd
  change ‖chi l b z‖ ≤ √‖Lambda l b z‖ + energy (poles l b) z at h
  rw [show delta l b z = -(chi l b z) - z⁻¹ / 2 by unfold delta chi; ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg,norm_div,Complex.norm_ofNat]
  linarith [norm_nonneg z⁻¹]

private theorem sum_root_le (u v : Ω → ℝ) (hu : ∀ w, 0 ≤ u w)
    {C r : ℝ} (hc : 0 ≤ C) (hr : 0 ≤ r)
    (h : ∑ w, u w ≤ (Fintype.card Ω:ℝ)*(C*r))
    (he : ∀ w, √r ≤ v w) :
    (∑ w, √(u w)) ≤ √C * ∑ w, v w := by
  have ha := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun w => √(u w))
  simp only [card_univ,sq_sqrt (hu _)] at ha
  have hs : (∑ w, √r) ≤ ∑ w, v w := sum_le_sum fun w _ => he w
  rw [sum_const,card_univ,nsmul_eq_mul] at hs
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (sqrt_nonneg C))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt hc,sq_sqrt hr]
  exact ha.trans ((mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (by ring))

theorem sum_delta_bound (l : ι → ℂ) (b : Ω → κ → ℂ)
    (hcard : Fintype.card ι = 2*Fintype.card κ)
    {C : ℝ} (hc : 0 ≤ C) (ht : TraceBound l b C) :
    ∀ᵐ z ∂(volume : Measure ℂ), (∑ w, ‖delta l (b w) z‖) ≤
      (√C + 2) * ∑ w, energy (poles l (b w)) z := by
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with hk|hk
  · have hi : Fintype.card ι = 0 := by rw [hcard,hk,mul_zero]
    let _ : IsEmpty κ := Fintype.card_eq_zero_iff.mp hk
    let _ : IsEmpty ι := Fintype.card_eq_zero_iff.mp hi
    filter_upwards with z
    simp [delta,transform,energy,squareSum]
  have hl : ∀ᵐ z ∂(volume : Measure ℂ), ∀ i, z ≠ l i :=
    ae_all_iff.mpr fun i => Measure.ae_ne _ _
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), ∀ w i, z ≠ b w i :=
    ae_all_iff.mpr fun w => ae_all_iff.mpr fun i => Measure.ae_ne _ _
  filter_upwards [ht hk,hl,hb,Measure.ae_ne (volume : Measure ℂ) 0] with z h hl' hb' hz
  refine (sum_le_sum fun w _ => delta_bound l (b w) hk hz hl' (hb' w)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum,add_mul]
  exact add_le_add (sum_root_le _ _ (fun w => norm_nonneg _)
    hc (add_nonneg (squareSum_nonneg _ _) (by positivity)) h
    (fun w => by rw [energy,poles_squareSum]; exact sqrt_le_sqrt (le_add_of_nonneg_right
      (squareSum_nonneg _ _)))) le_rfl

end XXZ.Paper93B.CT
end
