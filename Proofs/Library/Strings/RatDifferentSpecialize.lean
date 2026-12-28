import StringsIX.RatDifferentRow
import StringsIX.RatDifferentZero
import StringsIX.RatDifferentNonzero
import StringsIX.RatDifferentPlucker

/-! Both branches of the row computation now use the same four original
factors and the same differentiated Plücker identity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
namespace Impurity
variable {η : ℂ} {I : Impurity η} {d v D : ℕ} {t : ℝ} {N R : ℂ → ℂ}

def RowFormula.comparison (r : I.RowFormula v D d N R)
    (hv : 0 < v) (hD : v < D) (hd : D < d) (h : I.Plucker f g b)
    (hm : MeromorphicAt (f-g) 0) :
    Comparison (I.form (f-g) hm d) (I.form (f-g) hm v) (exponential f g b) N R where
  scale := r.scale
  C := fun z => I.F v D z * I.F D d z * I.common g b z ^ 2
  offset := I.offset v D d
  nzC := by
    filter_upwards [I.nonzero (show (v:ℤ)<D by omega) (by omega) (by omega),
      I.nonzero (show (D:ℤ)<d by omega) (by omega) (by omega),I.common_ne g b] with z h₁ h₂ h₃
    exact mul_ne_zero (mul_ne_zero h₁ h₂) (pow_ne_zero _ h₃)
  meromorphic := I.offset_meromorphic hv hD hd
  denominator := by
    filter_upwards [r.denominator,h.split hm (show 0 < d by omega),h.split hm hv]
      with z hz h₁ h₂
    rw [hz,h₁.1,h₂.1]
    ring
  numerator := by
    filter_upwards [r.numerator,h.split hm (show 0 < d by omega),h.split hm hv,
      I.nonzero (show (v:ℤ)<D by omega) (by omega) (by omega),
      I.nonzero (show (D:ℤ)<d by omega) (by omega) (by omega)] with z hz h₁ h₂ hx hy
    rw [hz,h₁.1,h₂.1,h₁.2,h₂.2,cross_scaled _ _ _ _ _ _ _ _ _ _ hx hy,offset]

def Constant (I : Impurity η) (t : ℝ) := ∀ d z, I.Z d z = (chi t d:ℂ)

theorem Constant.at_zero (h : I.Constant t) (d : ℕ) (z : ℂ) : I.F 0 d z = (chi t d:ℂ) := by
  simp [F,minor,h _ _]

theorem Constant.at_positive (h : I.Constant t) (v d : ℕ) (z : ℂ) :
    I.F v d z = (chi t (d-v):ℂ) := by
  rw [F,minor,h _ _]
  congr 2
  omega

theorem Constant.nonzero (h : I.Constant t) (ht : 0 ≤ t) (hd : v < d) (z : ℂ) :
    I.F v d z ≠ 0 := by
  rw [h.at_positive]
  exact ofReal_ne_zero.mpr (chi_pos ht (by omega)).ne'

def rate (I : Impurity η) (t : ℝ) (d : ℕ) (z : ℂ) := I.Fb 0 d z / (chi t d:ℂ)

theorem Plucker.first_variation (h : I.Plucker f g 0) (hχ : I.Constant t) (ht : 0 ≤ t)
    (hd : 0 < d) : FirstVariation t d f g (I.rate t d) := by
  have hA := (I.analytic_b (-1) d (by omega) (by decide) (by omega)).continuousAt
  have hB := (I.analytic_b 1 d (by omega) (by decide) (by omega)).continuousAt
  have hW := (I.analytic_b (-1) 1 (by decide) (by decide) (by decide)).continuousAt
  refine ⟨fun z => I.Fb (-1) d z + I.Fb 1 d z - I.Fb (-1) 1 z * (chi t d:ℂ),
    (hA.add hB).sub (hW.mul continuousAt_const),?_⟩
  filter_upwards [h.derivative d hd] with z hz
  have h₁ : I.F (-1) 1 z = (chi t 2:ℂ) := by rw [F,minor,hχ _ _];norm_num
  have h₂ : I.F (-1) d z = (chi t (d+1):ℂ) := by rw [F,minor,hχ _ _];congr 2
  have h₃ : I.F 1 d z = (chi t (d-1):ℂ) := by rw [F,minor,hχ _ _];congr 2;omega
  rw [hχ.at_zero,h₁,h₂,h₃,zero_mul,zero_mul,exp_zero] at hz
  rw [rate,mul_assoc,mul_div_cancel₀ _ (ofReal_ne_zero.mpr (chi_pos ht hd).ne')]
  linear_combination hz

theorem Constant.offset_continuous (h : I.Constant t) (ht : 0 ≤ t)
    (hv : 0 < v) (hD : v < D) (hd : D < d) : ContinuousAt (I.offset v D d) 0 :=
  ((I.analytic_b v D (by omega) (by omega) (by omega)).continuousAt.div
    (I.analytic v D (by omega) (by omega) (by omega)).continuousAt (h.nonzero ht hD 0)).sub
    ((I.analytic_b D d (by omega) (by omega) (by omega)).continuousAt.div
      (I.analytic D d (by omega) (by omega) (by omega)).continuousAt (h.nonzero ht hd 0))

theorem RowFormula.constant (r : I.RowFormula v D d N R)
    (hv : 0 < v) (hD : v < D) (hd : D < d) (h : I.Constant t) (ht : 0 ≤ t) :
    (∀ᶠ z in 𝓝[≠] (0:ℂ), R z ≠ 0) ∧ (∀ᶠ z in 𝓝[≠] (0:ℂ),
      r.scale * N z = (I.rate t d z - I.rate t v z + I.offset v D d z) * R z) := by
  have hx (z : ℂ) : I.F 0 d z ≠ 0 := h.nonzero ht (show 0 < d by omega) z
  have hy (z : ℂ) : I.F 0 v z ≠ 0 := h.nonzero ht hv z
  constructor
  · filter_upwards [r.denominator] with z hz
    rw [hz]
    exact mul_ne_zero (mul_ne_zero (h.nonzero ht hD z) (h.nonzero ht hd z))
      (mul_ne_zero (hx z) (hy z))
  filter_upwards [r.numerator,r.denominator] with z hz hR
  rw [hz,hR,cross_div _ _ _ _ _ _ _ _ (h.nonzero ht hD z) (h.nonzero ht hd z)
    (hx z) (hy z),rate,rate,offset]
  simp only [h.at_zero]

end Impurity

#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.RowFormula.comparison
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Plucker.first_variation
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Constant.offset_continuous
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.RowFormula.constant
end XXZ.AnnalsGibbs.Distinct
end
