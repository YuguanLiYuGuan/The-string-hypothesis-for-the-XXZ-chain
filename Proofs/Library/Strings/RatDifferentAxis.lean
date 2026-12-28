import StringsIX.RatDifferentResult

/-! For Δ ≥ 1 the rows have u = j+1, v=1 and phase zero,
with index j starting at zero. The normalization uses g=s(η)/i. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {W : Q.Weights} {t b₀ : ℝ} {T : ℕ → ℝ → ℝ}

def scale (W : Q.Weights) (σ : ℂ) := (4:ℂ)*Real.pi*(W.s W.η/I)*σ

theorem scale_ne (hw : Separated W 0) {σ : ℂ} (hσ : σ ≠ 0) : scale W σ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero))
    (div_ne_zero hw.nonzero I_ne_zero)) hσ

namespace Axis
def row (hw : Separated W 0) (j : ℕ) : Shape :=
  ⟨j+1,1,by omega,by decide,0,scale W 1,scale_ne hw one_ne_zero⟩

theorem increasing (hw : Separated W 0) : StrictMono (fun j => (row hw j).d) := by
  intro i j hij
  simp only [Shape.d,Shape.D,row]
  omega

theorem different {P : Source W b₀} (hw : Separated W 0) (h : P.Identities)
    (hχ : b₀ = 0 → ∃ z : ℝ, ∀ d y, P.Z b₀ d y = (trace z d:ℂ))
    (hrow : ∀ j, (row hw j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  let B : Table P T :=
    ⟨row hw,⟨scale W 1,scale_ne hw one_ne_zero,rfl⟩,increasing hw,hrow,hpos⟩
  exact B.different_trace h (B.zero_phases hw (fun _ => rfl)) hχ hij ho hu k

theorem rational {P : Source Q.rational b₀} (h : P.Identities)
    (hχ : b₀ = 0 → ∃ z : ℝ, ∀ d y, P.Z b₀ d y = (trace z d:ℂ))
    (hrow : ∀ j, (row separated_linear j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  different separated_linear h hχ hrow hpos hij ho hu k

theorem trigonometric {P : Source (Q.trigonometric t) b₀} (ht : t ≠ 0) (h : P.Identities)
    (hχ : b₀ = 0 → ∃ z : ℝ, ∀ d y, P.Z b₀ d y = (trace z d:ℂ))
    (hrow : ∀ j, (row (separated_sin ht) j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  different (separated_sin ht) h hχ hrow hpos hij ho hu k

end Axis

#print axioms XXZ.AnnalsGibbs.Distinct.scale_ne
#print axioms XXZ.AnnalsGibbs.Distinct.Axis.increasing
#print axioms XXZ.AnnalsGibbs.Distinct.Axis.different
#print axioms XXZ.AnnalsGibbs.Distinct.Axis.rational
#print axioms XXZ.AnnalsGibbs.Distinct.Axis.trigonometric
end XXZ.AnnalsGibbs.Distinct
end
