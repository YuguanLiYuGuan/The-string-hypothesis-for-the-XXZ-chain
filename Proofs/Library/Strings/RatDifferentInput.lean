import StringsIX.RatDifferentBuild
import StringsIX.RatDifferentThermal

/-! The extra-site Taylor identity is used only pointwise at regular
spectral arguments. It is stated coefficient by coefficient for a
finite quantum transfer eigenvalue before endpoint cancellation. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity Taylor
variable {W : Q.Weights} {t : ℝ} {P : Source W t} {T : ℕ → ℝ → ℝ}

def gFactor (W : Q.Weights) (d : ℕ) (y : ℂ) :=
  phi W (-y+d*W.η) * phi W (-y-d*W.η)

structure Input (P : Source W t) where
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  transfer : ∀ n, Transfer W n
  series : ∀ n d y, Good W d y → ∀ S : Finset (Fin n),
    (transfer n).q d y S / (gFactor W d y)^n =
      iteratedDeriv S.card (fun u => P.Z u d y) 0
  dimensionOne : Perturb.Data P
  field : ℝ
  charge : ∀ R : ℕ, (Fin R → Bool) → ℝ
  atZero : t = 0 → ∀ d y, Good W d y → Tendsto
    (fun R => Partition.ratio (charge R) field d) atTop (𝓝 (P.Z t d y))

namespace Input
variable (H : Input P)

theorem coefficient (n : ℕ) (i j : ℤ) (hij : i ≤ j) (y : ℂ)
    (hi : clean W i y) (hj : clean W j y) :
    (H.transfer n).column.Q i j y =
      fun S => pairFactor W i j y n * jet n (P.line i j y) S := by
  have hg := good_pair hij hi hj
  funext S
  have he := (div_eq_iff (pow_ne_zero n (show
    gFactor W (j-i).toNat (y+((i+j:ℤ):ℂ)*W.η) ≠ 0 from mul_ne_zero hg.1 hg.2))).mp
      (H.series n _ _ hg S)
  rw [Transfer.column_eq,pair_eq_g hij,mul_comm]
  exact he

def thermal : Thermal P where
  analytic := H.analytic
  column := fun n => (H.transfer n).column
  series := H.coefficient
  dimensionOne := H.dimensionOne
  field := H.field
  charge := H.charge
  atZero := H.atZero

include H in
theorem different (B : Table P T) (hp : B.Phases)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  H.thermal.different B hp hij ho hu k

theorem rational {P' : Source Q.rational t} (A : Input P')
    (hrow : ∀ j, (Axis.row separated_linear j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  A.thermal.axis separated_linear hrow hpos hij ho hu k

theorem trigonometric {a : ℝ} {P' : Source (Q.trigonometric a) t} (A : Input P')
    (ha : a ≠ 0) (hrow : ∀ j, (Axis.row (separated_sin ha) j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  A.thermal.axis (separated_sin ha) hrow hpos hij ho hu k

end Input

#print axioms XXZ.AnnalsGibbs.Distinct.Input.coefficient
#print axioms XXZ.AnnalsGibbs.Distinct.Input.thermal
#print axioms XXZ.AnnalsGibbs.Distinct.Input.different
#print axioms XXZ.AnnalsGibbs.Distinct.Input.rational
#print axioms XXZ.AnnalsGibbs.Distinct.Input.trigonometric
end XXZ.AnnalsGibbs.Distinct
end
