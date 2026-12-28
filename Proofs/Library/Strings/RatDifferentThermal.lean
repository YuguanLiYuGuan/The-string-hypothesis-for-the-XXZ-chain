import StringsIX.RatDifferentColumn
import StringsIX.RatDifferentPartition
import StringsIX.RatDifferentPerturb
import StringsIX.RatDifferentExtension
import StringsIX.RatDifferentAxis

/-! Use analytic impurity data and the finite column identities.
All assumptions about Z are restricted to g_d(y) ≠ 0. In particular
the trace need only be given via a limit at those points. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Taylor Impurity
variable {W : Q.Weights} {t : ℝ} {P : Source W t} {T : ℕ → ℝ → ℝ}

structure Thermal (P : Source W t) where
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  column : ∀ n, Column W n
  series : ∀ n i j, i ≤ j → ∀ y, clean W i y → clean W j y →
    (column n).Q i j y = fun S => pairFactor W i j y n * jet n (P.line i j y) S
  dimensionOne : Perturb.Data P
  field : ℝ
  charge : ∀ R : ℕ, (Fin R → Bool) → ℝ
  atZero : t = 0 → ∀ d y, Good W d y → Tendsto
    (fun R => Partition.ratio (charge R) field d) atTop (𝓝 (P.Z t d y))

namespace Thermal
variable (H : Thermal P)

def expansion (hw : Separated W 0) : P.Series where
  Q := fun n => (H.column n).Q
  analytic := H.analytic
  expansion := H.series
  finite := fun n _ _ _ _ hij hjk hkl z _ _ _ _ =>
    (H.column n).finite hw.nonzero hij hjk hkl z

theorem identities (hw : Separated W 0) : (P.extend H.field).Identities :=
  ((H.expansion hw).identities H.dimensionOne.one).extend H.field

theorem constant (h₀ : t = 0) :
    ∀ d y, (P.extend H.field).Z t d y = (trace H.field d:ℂ) :=
  P.extend_trace H.field fun d y hy =>
    Partition.limit H.charge H.field d (H.atZero h₀ d y hy)

include H in
theorem different (B : Table P T) (hp : B.Phases)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  have hw : Separated W 0 := by simpa using hp 0 0
  let D : Table (P.extend H.field) T :=
    ⟨B.row,B.initial,B.increasing,fun j => (B.formula j).extend H.field,B.positive⟩
  exact D.different_trace (H.identities hw) hp (fun ht => ⟨H.field,H.constant ht⟩)
    hij ho hu k

include H in
theorem axis (hw : Separated W 0) (hrow : ∀ j, (Axis.row hw j).Equation P (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  Axis.different hw (H.identities hw) (fun ht => ⟨H.field,H.constant ht⟩)
    (fun j => (hrow j).extend H.field) hpos hij ho hu k

end Thermal

#print axioms XXZ.AnnalsGibbs.Distinct.Thermal.expansion
#print axioms XXZ.AnnalsGibbs.Distinct.Thermal.identities
#print axioms XXZ.AnnalsGibbs.Distinct.Thermal.constant
#print axioms XXZ.AnnalsGibbs.Distinct.Thermal.different
#print axioms XXZ.AnnalsGibbs.Distinct.Thermal.axis
end XXZ.AnnalsGibbs.Distinct
end
