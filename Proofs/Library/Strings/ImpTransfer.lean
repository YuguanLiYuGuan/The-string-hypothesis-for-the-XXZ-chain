import StringsIX.ImpReflect
import StringsIX.ImpThermal

/-! Build the former Input.transfer instead of assuming its coefficient
arrays, spectral continuity, normalization and recurrence. The only
eigenvector information used is for auxiliary dimension two. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Taylor
variable {W : Q.Weights} {n : ℕ} {t z : ℝ} {P : Source W t}

namespace Branch
variable (A : Branch W z n) (hW : Physical W) (hw : W.s W.η ≠ 0)

include hW hw in
theorem eigen :
    ∀ᶠ b in 𝓝 0, ∀ (m : ℕ) (y : ℂ),
      column W z (shift W b) (pairs n) m y (A.w b) = A.q (m+1) y b • A.w b := by
  filter_upwards [A.line] with b hb
  exact hb.eigen hW hw

include hW hw in
theorem recurrence (D : ℕ) (hD : 1 ≤ D) (y : ℂ) :
    A.q D (y-W.η) * A.q 2 (y+((D:ℂ)-1)*W.η) =ᶠ[𝓝 0]
    A.q (D+1) y * A.q 1 (y+((D:ℂ)-2)*W.η) +
    A.q (D-1) (y-2*W.η) * A.q 1 (y+D*W.η) := by
  filter_upwards [A.line] with b hb
  exact hb.forward hW hw D hD y

include hW hw in
theorem mixed_recurrence (D : ℕ) (hD : 1 ≤ D) (y : ℂ) (S : Finset (Fin n)) :
    (∑ U ∈ S.powerset, A.coeff D (y-W.η) U * A.coeff 2 (y+((D:ℂ)-1)*W.η) (S \ U)) =
    (∑ U ∈ S.powerset, A.coeff (D+1) y U * A.coeff 1 (y+((D:ℂ)-2)*W.η) (S \ U)) +
    (∑ U ∈ S.powerset, A.coeff (D-1) (y-2*W.η) U * A.coeff 1 (y+D*W.η) (S \ U)) :=
  Jets.three direction (A.regular _ _) (A.regular _ _) (A.regular _ _) (A.regular _ _)
    (A.regular _ _) (A.regular _ _) (A.recurrence hW hw D hD y) S

def transfer (hW : Physical W) (hw : W.s W.η ≠ 0) : Transfer W n where
  q := A.coeff
  continuous := A.continuous
  zero := A.coeff_zero
  initial := A.at_zero
  three := A.mixed_recurrence hW hw
end Branch

/-- Eq. impseries is only required for positive auxiliary dimensions.
For d = 0 the value of Z is fixed by the convention in the paper. -/
structure Correspondence (P : Source W t) (z : ℝ) where
  branch : ∀ n, Branch W z n
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  zero : ∀ u y, P.Z u 0 y = 0
  series : ∀ n d, 0 < d → ∀ y, Good W d y → ∀ S : Finset (Fin n),
    (branch n).coeff d y S / (gFactor W d y)^n =
      iteratedDeriv S.card (fun u => P.Z u d y) 0

namespace Correspondence
variable (A : Correspondence P z) (hW : Physical W) (hw : Separated W 0)

theorem all (n d : ℕ) (y : ℂ) (hy : Good W d y) (S : Finset (Fin n)) :
    (A.branch n).coeff d y S / (gFactor W d y)^n =
      iteratedDeriv S.card (fun u => P.Z u d y) 0 := by
  cases d with
  | zero => simp [Branch.coeff_zero,A.zero]
  | succ m => exact A.series n (m+1) (Nat.succ_pos m) y hy S

include A in
theorem trace_zero (d : ℕ) (y : ℂ) (hy : Good W d y) :
    P.Z 0 d y = (trace z d:ℂ) := by
  have h := A.all 0 d y hy ∅
  simpa only [Branch.coeff,Jets.empty,pow_zero,div_one,card_empty,iteratedDeriv_zero,
    Branch.at_empty] using h.symm

include A in
theorem ratio_limit (Q : ∀ R : ℕ, (Fin R → Bool) → ℝ) (ht : t = 0)
    (d : ℕ) (y : ℂ) (hy : Good W d y) :
    Tendsto (fun R => Partition.ratio (Q R) z d) atTop (𝓝 (P.Z t d y)) := by
  have he : P.Z t d y = (trace z d:ℂ) :=
    (congrArg (fun u => P.Z u d y) ht).trans (A.trace_zero d y hy)
  rw [he]
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun R => (Partition.ratio_eq _ _ _).symm)

def expansion (hW : Physical W) (hw : Separated W 0) : P.Series where
  Q := fun n => ((A.branch n).transfer hW hw.nonzero).column.Q
  analytic := A.analytic
  expansion := by
    intro n i j hij y hi hj
    have hg := good_pair hij hi hj
    funext S
    have he := (div_eq_iff (pow_ne_zero n (show gFactor W (j-i).toNat
      (y+((i+j:ℤ):ℂ)*W.η) ≠ 0 from mul_ne_zero hg.1 hg.2))).mp (A.all n _ _ hg S)
    rw [Transfer.column_eq,pair_eq_g hij,mul_comm]
    exact he
  finite := fun n _ _ _ _ hij hjk hkl y _ _ _ _ =>
    ((A.branch n).transfer hW hw.nonzero).column.finite hw.nonzero hij hjk hkl y

/-- Compatibility with the earlier formulation. The direct theorem
does not need these additional ordinary-chain data. -/
def input (hW : Physical W) (hw : Separated W 0) (D : Perturb.Data P)
    (Q : ∀ R : ℕ, (Fin R → Bool) → ℝ) : Input P where
  analytic := A.analytic
  transfer := fun n => (A.branch n).transfer hW hw.nonzero
  series := A.all
  dimensionOne := D
  field := z
  charge := Q
  atZero := A.ratio_limit Q
end Correspondence

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.eigen
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.recurrence
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.mixed_recurrence
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Branch.transfer
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.all
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.trace_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.ratio_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.expansion
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.input
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
