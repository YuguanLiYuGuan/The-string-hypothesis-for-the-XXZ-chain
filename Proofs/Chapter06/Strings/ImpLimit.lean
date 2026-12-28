import StringsIX.ImpTrace
import StringsIX.ImpCommon
import StringsIX.ImpConclusion
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Trace comparison for the actual thermal columns. The trace quotient
uses the same unnormalized ordinary matrix in numerator and denominator.
The finite statement is exact for every R larger than the order of the
mixed coefficient, without a thermodynamic limit hypothesis. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Singlet Matrix Impurity
variable {W : Q.Weights} {z t : ℝ} {n : ℕ} {P : Source W t}
def columnLinear (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (u : Variables n) :
    (Singlet.State n → ℂ) →ₗ[ℂ] (Singlet.State n → ℂ) where
  toFun := column W z (shift W u) (pairs n) m y
  map_add' := by
    intro p q
    funext x
    rw [Pi.add_apply,column,column,column,add_action,mul_add]
  map_smul' := by
    intro a p
    funext x
    exact column_smul _ _ _ _ _ _ _ _

def columnMatrix (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (u : Variables n) :=
  LinearMap.toMatrix' (columnLinear W z m y u)

theorem apply_operator (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (u : Variables n)
    (w : Singlet.State n → ℂ) :
    columnMatrix W z m y u *ᵥ w = column W z (shift W u) (pairs n) m y w :=
  LinearMap.toMatrix'_mulVec _ _

theorem analytic_operator (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (i j : Singlet.State n) :
    AnalyticAt ℂ (fun u : Variables n => columnMatrix W z m y u i j) 0 :=
  column_analytic W z (pairs n) m (ξ:=shift W) (y:=fun _ => y)
    (w:=fun _ => Pi.single j 1) (shift_analytic W 0) analyticAt_const
      (fun _ => analyticAt_const) i

theorem operator_rank (W : Q.Weights) (z : ℝ) (n : ℕ) :
    Reduction.rest (canonical n) Singlet.amplitude (columnMatrix W z 1 0 (0:Variables n)) = 0 := by
  rw [Reduction.rest,sub_eq_zero]
  ext i j
  rw [vecMulVec_apply,mul_comm]
  exact congrFun (rank_one W z n (Pi.single j 1)) i

def relative (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (R : ℕ) (u : Variables n) :=
  Matrix.trace (columnMatrix W z 1 0 u ^ R * columnMatrix W z m y u) /
    Matrix.trace (columnMatrix W z 1 0 u ^ R)

theorem stabilized (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (m : ℕ) (y : ℂ) (S : Finset (Fin n)) {R : ℕ} (hR : S.card < R) :
    Jets.mixed direction S (relative W z m y R) 0 =
      (matrixCoefficients hW hw z n).q (m+1) y S := by
  let A := thermal hW hw z n
  have ha := thermal_spec hW hw z n
  have hh := ha.2.2.self_of_nhds.nonzero
  have hn : A.q 2 0 0 ≠ 0 := hh
  have hr : Reduction.rest A.x (A.w 0) (columnMatrix W z 1 0 (0:Variables n)) = 0 := by
    unfold A
    rw [ha.1,ha.2.1,operator_rank]
  refine Reduction.quotient direction (analytic_operator W z 1 0) (analytic_operator W z m y)
    A.analytic (A.regular 2 0) (A.regular (m+1) y) hn hr ?_ S hR
  filter_upwards [A.line,A.eigen hW hw] with u hu he
  rw [apply_operator,apply_operator]
  exact ⟨hu.normalized,he 1 0,he m y⟩

theorem coefficient_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (m : ℕ) (y : ℂ) (S : Finset (Fin n)) :
    Tendsto (fun R => Jets.mixed direction S (relative W z m y R) 0 /
      (gFactor W (m+1) y)^n) atTop
      (𝓝 ((matrixCoefficients hW hw z n).q (m+1) y S / (gFactor W (m+1) y)^n)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop S.card] with R hR
  exact (congrArg (fun w => w / (gFactor W (m+1) y)^n) (stabilized hW hw z m y S hR)).symm

/-- The remaining thermodynamic statement. At positive order this
compares finite *traces* with the derivatives of Z. At zero temperature
parameter the ordinary diagonal charge is enough. -/
structure Limits (P : Source W t) (z : ℝ) : Prop where
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  zero : ∀ u y, P.Z u 0 y = 0
  terms : ∀ n m y, Good W (m+1) y → ∀ S : Finset (Fin n), S.Nonempty ∨ n = 0 →
    Tendsto (fun R => Jets.mixed direction S (relative W z m y R) 0 /
      (gFactor W (m+1) y)^n) atTop
      (𝓝 (iteratedDeriv S.card (fun b => P.Z b (m+1) y) 0))

namespace Limits
variable (H : Limits P z) (hW : Physical W) (hw : Separated W 0)

include H hW hw in
theorem base (m : ℕ) (y : ℂ) (hy : Good W (m+1) y) :
    P.Z 0 (m+1) y = (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ) := by
  have h := tendsto_nhds_unique (H.terms 0 m y hy ∅ (Or.inr rfl))
    (coefficient_limit hW hw.nonzero z m y ∅)
  simpa only [card_empty,iteratedDeriv_zero,empty_coefficient hW hw.nonzero z 0 (m+1) y hy] using h

def matched (H : Limits P z) (hW : Physical W) (hw : Separated W 0) : Correspondence P z where
  branch := thermal hW hw.nonzero z
  analytic := H.analytic
  zero := H.zero
  series := by
    intro n d hd y hy S
    cases d with
    | zero => omega
    | succ m =>
      by_cases hs : S.Nonempty
      · exact tendsto_nhds_unique (coefficient_limit hW hw.nonzero z m y S) (H.terms n m y hy S (Or.inl hs))
      rw [not_nonempty_iff_eq_empty.mp hs,card_empty,iteratedDeriv_zero,H.base hW hw m y hy]
      exact empty_coefficient hW hw.nonzero z n _ y hy

include H hW hw in
theorem identities : P.Identities := (H.matched hW hw).identities hW hw

include H hW in
theorem different {T : ℕ → ℝ → ℝ} (B : Table P T) (hp : B.Phases)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  (H.matched hW (by simpa using hp 0 0)).different hW B hp hij ho hu k

variable {T : ℕ → ℝ → ℝ}

theorem rational {P' : Source Q.rational t} (C : Limits P' z)
    (hrow : ∀ j, (Axis.row separated_linear j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  (C.matched Physical.linear separated_linear).rational hrow hpos hij ho hu k

theorem trigonometric {a : ℝ} {P' : Source (Q.trigonometric a) t}
    (C : Limits P' z) (ha : a ≠ 0)
    (hrow : ∀ j, (Axis.row (separated_sin ha) j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  (C.matched (Physical.sin a) (separated_sin ha)).trigonometric ha hrow hpos hij ho hu k

theorem irrational {a : ℝ} {P' : Source (Q.hyperbolic a) t}
    (C : Limits P' z) (ha : Irrational (a/Real.pi)) (h : a/Real.pi ≤ 1/2)
    (hrow : ∀ j, (Plane.row (a/Real.pi) (Plane.scale_nonzero ha) j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  (C.matched (Physical.sinh a) (separated_sinh_zero ha)).irrational ha h hrow hpos hij ho hu k
end Limits

namespace Chain

abbrev Word (R : ℕ) := Fin R → Bool
abbrev Space (R d : ℕ) := Word R × Fin d

def charge {R : ℕ} (x : Word R) : ℝ :=
  (∑ i, if x i then 1 else 0) - (R:ℝ)/2

def partition {I : Type} [Fintype I] [DecidableEq I] (J : Matrix I I ℂ)
    (Q : I → ℝ) (b : ℝ) :=
  Matrix.trace (NormedSpace.exp ((b:ℂ) • J + Matrix.diagonal (fun i => (Q i : ℂ))))

structure Model where
  J : ∀ R, Matrix (Word R) (Word R) ℂ
  extra : ∀ R d, ℂ → Matrix (Space R d) (Space R d) ℂ

def ratio (M : Model) (z : ℝ) (R d : ℕ) (y : ℂ) (b : ℝ) :=
  partition (M.extra R d y)
      (fun p => z * (charge p.1 + (p.2.val-((d:ℝ)-1)/2))) b /
    partition (M.J R) (fun x => z * charge x) b

theorem zero (M : Model) (z : ℝ) (R d : ℕ) (y : ℂ) :
    ratio M z R d y 0 = (XXZ.AnnalsGibbs.Distinct.trace z d : ℂ) := by
  simp only [ratio,partition,ofReal_zero,zero_smul,zero_add]
  exact Partition.ratio_eq (charge (R:=R)) z d

/-- The two remaining comparisons for a specified J and Jᵈ.
Only positive orders require the finite change of trace order. -/
structure Comparison (M : Model) (P : Source W t) (z : ℝ) : Prop where
  analytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => P.Z u d y) Set.univ
  convention : ∀ u y, P.Z u 0 y = 0
  limit : ∀ d y, 0 < d → Good W d y → ∀ k : ℕ,
    Tendsto (fun R => iteratedDeriv k (ratio M z R d y) 0) atTop
      (𝓝 (iteratedDeriv k (fun b => P.Z b d y) 0))
  reverse : ∀ n m y, Good W (m+1) y → ∀ S : Finset (Fin n), S.Nonempty →
    ∀ᶠ R in atTop, iteratedDeriv S.card (ratio M z R (m+1) y) 0 =
      Jets.mixed direction S (relative W z m y R) 0 / (gFactor W (m+1) y)^n

theorem Comparison.limits {M : Model} (B : Comparison M P z)
    (hW : Physical W) (hw : W.s W.η ≠ 0) : Limits P z where
  analytic := B.analytic
  zero := B.convention
  terms := by
    intro n m y hy S _
    refine (B.limit (m+1) y (Nat.succ_pos _) hy S.card).congr' ?_
    by_cases hs : S.Nonempty
    · exact B.reverse n m y hy S hs
    rw [not_nonempty_iff_eq_empty.mp hs]
    filter_upwards [eventually_gt_atTop (0:ℕ)] with R hR
    have he := stabilized (n:=n) hW hw z m y ∅ (R:=R) (by simpa using hR)
    simp only [card_empty,iteratedDeriv_zero,zero,he,empty_coefficient hW hw z n (m+1) y hy]

end Chain

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Chain.zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Chain.Comparison.limits

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.apply_operator
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.analytic_operator
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.operator_rank
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.stabilized
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.coefficient_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.base
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.matched
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.identities
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.different
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.rational
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.trigonometric
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Limits.irrational
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
