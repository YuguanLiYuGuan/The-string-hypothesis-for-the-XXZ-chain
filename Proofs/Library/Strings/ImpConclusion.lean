import StringsIX.ImpTransfer
import StringsIX.ImpScalar
import StringsIX.RatDifferentEndpointResult
import StringsIX.RatDifferentCases

/-! The finite-column coefficient identity alone gives the two
specializations at d=1 and b=0. In particular no additional
hypothesis about the two partition function limits is required
for the application to Lemma 6.4. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Impurity
namespace Correspondence
variable {W : Q.Weights} {t z : ℝ} {P : Source W t} {T : ℕ → ℝ → ℝ}
variable (A : Correspondence P z)

include A in
theorem one (y : ℂ) (hy : Good W 1 y) (b : ℝ) :
    P.Z b 1 y = exp (b*site (phi W) W.η (W.s W.η) y) := by
  let c := site (phi W) W.η (W.s W.η) y
  have he : AnalyticOnNhd ℝ (fun u : ℝ => exp (u*c)) Set.univ := by
    intro x _
    exact analyticAt_cexp.restrictScalars.comp (f:=fun u : ℝ => (u:ℂ)*c) ((ofRealCLM.analyticAt x).mul analyticAt_const)
  have hc (n : ℕ) : iteratedDeriv n (fun u => P.Z u 1 y) 0 =
      iteratedDeriv n (fun u : ℝ => exp (u*c)) 0 := by
    have h := A.all n 1 y hy univ
    rw [card_univ,Fintype.card_fin,(A.branch n).full_one hy] at h
    rw [←h,exp_iterated]
    simp [c]
  exact congrFun (Taylor.unique (A.analytic 1 y hy) he hc) b

include A in
theorem identities (hW : Physical W) (hw : Separated W 0) : P.Identities :=
  (A.expansion hW hw).identities fun y hy => Eventually.of_forall (A.one y hy)

include A in
theorem constant (ht : t = 0) : ∀ d y, (P.extend z).Z t d y = (trace z d:ℂ) :=
  P.extend_trace z fun d y hy =>
    (congrArg (fun u => P.Z u d y) ht).trans (A.trace_zero d y hy)

include A in
theorem different (hW : Physical W) (B : Table P T) (hp : B.Phases)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x := by
  have hw : Separated W 0 := by simpa using hp 0 0
  let C : Table (P.extend z) T :=
    ⟨B.row,B.initial,B.increasing,fun j => (B.formula j).extend z,B.positive⟩
  exact C.different_trace ((A.identities hW hw).extend z) hp
    (fun ht => ⟨z,A.constant ht⟩) hij ho hu k

theorem rational {P' : Source Q.rational t} (C : Correspondence P' z)
    (hrow : ∀ j, (Axis.row separated_linear j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  Axis.rational ((C.identities Physical.linear separated_linear).extend z)
    (fun ht => ⟨z,C.constant ht⟩) (fun j => (hrow j).extend z) hpos hij ho hu k

theorem trigonometric {a : ℝ} {P' : Source (Q.trigonometric a) t}
    (C : Correspondence P' z) (ha : a ≠ 0)
    (hrow : ∀ j, (Axis.row (separated_sin ha) j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  Axis.trigonometric ha ((C.identities (Physical.sin a) (separated_sin ha)).extend z)
    (fun ht => ⟨z,C.constant ht⟩) (fun j => (hrow j).extend z) hpos hij ho hu k

theorem irrational {a : ℝ} {P' : Source (Q.hyperbolic a) t}
    (C : Correspondence P' z) (ha : Irrational (a/Real.pi)) (h : a/Real.pi ≤ 1/2)
    (hrow : ∀ j, (Plane.row (a/Real.pi) (Plane.scale_nonzero ha) j).Equation P' (T j))
    (hpos : ∀ j x, 0 < T j x)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  Plane.different ha (h.lt_of_ne (by simpa using ha.ne_rational 1 2))
    ((C.identities (Physical.sinh a) (separated_sinh_zero ha)).extend z)
    (fun ht => ⟨z,C.constant ht⟩) (fun j => (hrow j).extend z) hpos hij ho hu k

include A in
theorem pole (hW : Physical W) (hw : Separated W 0) (s : Shape) (ht : t = 0) :
    MeromorphicAt (s.density (P.impurity hw)) 0 ∧
    meromorphicOrderAt (s.density (P.impurity hw)) 0 = -1 ∧
    Res (s.density (P.impurity hw)) (s.residue W (|z|/2)) ∧
    s.residue W (|z|/2) ≠ 0 := by
  have h := (((A.identities hW hw).extend z).family hw).plucker
  rw [show (t:ℂ) = 0 by rw [ht,ofReal_zero]] at h
  have hc : ((P.extend z).impurity hw).Constant (|z|/2) := by
    intro d y
    change (P.extend z).Z t d y = _
    rw [A.constant ht,trace_eq]
  obtain ⟨hm,_,hr,hn⟩ := s.pole hw.nonzero h hc (by positivity)
  have e := s.density_extend P hw z
  have m := hm.congr e
  have r := hr.congr e
  exact ⟨m,r.order hn m,r,hn⟩

include A in
theorem not_meromorphic (hW : Physical W) (hw : Separated W 0) (s : Shape)
    (ht : t ≠ 0) {c : ℂ} (hn : c ≠ 0) {U : ℝ → ℝ}
    (hp : ∀ x, 0 < U x) (he : (firstShape hn).Equation P U) :
    ¬ MeromorphicAt (s.density (P.impurity hw)) 0 :=
  s.not_meromorphic hw (A.identities hW hw) ht hn hp he
end Correspondence

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.one
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.identities
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.constant
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.different
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.rational
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.trigonometric
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.irrational
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.pole
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Correspondence.not_meromorphic
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
