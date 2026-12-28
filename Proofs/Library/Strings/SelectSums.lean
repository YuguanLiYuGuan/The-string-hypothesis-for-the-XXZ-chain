import StringsIX.SelectFixed

/-! Keep the prescribed coefficients. Neither the long nor the short
matrix action may require a new choice of Baxter solution. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm Product.ScalarQuotient
open Twisted

variable {L N : ℕ} {t b d : ℝ} {B : Frame L N} {τ : Values L N}
  {q : Coeff L N} {U : Set ℂ}

def PeriodicSums (t b d : ℝ) (B : Frame L N) (τ : Values L N) (q : Coeff L N)
    (i : Sector L N) (M : ℕ) (v : ℂ) : Prop :=
    let E := equation true L N t b d (τ i)
    let x := liftVector (spinBasis B i)
    let f := (grid t).sample (E.eval (q i)) v
    let h := edge t b L v
    (∀ j ≤ M+3, f j ≠ 0) ∧
    P t b L (M+2) (τ i) v = Inversion.normalized f h (M+2) ∧
    X t b L M (τ i) v = F f h 1 (M+2) / h 0 ∧
    op (pMatrix L (M+1) (anisotropy t) v b) x = Inversion.normalized f h (M+2) • x ∧
    op (shortMatrix t b L M v) x = (F f h 1 (M+2) / h 0) • x

def OpenSums (t b d : ℝ) (B : Frame L N) (τ : Values L N) (q : Coeff L N)
    (i : Sector L N) (M : ℕ) (v : ℂ) : Prop :=
    let e := Ends.mk t b d
    let E := equation false L N t b d (τ i)
    let x := liftVector (spinBasis B i)
    let f := e.sample (E.eval (q i)) v
    let h := e.edge L v
    (∀ j ≤ M+3, f j ≠ 0) ∧
    e.P L (M+2) (τ i) v = Inversion.normalized f h (M+2) ∧
    e.X L M (τ i) v = F f h 1 (M+2) / h 0 ∧
    op (e.pMatrix L M v) x = Inversion.normalized f h (M+2) • x ∧
    op (lastMatrix L e.η v (e.short M v)) x = (F f h 1 (M+2) / h 0) • x

theorem Fixed.periodic_at (h : Fixed true L N t b d B τ q) (i : Sector L N)
    (M : ℕ) {v : ℂ} (hr : v.re ≠ 0)
    (hn : ∀ j ≤ M+3, (grid t).sample ((equation true L N t b d (τ i)).eval (q i)) v j ≠ 0) :
    PeriodicSums t b d B τ q i M v := by
  have hc : (Q.periodic L N sinh cosh (τ i) (grid t).η (Q.twist b)).RealSolution (q i) :=
    (h i).2
  have hx := h.periodic_line i
  have he := spec_eq hr hc.2.1 (K:=M+2) hn
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  · rw [X,he 1 (M+1) (by omega),Nat.one_add]
    rfl
  · rw [p_eigen hr hx,P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [short_eigen hr hx,X,he 1 (M+1) (by omega),Nat.one_add]
  rfl

theorem Fixed.periodic_sums (h : Fixed true L N t b d B τ q) (i : Sector L N)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0) (M : ℕ) :
    Dense {v : U | PeriodicSums t b d B τ q i M v} := by
  have hc : (Q.periodic L N sinh cosh (τ i) (grid t).η (Q.twist b)).RealSolution (q i) :=
    (h i).2
  apply (dense_samples ho (M+2) hc).mono
  intro v hn
  exact h.periodic_at i M (hv v v.property) hn

theorem Fixed.open_at (h : Fixed false L N t b d B τ q) (i : Sector L N)
    (M : ℕ) {v : ℂ} (hr : v.re ≠ 0)
    (hn : ∀ j ≤ M+3, (grid t).sample ((equation false L N t b d (τ i)).eval (q i)) v j ≠ 0) :
    OpenSums t b d B τ q i M v := by
  let e := Ends.mk t b d
  have hc : (Q.openEnds L N sinh cosh (τ i) e.η e.plus e.minus).RealSolution (q i) :=
    (h i).2
  have hx := h.open_line i
  have he := e.spec_eq hr hc.2.1 (D:=M+2) hn
  have hs : e.Hierarchy L (M+2) v := fun i _ k _ => e.full_step hr L i k
  unfold OpenSums
  refine ⟨hn,?_,?_,?_,?_⟩
  · rw [Ends.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  · rw [Ends.X,he 1 (M+1) (by omega),Nat.one_add]
    rfl
  · rw [e.matrix_action hr hx,Ends.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [e.short_eigen hr hx hs,Ends.X,he 1 (M+1) (by omega),Nat.one_add]
  rfl

theorem Fixed.open_sums (h : Fixed false L N t b d B τ q) (i : Sector L N)
    (ho : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0) (M : ℕ) :
    Dense {v : U | OpenSums t b d B τ q i M v} :=
  (Ends.mk t b d).sums_of_solution (h.open_line i) (c:=q i) (h i).2 ho hv M

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.periodic_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.open_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.periodic_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Fixed.open_sums
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
