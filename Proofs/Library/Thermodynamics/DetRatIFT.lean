import XXZ.PhaseFourDetRatGeneric
import XXZ.PhaseFourDetLarge
import XXZ.PhaseFourDetEndpointJacobian

/-! Step 60 isotropic §3. Fix a regular solution of (5) and a
monic site polynomial of degree 2n. A lift includes both factors
of Q and both summands of T, also at η=0. -/
noncomputable section
open Polynomial Filter Complex
open scoped Topology
namespace XXZ.Step65.Det.Isotropic.Rational
open Step61.Auxiliary Step61.Chart Step37.FcWronskian
variable {n m : ℕ} {c : ℂ[X]}

def Simple (x : Point n m) : Prop :=
  Function.Injective (fderiv ℂ (fun z i => MvPolynomial.eval z (system K i)) x)

def Lift (x : Point n m) (c : ℂ[X]) : Prop :=
  ∃ (w : ℂ → Index n → ℂ) (u p V R : ℂ → ℂ[X]),
    Family u 0 ∧ Family p 0 ∧ Family V 0 ∧ Family R 0 ∧
    u 0 = first x ∧ Large.Solution (n-m) (V 0) (R 0) ∧
    ∀ᶠ z in 𝓝 (0:ℂ), (u z).IsMonicOfDegree m ∧ (V z).IsMonicOfDegree (n-m) ∧
      (p z).degree < m ∧ (R z).degree < n-m ∧
      Q n (w z) = small u z * V z ∧
      T n (w z) = companion (p z) (2*n-m+1) (z^2) * V z + R z*small u z ∧
      Step37.FcWronskian.site n (cosh z) (w z) = c.scaleRoots (z^2)

def Lifts (n : ℕ) : Prop :=
  ∀ m, m ≤ n → ∀ c : ℂ[X], c.IsMonicOfDegree (2*n) → ∀ x : Point n m,
    full 0 K x = X*c → Simple x → Lift x c

theorem Good.enumerate (h : Good n m c) (hc : c.IsMonicOfDegree (2*n))
    (hm : m ≤ n) (hl : Lifts n) :
    ∃ solutions : Fin (Angle.dimension n m) → Point n m,
      Function.Injective solutions ∧
      (∀ i, full 0 K (solutions i) = X*c ∧ Simple (solutions i) ∧ Lift (solutions i) c) ∧
      ∀ i j, scalar (solutions i) = scalar (solutions j) := by
  obtain ⟨a,⟨e⟩,hu⟩ := h
  refine ⟨fun i => (e i).val,fun i j he => e.injective (Subtype.ext he),?_,?_⟩
  · intro i
    have hs := (hu _ (e i).property.1 (e i).property.2).1
    exact ⟨(e i).property.2,hs,hl _ hm c hc _ (e i).property.2 hs⟩
  exact fun i j => (e i).property.1.trans (e j).property.1.symm

end XXZ.Step65.Det.Isotropic.Rational

