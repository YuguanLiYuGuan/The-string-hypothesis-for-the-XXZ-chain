import StringsIX.CenterSmall

/-! At order zero, rows starting at a terminal height cannot leave it.
This removes two potentially extensive derivatives in the open trace:
one only needs a first derivative whose **column** is an interior height. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob


def innerHeight (c : Model) (i : c.Height) := ∀ a, i ≠ c.terminal a

def run₀ (c : Model) (r : Bool) (i j : c.Height) : Product.State :=
  fun L => c.normPass (order r L) i j 0

def run₁ (c : Model) (r : Bool) (i j : c.Height) : Product.State :=
  fun L => derivM (c.normPass (order r L) i j)

def testPass (r : Bool) (X : Product.State) (b z Δ : ℝ) : Prop :=
  short b z Δ (fun L => if r then (X L)ᴴ else X L)

structure PassBounds (c : Model) (b z Δ : ℝ) : Prop where
  constant : ∀ r i j, c.per = false → c.innerHeight i →
    testPass r (c.run₀ r i j) b z Δ
  first : ∀ r i j, (c.per = false ∨ (r = false ∧ i = j)) → c.innerHeight j →
    testPass r (c.run₁ r i j) b z Δ

theorem run_vanish {i j : c.Height} (r : Bool)
    (h : (i,j) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true)) (hi : ¬ c.innerHeight i)
    (L : ℕ) : c.run₀ r i j L = 0 := by
  unfold innerHeight at hi
  push Not at hi
  obtain ⟨a,rfl⟩ := hi
  have hj : c.terminal a ≠ j := by
    intro e
    subst j
    cases a <;> simp [sameEnd,exceptTwo] at h
  rw [run₀,c.pass_start,Matrix.one_apply_ne hj,zero_smul]

theorem short_zero (b z Δ : ℝ) : short b z Δ (fun _ => 0) := by
  intro s _
  refine ⟨0,Eventually.of_forall fun L => ?_⟩
  simp [weighted, square]

theorem run₀_test (h : c.PassBounds b z Δ) (hp : c.per = false) {i j : c.Height} (r : Bool)
    (e : (i,j) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true)) :
    testPass r (c.run₀ r i j) b z Δ := by
  by_cases hi : c.innerHeight i
  · exact h.constant r i j hp hi
  have hz : c.run₀ r i j = (fun _ => 0) := funext (run_vanish r e hi)
  rw [hz]
  simp [testPass,short_zero]

theorem swap_except {i j : c.Height}
    (e : (i,j) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true)) :
    (j,i) ∈ exceptTwo (c.sameEnd false) (c.sameEnd true) := by
  simp only [sameEnd,exceptTwo,Finset.mem_erase] at *
  grind

theorem twist_bound (c : Model) (i : c.Height) (m : ℕ → ℕ) :
    ∀ᶠ L : ℕ in atTop, ‖(c.withLength m L).twistCoeff i‖ ≤ ‖c.twistCoeff i‖ := by
  filter_upwards with L
  cases hp : c.per <;> simp [twistCoeff,Model.omega,withLength,hp]

#print axioms run_vanish
#print axioms run₀_test
#print axioms twist_bound
end XXZ.StringsIX.Resonance.Model
end
