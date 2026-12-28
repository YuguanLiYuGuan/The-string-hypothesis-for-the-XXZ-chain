import StringsIX.CenterOpen

/-! Sublinearity in conditional absolute mean is preserved under
finite linear combinations of full operators before sector restriction. -/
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

variable {X Y : Product.State}
  {P : Weights (fun L => Sector L (m L))}

def tiny (c : Model) (V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L))
    (P : Weights (fun L => Sector L (m L))) (X : Product.State) : Prop :=
  Negligible P (c.diag m V X)

theorem tiny.scale (h : c.tiny V P X) (v : ℂ) :
    c.tiny V P (fun L => v • X L) := by
  unfold tiny at *
  refine (h.mul (x:=fun _ => v) (Eventually.of_forall fun _ => le_refl _)).congr ?_
  filter_upwards with L i
  have eq (u : Model) (W : u.Basis) (j : u.Site) (A : u.Full) :
      v * u.element W j (u.sectorPart A) = u.element W j (u.sectorPart (v • A)) := by
    rw [sectorPart_smul,map_smul,smul_eq_mul]
  exact eq (c.withLength m L) (V L) i (X L)

theorem tiny.plus (hx : c.tiny V P X) (hy : c.tiny V P Y) :
    c.tiny V P (fun L => X L + Y L) := by
  unfold tiny at *
  refine (hx.add hy).congr ?_
  filter_upwards with L i
  have eq (u : Model) (W : u.Basis) (j : u.Site) (A B : u.Full) :
      u.element W j (u.sectorPart A) + u.element W j (u.sectorPart B) =
        u.element W j (u.sectorPart (A+B)) := by rw [sectorPart_add,map_add]
  exact eq (c.withLength m L) (V L) i (X L) (Y L)

theorem tiny.total {ι : Type} [Fintype ι] {X : ι → Product.State}
    (h : ∀ i, c.tiny V P (X i)) :
    c.tiny V P (fun L => ∑ i, X i L) := by
  unfold tiny at *
  refine (negligible_finset (w:=P) (A:=fun i => c.diag m V (X i))
    univ (fun i _ => h i)).congr ?_
  filter_upwards with L i
  have eq (u : Model) (W : u.Basis) (k : u.Site) (A : ι → u.Full) :
      ∑ j, u.element W k (u.sectorPart (A j)) =
        u.element W k (u.sectorPart (∑ j, A j)) := by rw [sectorPart_sum,map_sum]
  exact eq (c.withLength m L) (V L) i (fun j => X j L)

#print axioms tiny.total
#print axioms tiny.scale
end XXZ.StringsIX.Resonance.Model
end
