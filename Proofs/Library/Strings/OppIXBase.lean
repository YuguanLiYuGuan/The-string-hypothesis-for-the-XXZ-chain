import StringsIX.OppIXBaseShift
import StringsIX.OppIXOpenReorder
import StringsIX.CoreNorm

/-! The bound holds for all permutations of the sites and all chain
lengths. In particular it applies to either direction in the product
of two open transfer matrices. The transition to short uses the Gibbs
norm bound in CoreNorm for every tilt, including the adjoint via
Matrix.l2_opNorm_conjTranspose from Mathlib.Analysis.CStarAlgebra.Matrix
(leanprover-community/mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
Apache-2.0, Lean 4.36). -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line
open Complex Filter Matrix Product XXZ.StringsIX.Returns
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 390000

open Gibbs Gibbs.Bond
variable {c : Model}

/-- The norm bound remains valid for every real tilt, with the same
constant, before taking any limit of tilted fields. -/
theorem short_of_uniform_norm {Y : Product.State} {B : ℝ}
    (h : ∀ L, ‖Y L‖ ≤ B) (b z Δ : ℝ) :
    short b z Δ Y ∧ short b z Δ (fun L => (Y L)ᴴ) := by
  have hu (A : Product.State) (ha : ∀ L, ‖A L‖ ≤ B) : short b z Δ A := by
    intro s _
    refine ⟨B^2,Eventually.of_forall fun L => ?_⟩
    exact (Real.sqrt_le_iff.mp
      ((norm_gibbs (free_self b (s L) Δ L) (A L)).trans (ha L))).2
  refine ⟨hu Y h,hu _ (fun L => ?_)⟩
  rw [Matrix.l2_opNorm_conjTranspose]
  exact h L

theorem strip.pair_bound (h : c.strip) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ℕ) (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex (c.s-1) (c.s-1)),
      ‖Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 σ i j‖ ≤ B := by
  rw [show c.s-1 = c.s-2+1 by have := c.two_le; omega]
  obtain ⟨B,hB,hp⟩ := Opp.admissible_pair h.angle c.hw
  obtain ⟨q,hq⟩ := c.shift_arg
  refine ⟨B,hB,fun L σ i j => ?_⟩
  rw [hq,Opp.norm_pair_shift]
  exact hp L σ i j

theorem strip.pair_bound_I (h : c.strip) :
    ∃ B : ℝ, 0 < B ∧ ∀ (L : ℕ) (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex (c.s-1) (c.s-1)),
      ‖Opp.pair (c.s-1) L (I*c.t) (c.w/2)
        (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) 0 σ i j‖ ≤ B := by
  rw [show I*c.t = anisotropy c.t by rw [anisotropy,mul_comm]]
  exact h.pair_bound

theorem strip.pair_short (h : c.strip) (b z Δ : ℝ)
    (σ : ∀ L, Equiv.Perm (Fin L)) (i j : DoubleIndex (c.s-1) (c.s-1)) :
    short b z Δ (fun L => Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 (σ L) i j) ∧
    short b z Δ (fun L => (Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 (σ L) i j)ᴴ) := by
  obtain ⟨B,_,hb⟩ := h.pair_bound
  exact short_of_uniform_norm (fun L => hb L (σ L) i j) b z Δ

theorem strip.pair_short_order (h : c.strip) (b z Δ : ℝ)
    (r : Bool) (i j : DoubleIndex (c.s-1) (c.s-1)) :
    short b z Δ (fun L => Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 (Product.order r L) i j) ∧
    short b z Δ (fun L => (Opp.pair (c.s-1) L (anisotropy c.t) (c.w/2)
        (Spin.scalar (c.s-1) (anisotropy c.t) (c.w/2)) 0 (Product.order r L) i j)ᴴ) :=
  h.pair_short b z Δ (Product.order r) i j

theorem strip.pair_short_I (h : c.strip) (b z Δ : ℝ)
    (σ : ∀ L, Equiv.Perm (Fin L)) (i j : DoubleIndex (c.s-1) (c.s-1)) :
    short b z Δ (fun L => Opp.pair (c.s-1) L (I*c.t) (c.w/2)
        (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) 0 (σ L) i j) ∧
    short b z Δ (fun L => (Opp.pair (c.s-1) L (I*c.t) (c.w/2)
        (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) 0 (σ L) i j)ᴴ) := by
  rw [show I*c.t = anisotropy c.t by rw [anisotropy,mul_comm]]
  exact h.pair_short b z Δ σ i j

/-- The exact order and adjoint required by short.two on a term of
the open-chain expansion. -/
theorem strip.pair_short_term (h : c.strip) (b z Δ : ℝ)
    (t : Terms (c.s-1) (c.s-1)) :
    short b z Δ (fun L => (Opp.rev L (I*c.t) (c.w/2)
      (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) t 0)ᴴ) ∧
    short b z Δ (fun L => Opp.fwd L (I*c.t) (c.w/2)
      (Spin.scalar (c.s-1) (I*c.t) (c.w/2)) t 0) :=
  ⟨(h.pair_short_I b z Δ (fun _ => Fin.revPerm) (Opp.leftI t) (Opp.leftJ t)).2,
    (h.pair_short_I b z Δ (fun _ => 1) (Opp.rightI t) (Opp.rightJ t)).1⟩

#print axioms XXZ.StringsIX.Resonance.Model.short_of_uniform_norm
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_bound
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_bound_I
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_short
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_short_order
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_short_I
#print axioms XXZ.StringsIX.Resonance.Model.strip.pair_short_term
end XXZ.StringsIX.Resonance.Model
end
