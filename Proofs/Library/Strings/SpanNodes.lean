import StringsIX.SpanOp
/-! One set of nonresonant nodes and weights differentiates both the
actual resonance matrix and the factor (1-m), at every chain length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex Sampling
open scoped Topology
set_option maxHeartbeats 1250000

variable (c : Model) (a : ℕ → ℕ) {γ : ℂ → ℂ × ℂ}

open SampleIX
open scoped Matrix.Norms.Elementwise
def dM_b : ℂ := deriv (fun x => (c.setB x).m) c.b
def dOp_b : c.Mat := entryDeriv (fun x => (c.setB x).op) c.b

theorem op_b_diff (L : ℕ) (i j : Sector L (a L)) :
    DifferentiableAt ℝ (fun x => (c.probe a L x).op i j) c.b :=
  Family.smooth (c.span_op a) ⟨L,i,j⟩

theorem common_nodes {S : Set ℝ} (hs : ∃ᶠ x in 𝓝[≠] c.b, x ∈ S) :
    ∃ (s : Finset ℝ) (z : ℝ → ℂ),
      (∀ x ∈ s, x ∈ S ∧ x ≠ c.b ∧ ∀ L : ℕ, Nonresonant c.per L c.p c.s c.t x c.d) ∧
      (∀ L : ℕ, (c.withLength a L).dOp_b =
        ∑ x ∈ s, z x • (c.probe a L x).op) ∧
      ∀ L : ℕ, -(c.withLength a L).dM_b =
        ∑ x ∈ s, z x * (1 - (c.probe a L x).m) := by
  obtain ⟨W,w,f⟩ := c.span_op a
  obtain ⟨U,u,g⟩ := (Family.const (fun _ => 1)).sub (c.span_m a)
  haveI : FiniteDimensional ℂ (↥(W ⊔ U)) := Module.Finite.iff_fg.mpr (w.sup u)
  obtain ⟨s,z,hx,_,h⟩ := c.m_b_samples hs (W ⊔ U)
  refine ⟨s,z,fun x hx' => ⟨(hx x hx').1,(hx x hx').2.1,(hx x hx').2.2.2⟩,?_,?_⟩
  · intro L
    exact (h.mono le_sup_left).entries (fun x => (c.probe a L x).op)
      (fun i j => (f ⟨L,i,j⟩).1) (c.op_b_diff a L)
  intro L
  have h₁ := (h.mono le_sup_right) _ (g L).1 (g L).2
  have hd : DifferentiableAt ℝ (fun x => (c.probe a L x).m) c.b :=
    (c.span_m a).smooth L
  rw [← h₁]
  exact (by simpa [dM_b,probe,withLength] using
    (show HasDerivAt (fun x => 1 - (c.probe a L x).m) _ c.b from
      (hd.hasDerivAt.const_sub 1)).deriv.symm)

#print axioms op_b_diff
#print axioms common_nodes
end XXZ.StringsIX.Resonance.Model
end
