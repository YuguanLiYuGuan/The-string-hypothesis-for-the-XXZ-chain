import StringsIX.SpanNodes
import StringsIX.NodeDiagonal

/-! Boundary derivative of the error in the Gibbs diagonal. The samples
are taken independently of length, and no sample Jacobian is inverted. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable (c : Model)

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}


theorem weight_sum {ι : ℕ → Type} [∀ L, Fintype (ι L)] {w : Weights ι}
    {F : ℝ → ∀ L, ι L → ℂ} {s : Finset ℝ} (k : ℝ → ℂ)
    (h : ∀ x ∈ s, Vanishing w (F x)) :
    Vanishing w (fun L i => ∑ x ∈ s, k x * F x L i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Vanishing.scalar w (x:=fun _ => 0) tendsto_const_nhds
  | @insert y s hy ih =>
    simp only [sum_insert hy]
    exact ((h y (mem_insert_self y s)).left (k y)).add (ih fun x hx =>
      h x (mem_insert_of_mem hx))

def scaledD (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (L : ℕ) (i : Sector L (m L)) :=
  let u := c.withLength m L
  u.element (V L) i u.dOp_b / (c.multiplicity * (L:ℂ))

theorem eval_sum {E : Type} [AddCommGroup E] [Module ℂ E] (φ : E →ₗ[ℂ] ℂ)
    (s : Finset ℝ) (k w : ℝ → ℂ) (A : ℝ → E) (z T : ℂ) :
    ∑ x ∈ s, k x * (φ (A x) / z - w x*T) =
      φ (∑ x ∈ s, k x • A x) / z - (∑ x ∈ s, k x*w x)*T := by
  rw [map_sum,Finset.sum_div,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  rw [map_smul,smul_eq_mul]
  ring

theorem sampled {S : Set ℝ} {T : ℂ}
    (hs : ∃ᶠ x in 𝓝[≠] c.b, x ∈ S)
    (h : ∀ x ∈ S, (∀ L, Nonresonant c.per L c.p c.s c.t x c.d) →
      Vanishing (c.sectorLaw m V b) (fun L i => (c.setB x).scaledN m V L i -
        (1-(c.probe m L x).m)*T)) :
    Vanishing (c.sectorLaw m V b) (fun L i => c.scaledD m V L i -
      (-(c.withLength m L).dM_b)*T) := by
  obtain ⟨s,k,hk,hD,hM⟩ := c.common_nodes m hs
  have e := weight_sum (F:=fun x L i => (c.setB x).scaledN m V L i -
    (1-(c.probe m L x).m)*T) (s:=s) k (fun x hx => h x (hk x hx).1 (hk x hx).2.2)
  refine e.congr ?_
  filter_upwards with L i
  let φ := (c.withLength m L).element (V L) i
  change ∑ x ∈ s, k x * (φ (c.probe m L x).op / (c.multiplicity*(L:ℂ)) -
    (1-(c.probe m L x).m)*T) = φ (c.withLength m L).dOp_b / (c.multiplicity*(L:ℂ)) -
      (-(c.withLength m L).dM_b)*T
  rw [hD,hM]
  exact eval_sum φ s k (fun x => 1-(c.probe m L x).m) (fun x => (c.probe m L x).op)
    (c.multiplicity*(L:ℂ)) T

#print axioms sampled
end XXZ.StringsIX.Resonance.Model
end
