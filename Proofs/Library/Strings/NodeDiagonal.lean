import StringsIX.NodeResult
import StringsIX.NodeTransferIX

/-! The line action of N persists even where a Baxter polynomial
vanishes. Only the formula for its eigenvalue needs a nonzero value. -/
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


theorem angle_line {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (hf : AtAngle c.per c.L c.N c.t c.b c.d V f q) (i : c.Site) :
    c.op *ᵥ (V i).ofLp = (c.element V i c.op) • (V i).ofLp := by
  let A : ℂ → c.Mat := fun z => (c.slide z).op
  let y := (V i).ofLp
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), A z *ᵥ y = c.element V i (A z) • y := by
    filter_upwards [c.punctured_regular hf.fixed] with z hz
    have p := (c.slide z).eigenvalue ((c.slide z).angle_pointwise hf) i
      ((c.slide z).regular_first (hz i))
    rw [show c.element V i (A z) = _ from c.element_eigen V i p]
    exact p
  change c.op *ᵥ y = c.element V i c.op • y
  have h0 : A 0 = c.op := c.op_at_center
  rw [← h0]
  have hA : ContinuousAt A 0 := c.cont_op
  have hd : ContinuousAt (fun z => c.element V i (A z)) 0 :=
    (c.element V i).continuous_of_finiteDimensional.continuousAt.comp' hA
  funext j
  have hv : Continuous (fun M : c.Mat => (M *ᵥ y) j) := by fun_prop
  have hr : ContinuousAt (fun z => c.element V i (A z) * y j) 0 :=
    hd.mul continuousAt_const
  exact at_zero (hv.continuousAt.comp' (f:=A) hA) hr (he.mono fun z hz => congrFun hz j)

theorem scalar_action {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (hf : AtAngle c.per c.L c.N c.t c.b c.d V f q) (i : c.Site) (z w : ℂ) :
    (z⁻¹ • c.op - w • (1:c.Mat)) *ᵥ (V i).ofLp =
      (c.element V i c.op / z - w) • (V i).ofLp := by
  rw [Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    c.angle_line hf i,smul_smul,sub_smul,div_eq_inv_mul]

theorem scalar_element (V : c.Basis) (i : c.Site) (z w : ℂ) :
    c.element V i (z⁻¹ • c.op - w • (1:c.Mat)) = c.element V i c.op / z - w := by
  rw [map_sub,map_smul,map_smul,c.element_one]
  simp only [smul_eq_mul,mul_one,div_eq_inv_mul]

variable {V' : ∀ L, Frame L (m L)} {f' : Ends.Values m} {q' : ∀ L, Coeff L (m L)}

theorem shift_mean {d : Model} (h : d.t = c.t)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hn : ∀ L, AtAngle d.per L (m L) d.t d.b d.d (V' L) (f' L) (q' L))
    (hN : Vanishing (d.sectorLaw m V' b) (fun L i =>
      d.scaledN m V' L i - (1-(d.withLength m L).m)*U)) :
    Vanishing (c.sectorLaw m V b) (fun L i =>
      d.scaledN m V L i - (1-(d.withLength m L).m)*U) := by
  let X := fun L : ℕ => (d.multiplicity*(L:ℂ))⁻¹ • (d.withLength m L).op -
    ((1-(d.withLength m L).m)*U) • (1 : (d.withLength m L).Mat)
  have hx : ∀ᶠ L in atTop, ∀ i, X L *ᵥ (V' L i).ofLp =
      (d.scaledN m V' L i - (1-(d.withLength m L).m)*U) • (V' L i).ofLp := by
    filter_upwards with L i
    exact (d.withLength m L).scalar_action (hn L) i (d.multiplicity*(L:ℂ))
      ((1-(d.withLength m L).m)*U)
  refine (sector_transfer (m:=m) (c:=c) (d:=d) (X:=X) h hf (fun L => (hn L).fixed) hx hN).congr ?_
  filter_upwards with L i
  exact (d.withLength m L).scalar_element (V L) i (d.multiplicity*(L:ℂ))
    ((1-(d.withLength m L).m)*U)

#print axioms angle_line
#print axioms shift_mean
end XXZ.StringsIX.Resonance.Model
end
