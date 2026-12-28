import StringsIX.CenterTheorem
import StringsIX.BoundaryFinal
import StringsIX.NodeLaw

/-! Transfer the first absolute moment between the physical Gibbs
laws of two fixed frames. The two models may differ in both boundary
fields, in the twist and in whether the chain is periodic.
The matrix X is specified only in the common number sector. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
open Prob Reorder.Fusion Selection
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000

theorem frame_overlap (u : Model) (V W : u.Basis) (i j : u.Site) :
    star (Boundary.vec (spinBasis W) j) ⬝ᵥ Boundary.vec (spinBasis V) i =
      star (W j).ofLp ⬝ᵥ (V i).ofLp := by
  rw [dotProduct,← Fintype.sum_subtype_add_sum_subtype
      (fun w : Bits u.L => Bethe.numberDown w = u.N),
      add_comm,Finset.sum_eq_zero (fun k _ => by simp [Boundary.vec,liftVector,k.property]),
      zero_add]
  rw [← Equiv.sum_comp (sectorEquiv u.L u.N)]
  change (∑ k : u.Site, star (liftVector (spinBasis W j) (u.wordAt k)) *
    liftVector (spinBasis V i) (u.wordAt k)) = _
  simp only [u.lifted_value]
  rfl

theorem frame_expansion (u : Model) (V W : u.Basis) (i : u.Site) :
    (∑ j, (star (W j).ofLp ⬝ᵥ (V i).ofLp) • (W j).ofLp) = (V i).ofLp := by
  funext k
  have he := congrFun (Boundary.expansion (spinBasis V) (spinBasis W) i) (u.wordAt k)
  simp only [frame_overlap u V W,Finset.sum_apply,Pi.smul_apply] at he ⊢
  simpa only [Boundary.vec,u.lifted_value] using he

/-- The comparison is made on the lifted spin vectors. The observable
and the two diagonal evaluations use only sector coordinates. -/
theorem frame_bound (u : Model) (V W : u.Basis)
    {p q : u.Site → ℝ} {C : ℝ} {X : u.Mat} {e : u.Site → ℂ}
    (hp : ∀ i, 0 ≤ p i)
    (hc : ((C:ℂ) • Boundary.rho q (Boundary.vec (spinBasis W)) -
      Boundary.rho p (Boundary.vec (spinBasis V))).PosSemidef)
    (he : ∀ j, X *ᵥ (W j).ofLp = e j • (W j).ofLp) :
    ∑ i, p i * ‖u.element V i X‖ ≤ C * ∑ j, q j * ‖e j‖ := by
  have hw := Boundary.sector_weights (Boundary.orth (spinBasis W)) hc
  have ha (j : u.Site) :
      ∑ i, p i * ‖star (W j).ofLp ⬝ᵥ (V i).ofLp‖^2 ≤ C*q j := by
    simpa only [frame_overlap u V W] using hw j
  exact Boundary.diagonal_bound hp (frame_expansion u V W) he ha

variable {c d : Model} {b : ℝ} {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {V V' : ∀ L, Frame L (m L)}
  {f f' : Ends.Values m} {q q' : ∀ L, Coeff L (m L)}
  {X : ∀ L, Matrix (Sector L (m L)) (Sector L (m L)) ℂ}
  {e : ∀ L, Sector L (m L) → ℂ}

def endpointBound (c : Model) (b Δ : ℝ) :=
  Bond.bound b 0 Δ (if c.per then 0 else c.b) (if c.per then 0 else c.d)

def transferBound (c d : Model) (b : ℝ) :=
  Boundary.cost (max (c.endpointBound b (Real.cos c.t)) (d.endpointBound b (Real.cos c.t)))


theorem sector_domination (hd : d.t = c.t)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hf' : ∀ L, Fixed d.per L (m L) d.t d.b d.d (V' L) (f' L) (q' L)) (b : ℝ) :
    ∀ᶠ L in atTop, ((c.transferBound d b : ℂ) •
      Boundary.rho ((d.sectorLaw m V' b).p L) (Boundary.vec (spinBasis (V' L))) -
      Boundary.rho ((c.sectorLaw m V b).p L) (Boundary.vec (spinBasis (V L)))).PosSemidef := by
  filter_upwards [at_angle hf,at_angle hf'] with L h h'
  rw [hd] at h'
  exact Boundary.gibbs_domination (spinBasis (V L)) (spinBasis (V' L))
    (c.basisEnergy m V L) (d.basisEnergy m V' L) b (Real.cos c.t)
    (if c.per then 0 else c.b) (if c.per then 0 else c.d) (if c.per then c.b else 0)
    (if d.per then 0 else d.b) (if d.per then 0 else d.d) (if d.per then d.b else 0)
    (max (c.endpointBound b (Real.cos c.t)) (d.endpointBound b (Real.cos c.t)))
    c.per d.per (le_max_left ..) (le_max_right ..) h h'

theorem sector_transfer_bound (hd : d.t = c.t)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hf' : ∀ L, Fixed d.per L (m L) d.t d.b d.d (V' L) (f' L) (q' L)) (b : ℝ)
    (hX : ∀ᶠ L in atTop, ∀ i, X L *ᵥ (V' L i).ofLp = e L i • (V' L i).ofLp) :
    ∀ᶠ L in atTop,
      ∑ i, (c.sectorLaw m V b).p L i *
        ‖(c.withLength m L).element (V L) i (X L)‖ ≤
        c.transferBound d b * ∑ i, (d.sectorLaw m V' b).p L i * ‖e L i‖ := by
  filter_upwards [sector_domination hd hf hf' b,hX] with L hL he
  exact frame_bound (c.withLength m L) (V L) (V' L) ((c.sectorLaw m V b).pos L) hL he

theorem sector_transfer (hd : d.t = c.t)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hf' : ∀ L, Fixed d.per L (m L) d.t d.b d.d (V' L) (f' L) (q' L))
    (hX : ∀ᶠ L in atTop, ∀ i, X L *ᵥ (V' L i).ofLp = e L i • (V' L i).ofLp)
    (hv : Vanishing (d.sectorLaw m V' b) e) :
    Vanishing (c.sectorLaw m V b) (fun L i => (c.withLength m L).element (V L) i (X L)) := by
  have hh := Tendsto.const_mul (c.transferBound d b) hv
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_
    (sector_transfer_bound hd hf hf' b hX)
  exact Eventually.of_forall fun L => sum_nonneg fun i _ =>
    mul_nonneg ((c.sectorLaw m V b).pos L i) (norm_nonneg _)


#print axioms XXZ.StringsIX.Resonance.Model.frame_overlap
#print axioms XXZ.StringsIX.Resonance.Model.frame_expansion
#print axioms XXZ.StringsIX.Resonance.Model.frame_bound
#print axioms XXZ.StringsIX.Resonance.Model.sector_domination
#print axioms XXZ.StringsIX.Resonance.Model.sector_transfer_bound
#print axioms XXZ.StringsIX.Resonance.Model.sector_transfer
end XXZ.StringsIX.Resonance.Model
end
