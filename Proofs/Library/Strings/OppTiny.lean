import StringsIX.OppPeriod
import StringsIX.NodeDerivative

/-! A common criterion in terms of the physical spin operator.
No division by either eigenvalue is needed in the estimate. -/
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


theorem error_element {V : c.Basis} {f : c.Eigenvalues} {q : c.Polys}
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f q)
    (hd : ∀ x y, DifferentiableAt ℂ (fun z => c.oppositeSpin z x y) 0)
    (i : c.Site) (d : ℂ) :
    c.element V i (c.sectorPart (c.opposite_error d)) =
      deriv (c.oppositeP (f i)) 0 - c.multiplicity*(c.L:ℂ)*d*c.product (f i) := by
  have hv := c.oppositeSpin_deriv hf hd i
  have h₀ := (c.oppositeSpin_action hf i).self_of_nhds
  rw [c.oppositeP_zero] at h₀
  apply c.element_eigen
  apply c.project_eigen
  let y := liftVector (Q.Generic.spinBasis V i)
  have hmain : c.opposite_error d *ᵥ y.ofLp =
      (deriv (c.oppositeP (f i)) 0 - c.multiplicity*(c.L:ℂ)*d*c.product (f i)) • y.ofLp := by
    rw [opposite_error,Matrix.sub_mulVec,Matrix.smul_mulVec,hv,h₀,smul_smul,sub_smul]
  exact congrArg (WithLp.toLp 2) hmain

theorem negligible_scaled {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    {w : Weights ι} {A : ∀ L, ι L → ℂ} (h : Negligible w A) (r : ℂ) :
    Vanishing w (fun L i => A L i/(r*L)) := by
  have he : Vanishing w (fun L i => A L i/(L:ℂ)) := by
    unfold Vanishing
    simp only [norm_div,Complex.norm_natCast,← mul_div_assoc,← Finset.sum_div]
    exact h
  refine (he.left r⁻¹).congr ?_
  filter_upwards with L i
  rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv]
  ring

theorem mean_of_error {d : ℂ}
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hd : ∀ L x y, DifferentiableAt ℂ (fun z => (c.withLength m L).oppositeSpin z x y) 0)
    (he : c.tiny V (c.sectorLaw m V b) (fun L => (c.withLength m L).opposite_error d))
    (hp : Vanishing (c.sectorLaw m V b) (fun L i =>
      (c.withLength m L).product (f L i) - 1)) :
    Vanishing (c.sectorLaw m V b) (fun L i =>
      deriv ((c.withLength m L).oppositeP (f L i)) 0 / (c.multiplicity*(L:ℂ)) - d) := by
  unfold tiny at he
  refine ((negligible_scaled he c.multiplicity).add (hp.left d)).congr ?_
  filter_upwards [eventually_gt_atTop 0] with L hL i
  have ho := (c.withLength m L).error_element (hf L) (hd L) i d
  have ho' : c.diag m V (fun L => (c.withLength m L).opposite_error d) L i =
      deriv ((c.withLength m L).oppositeP (f L i)) 0 -
        c.multiplicity*(L:ℂ)*d*(c.withLength m L).product (f L i) := ho
  rw [ho',sub_div,mul_assoc _ d,mul_div_cancel_left₀ _ (c.rn_ne hL)]
  ring

open Step61.Site.Fusion.Spin.MetricForm Step61.Site.Fusion.Spin.MetricForm.Line

theorem periodic_tiny {d : ℂ} {w : Weights (fun L => Sector L (m L))}
    (hp : c.per)
    (h : ∀ i, c.tiny V w (fun L => Opp.error (c.s-1) L (anisotropy c.t)
      (c.w/2) c.oppG d 1 i i)) :
    c.tiny V w (fun L => (c.withLength m L).opposite_error d) := by
  have he : (fun L => (c.withLength m L).opposite_error d) =
      (fun L => ∑ i, Opp.twistW (c.s-1) c.b i • Opp.error (c.s-1) L (anisotropy c.t)
        (c.w/2) c.oppG d 1 i i) :=
    funext fun L => (c.withLength m L).periodic_error hp d
  rw [he]
  exact tiny.total (X:=fun i L => Opp.twistW (c.s-1) c.b i • Opp.error (c.s-1)
    L (anisotropy c.t) (c.w/2) c.oppG d 1 i i) (fun i => (h i).scale _)

#print axioms error_element
#print axioms mean_of_error
#print axioms periodic_tiny
end XXZ.StringsIX.Resonance.Model
end
