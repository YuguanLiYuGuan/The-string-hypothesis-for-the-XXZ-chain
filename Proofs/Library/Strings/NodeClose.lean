import StringsIX.NodeUniform
import StringsIX.NodeDisc
import StringsIX.NodeShiftIXC
import StringsIX.NodeSmallIX

/-! Remove the C/h and derivative hypotheses in eq:Nav. Uniform boundedness
on a spectral disk suffices for the derivative after dividing by rL. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Filter Matrix Finset Product Selection Bond
open scoped Topology
set_option maxHeartbeats 1600000
variable {c : Model}

open Prob
variable {m : ℕ → ℕ} [∀ L, Nonempty (Sector L (m L))]
  {V : ∀ L, Frame L (m L)}
  {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {b z ν : ℝ} {U : ℂ}

open scoped Matrix.Norms.L2Operator

theorem shiftC_bounded {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}
    (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site)
    {v : ℂ} (hv : (c.w+v).re ≠ 0) :
    ‖c.shiftC (f i) v‖ ≤ ‖(c.observe (c.w+v) hv).lowerTrace c.L 0‖ := by
  exact (congrArg norm (c.shiftC_element hf i hv)).symm.trans_le
    ((c.observe (c.w+v) hv).element_lower V i)

theorem strip.bounds_C (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L)) :
    ∃ A B : ℝ, ∀ L i, ‖(c.withLength m L).auxC (f L i)‖ ≤ A ∧
        ‖deriv ((c.withLength m L).shiftC (f L i)) 0‖ ≤ B := by
  obtain ⟨R,hR,hv⟩ := hs.disk
  let K := Metric.closedBall (0:ℂ) R
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let W (y : K) := c.w + y.val
  have hw (y : K) : (W y).re ≠ 0 := (hv y y.2).1
  have ha (y : K) : (c.observe (W y) (hw y)).strip := ⟨hs.1,(hv y y.2).2⟩
  obtain ⟨A,hA⟩ := uniform_lower_trace (show Continuous W by unfold W; fun_prop) hw ha
  refine ⟨A,A/R,?_⟩
  intro L i
  let u := c.withLength m L
  have hh : Fixed u.per u.L u.N u.t u.b u.d (V L) (f L) (q L) := hf L
  have bd (v : ℂ) (h : v ∈ K) : ‖u.shiftC (f L i) v‖ ≤ A := by
    exact (shiftC_bounded (c:=u) (V:=V L) (a:=q L) (f:=f L) hh i (v:=v)
      (hv v h).1).trans (hA ⟨v,h⟩ L)
  have hd : DifferentiableOn ℂ (u.shiftC (f L i)) K := fun v h =>
    (u.analytic_shiftC (V:=V L) (a:=q L) (f:=f L) hh i (v:=v)
       (hv v h).1).differentiableAt.differentiableWithinAt
  refine ⟨?_,Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hd.diffContOnCl_ball Set.Subset.rfl) fun v h => bd v (Metric.sphere_subset_closedBall h)⟩
  exact (congrArg norm (u.shiftC_zero (f L i))).symm.trans_le
    (bd 0 (Metric.mem_closedBall_self hR.le))

theorem strip.small_C (hs : c.strip)
    (hf : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.Remainder m f (c.sectorLaw m V b) := by
  obtain ⟨A,B,h⟩ := hs.bounds_C hf
  refine c.lower_slope (d:=fun L i => deriv ((c.withLength m L).shiftC (f L i)) 0)
    (A:=B) ?_ ⟨A,Eventually.of_forall fun L i => (h L i).1⟩ (fun L i => (h L i).2)
    (fun L i => (c.withLength m L).shiftC_deriv (V:=V L) (a:=q L) (f:=f L) (hf L) i)
  refine ((hs.lower_vanishing hf hν hν' ht hz).mul
    (B:=fun L _ => (c.withLength m L).omega⁻¹) (C:=1)
    (Eventually.of_forall fun L _ => (c.withLength m L).norm_omega_inv.le)).congr ?_
  filter_upwards with L i
  have eq (u : Model) (W : u.Basis) (j : u.Site) :
      u.omega⁻¹ * u.element W j (u.sectorPart (u.lowerTrace u.L 0)) =
        u.element W j (u.cutC 0) := by
    rw [cutC_lower_zero,map_smul,smul_eq_mul]
  exact (eq (c.withLength m L) (V L) i).trans
    ((c.withLength m L).cutC_element (V:=V L) (a:=q L) (f:=f L) (hf L) i)

#print axioms shiftC_bounded
#print axioms strip.bounds_C
#print axioms strip.small_C
end XXZ.StringsIX.Resonance.Model
end
