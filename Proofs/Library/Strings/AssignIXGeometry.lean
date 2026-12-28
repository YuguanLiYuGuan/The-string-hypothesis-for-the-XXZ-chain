import StringsIX.AssignIXDesign

/-! Physical normalization at shared heights. -/
noncomputable section
namespace XXZ.StringsIX.Assign
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open MeasureTheory Filter Set LineMeasures.Cylinder
open scoped Classical Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 790000
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩
local notation "Sph" => OnePoint ℂ

variable {J : Type} {l : J → ℕ} {m : J → Measure Base}
    [∀ j, IsFiniteMeasure (m j)] {D : Set ℝ} {η ν factor : ℝ}
open XXZ.Annals.Matching XXZ.Annals.Matching.Layout LineMeasures
open XXZ.StringsIX.Resonance.Opp.Absolute
variable {u : J → Angle} {a : Angle} {F : Finset (J × ℤ)}

theorem design_cells (hd : IsOpen D) (hl : ∀ j, 0 < l j)
    (hf : 0 < factor) {r : ℝ} (hr : 0 < r) :
    Cells embed u a l m (design u a m D η hl hf F) (binbox D η r) factor⁻¹
        (fun g => g.val.1) (fun g => segment D η g.val.2) := by
  refine ⟨fun _ => rfl,fun g =>
    ((cell_open hd g.val.2).preimage continuous_subtype_val).measurableSet,?_,?_,?_⟩
  · intro g g' hne hrow
    exact Set.disjoint_left.mpr fun x hx hy =>
      hne (Subtype.ext (Prod.ext hrow (cell_unique _ _ x.val hx hy)))
  · intro g
    exact le_of_eq (inv_mul_cancel_left₀ hf.ne' _)
  intro g i x hx
  change embed _ _ ∈ interior (band (cell D η g.1.2)
    (Metric.ball (u g.1.1 + (i.val+1) • a) r))
  rw [(band_open (cell_open hd _) Metric.isOpen_ball).interior_eq,embed_band]
  exact ⟨hx,Metric.mem_ball_self hr⟩

theorem design_cap [Countable J] (hd : IsOpen D) (hl : ∀ j, 0 < l j)
    (hf : 0 < factor) {r : ℝ} (hr : 0 < r)
    [IsFiniteMeasure (Rows.model embed u a l m)] (c : Labels u a l F) :
    factor⁻¹ * (design u a m D η hl hf F).weight c ≤
      (Rows.model embed u a l m).real (interior (binbox D η r c)) :=
  (design_cells hd hl hf hr).capacity embed_meas c

theorem design_error (hl : ∀ j, 0 < l j)
    (hf : 0 < factor) {r : ℝ} (hs : r < η) (he : 0 < η)
    (g : F) (i : Fin (l g.1.1)) {z : ℂ}
    (hz : cyl z ∈ binbox D η r ((design u a m D η hl hf F).box g i)) :
    |z.re - middle η g.val.2| + dist (↑z.im : Angle) (u g.1.1 + (i.val+1) • a) < 2*η := by
  change cyl z ∈ band (cell D η g.val.2) (Metric.ball (u g.1.1 + (i.val+1) • a) r) at hz
  rw [band_iff,Metric.mem_ball] at hz
  linarith only [hs,he,hz.2,middle_bound he hz.1]

#print axioms design_cells
#print axioms design_cap
#print axioms design_error
end XXZ.StringsIX.Assign
end
