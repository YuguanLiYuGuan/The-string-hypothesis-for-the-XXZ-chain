import StringsIX.AssignIXSample

/-! Each pair of reflected roots contributes at most once to a half.
No evenness hypothesis on the limiting rows is required. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 960000

open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Prob Model MeasureTheory Selection Selection.Joint
open Resonance.Opp.General Resonance.Opp.Primitive
open scoped Classical
local instance : Fact (0 < 2*Real.pi) := ⟨Real.two_pi_pos⟩

local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point


open Assign LineMeasures LineMeasures.Cylinder
variable {t a g b ν : ℝ} {ι : Bool} {w : Prob.Weights Index}
  {ρ : FiniteMeasure (OnePoint ℂ)} {G : Frames false t a g} {P : Frames true t a 0}
  {J : Type} [Countable J] {l : J → ℕ} {m : J → Measure Base}
  [∀ j, IsFiniteMeasure (m j)] {u : J → Angle} {d : Angle}



variable {D : Set ℝ}

theorem opposite_bound {r : ℕ} (f : Fin r → ℂ)
    (hd : ∀ x ∈ D, -x ∉ D) :
    (XXZ.Annals.Matching.Layout.supply (cyl ∘ both f)
      (fun _ : Unit => band D univ) () : ℝ) ≤ r := by
  rw [supply_sum,Fintype.sum_sum_type,← Finset.sum_add_distrib]
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  intro i _
  change (if cyl (f i) ∈ band D univ then (1:ℝ) else 0) +
    (if cyl (-f i) ∈ band D univ then 1 else 0) ≤ 1
  simp only [band_iff,mem_univ,and_true,Complex.neg_re]
  by_cases hi : (f i).re ∈ D
  · simp [hi,hd _ hi]
  simp only [hi, ite_false,zero_add]
  split <;> norm_num

theorem half_bound (G : Frames false t a g) (y : Sigma Index) (hy : 0 < y.1)
    (ho : IsOpen D) (hd : ∀ x ∈ D, -x ∉ D) :
    (roots G y : Measure (OnePoint ℂ)).real (band D univ) ≤ (count y:ℝ) / y.1 / 2 := by
  obtain ⟨u,hk,_,_,he,hμ⟩ := (G.fixed y.1 y.2.1).open_measure hy y.2.2
  have hr : Represents G y (onSphere _ hμ.1) :=
    ⟨_,⟨_,_,u,Nat.add_sub_of_le hk,rfl⟩,hμ,rfl⟩
  rw [(represents_roots hy).unique hr,
    positions_supply (B:=fun _ : Unit => band D univ) _ _ _ _ _ ()
      (band_open ho isOpen_univ).measurableSet band_zero band_inf]
  have ht : 0 < (y.1:ℝ) := by exact_mod_cast hy
  apply (mul_le_mul_of_nonneg_left (opposite_bound u hd) (by positivity)).trans
  have hh := Nat.cast_le (α:=ℝ) |>.mpr hk
  unfold count
  norm_num
  field_simp
  exact hh

open TopologicalSpace
local instance : MetrizableSpace (OnePoint ℂ) :=
  (onePointEquivSphereOfFinrankEq (V := ℂ) (ι := Fin 3)
    (by rw [Complex.finrank_real_complex,Fintype.card_fin])).isEmbedding.metrizableSpace

theorem limit_half_bound
    (hμ : Tendsto (roots G) (large w) (𝓝 ρ))
    (hρ : (ρ : Measure (OnePoint ℂ)).real univ = ν)
    (ho : IsOpen D) (hd : ∀ x ∈ D, -x ∉ D) :
    (ρ : Measure (OnePoint ℂ)).real (band D univ) ≤ ν/2 := by
  by_contra! hn
  obtain ⟨x,hx,hx'⟩ := exists_between hn
  rw [← (band_open ho isOpen_univ).interior_eq] at hx'
  obtain ⟨y,hu,hv,hy⟩ := ((open_lower hμ hx').and
    ((((mass_limit hμ hρ).div_const 2).eventually (gt_mem_nhds hx)).and
    ((Prob.length w).eventually (eventually_gt_atTop 0)))).exists
  exact (not_lt_of_ge (half_bound G y hy ho hd)) (hv.trans hu)

#print axioms opposite_bound
#print axioms half_bound
#print axioms limit_half_bound
end XXZ.StringsIX.Resonance.Opp.Absolute
end
