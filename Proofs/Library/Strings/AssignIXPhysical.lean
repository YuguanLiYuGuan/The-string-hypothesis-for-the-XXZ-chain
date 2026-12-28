import StringsIX.AssignIXCounts
import StringsIX.AbsIXUnique

/-! A capacity check on a sample suffices for a single disjoint selection
from the physical factors. The normalizations for open and twisted chains
are different because reflection pairs share a factor index. -/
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
local notation "Cylinder" => Segment.Plane.Point
local notation "coord" => Segment.Plane.spectral
local notation "Root" => Selection.Point

variable {c : Model} {w : ℂ} {b z t : ℝ} {s p : ℕ}
  {ρ : FiniteMeasure (OnePoint ℂ)}

open Selection.Joint.Laplace
variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
local notation "Lst" => Route.last

variable {a g φ : ℝ} {G : Frames false c.t a g} {P : Frames true c.t φ 0}


open XXZ.Annals.Matching XXZ.Annals.Matching.Layout Assign
local notation "Sph" => OnePoint ℂ
variable {T H : Type} [Fintype T] {A : Layout T H} {B : H → Set Sph}
  {δ : ℝ} {y : Sigma Index}

structure Boxes (B : H → Set Sph) : Prop where
  disjoint : ∀ c c' y, y ∈ B c → y ∈ B c' → c = c'
  measurable : ∀ c, MeasurableSet (B c)
  zero : ∀ c, (↑(0:ℂ) : Sph) ∉ B c
  inf : ∀ c, OnePoint.infty ∉ B c

def OpenMatch (A : Layout T H) (B : H → Set Sph) (δ : ℝ) (G : Frames false t a g)
    (y : Sigma Index) : Prop :=
  ∃ (r j : ℕ) (u : Fin r → ℂ) (C : ℂ), r+j = (y.2.1 : ℕ) ∧
    (∀ w, G.qSample y w = C * ∏ i, (hyperbolic (w-u i) * hyperbolic (w+u i))) ∧
    Nonempty (A.Selection (A.request δ y.1) (cyl ∘ turn ∘ u) B)

def PeriodicMatch (A : Layout T H) (B : H → Set Sph) (δ : ℝ) (P : Frames true t a 0)
    (y : Sigma Index) : Prop :=
  ∃ (r j k : ℕ) (u : Fin r → ℂ) (C : ℂ), j+r+k = (y.2.1 : ℕ) ∧
    (∀ w, exp (w/2)^(y.2.1 : ℕ) * P.qSample y w =
      exp w ^ j * (C * ∏ i, (exp w - exp (u i)))) ∧
    Nonempty (A.Selection (A.request δ y.1) (cyl ∘ u) B)


theorem open_match {G : Frames false t a g} (hL : 0 < y.1) (hb : Boxes B)
    (hp : ∀ c z, cyl z ∈ B c → 0 < z.re)
    (hc : ∀ c, (1/2:ℝ) * (A.demand (A.request δ y.1) c:ℝ) ≤
        y.1 * (roots G y : Measure Sph).real (B c)) : OpenMatch A B δ G y := by
  obtain ⟨u,hk,_,_,he,hμ⟩ := (G.fixed y.1 y.2.1).open_measure hL y.2.2
  have hr : Represents G y (onSphere _ hμ.1) :=
    ⟨_,⟨_,_,u,Nat.add_sub_of_le hk,rfl⟩,hμ,rfl⟩
  refine ⟨_,_,u,_,Nat.add_sub_of_le hk,he,A.select _ hb.disjoint ?_⟩
  intro c
  have hm := hc c
  rw [(represents_roots hL).unique hr,
    positions_supply _ _ _ _ _ c (hb.measurable c) (hb.zero c) (hb.inf c),turn_supply u c (hp c)] at hm
  have hpos : 0 < (y.1:ℝ) := by exact_mod_cast hL
  norm_num at hm
  field_simp at hm
  exact_mod_cast hm

theorem periodic_match {P : Frames true t a 0} (hL : 0 < y.1) (hb : Boxes B)
    (hc : ∀ c, (1:ℝ) * (A.demand (A.request δ y.1) c:ℝ) ≤
        y.1 * (roots P y : Measure Sph).real (B c)) : PeriodicMatch A B δ P y := by
  obtain ⟨_,_,r,u,_,_,_,hn,_,_,he,hμ⟩ := (P.fixed y.1 y.2.1).periodic_measure hL y.2.2
  have hr : Represents P y (onSphere _ hμ.1) :=
    ⟨_,⟨r,_,_,u,hn,rfl⟩,hμ,rfl⟩
  refine ⟨_,_,_,u,_,hn,he,A.select _ hb.disjoint ?_⟩
  intro c
  have hm := hc c
  rw [(represents_roots hL).unique hr,
    positions_supply _ _ _ _ _ c (hb.measurable c) (hb.zero c) (hb.inf c)] at hm
  have hpos : 0 < (y.1:ℝ) := by exact_mod_cast hL
  norm_num at hm
  field_simp at hm
  exact_mod_cast hm

#print axioms open_match
#print axioms periodic_match
end XXZ.StringsIX.Resonance.Opp.Absolute
end
