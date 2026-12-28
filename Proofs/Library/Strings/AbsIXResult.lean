import StringsIX.AbsIXLocal

/-! The quantifier over weak limits precedes all choices of sectors,
open boundaries and twists. The explicit angle statement does not use
a fixed rapidity as an input. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.Absolute
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 480000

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

theorem anchor_limit (hs : c.strip) (ν b : ℝ) :
    sourceLimit hs ν b = sourceLimit (anchor_strip c.hs c.hp hs.1 c.hn) ν b := by
  have he : Intrinsic hs ν b = Intrinsic (anchor_strip c.hs c.hp hs.1 c.hn) ν b := by
    funext ρ
    apply propext
    constructor
    · rintro ⟨d,z,hd,hz,h⟩
      exact ⟨d,z,hd,hz,h.total,h.node,h.tests⟩
    rintro ⟨d,z,hd,hz,h⟩
    exact ⟨d,z,hd,hz,h.total,h.node,h.tests⟩
  unfold sourceLimit
  rw [he]

theorem sector_sequence (hν : 0 < ν) (hν' : ν ≤ 1/2) :
    ∃ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) := by
  have hm (L : ℕ) : ⌊ν*L⌋₊ ≤ L :=
    Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (by linarith))
  refine ⟨fun L => ⟨⌊ν*L⌋₊,Nat.lt_succ_of_le (hm L)⟩,?_⟩
  exact (tendsto_nat_floor_mul_div_atTop hν.le).comp tendsto_natCast_atTop_atTop

def BasisLaws (hs : c.strip) (m : (L : ℕ) → Fin (L+1)) (ν b a g φ : ℝ)
    (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (z : ℝ) (d : Schedule Route.Interval),
    (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
      (G.V L k) (G.F L k) (G.Q L k)) ∧
    (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
      (P.V L k) (P.F L k) (P.Q L k)) ∧
    z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
    d.m Lst = m ∧ d.coupling Lst = b ∧ Joint hs G P d ν b z ∧
    ∀ U ∈ 𝓝 ρ, Tendsto (success G d (roots G) U) atTop (𝓝 1) ∧
      Tendsto (success P d (roots P) U) atTop (𝓝 1)

theorem basis_laws (hs : c.strip) (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) (a g φ : ℝ) :
    BasisLaws hs m ν b a g φ (sourceLimit hs ν b) := by
  rcases hc with h|hc
  · subst b
    obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h⟩ := hot_gibbs hs hr ht hν hν' a g φ hm
    exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h,fun _ hU => h.probability hU⟩
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h⟩ := gibbs hs hr ht hν hν' b a g φ hm hc
  exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h,fun _ hU => h.probability hU⟩

structure Common (hs : c.strip) (ν b : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) : Prop where
  data : Intrinsic hs ν b ρ
  total : mass ρ = ν
  absent : ∀ k, finitePart ρ ((fun v => exp (v + offset c.t k)) '' central c.s) = 0
  all_sectors : ∀ m : (L : ℕ) → Fin (L+1),
    Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) → ∀ a g φ : ℝ, BasisLaws hs m ν b a g φ ρ

theorem all_chains (hs : c.strip) (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃! ρ, Common hs ν b ρ := by
  obtain ⟨m,hm⟩ := sector_sequence hν hν'
  obtain ⟨G,P,z,d,_,_,_,hD,_,hB,h,_⟩ := basis_laws hs hr ht hν hν' hc hm 0 0 0
  have he : Intrinsic hs ν b (sourceLimit hs ν b) := ⟨d,z,hB,hD,h.source⟩
  exact ⟨sourceLimit hs ν b,⟨he,h.source.total,h.mass_free,fun _ hm =>
    basis_laws hs hr ht hν hν' hc hm⟩,fun _ hρ => hρ.data.unique he⟩

theorem angle_nonzero (ht : t ∈ Ioo (0:ℝ) Real.pi) : sinh (I*t) ≠ 0 := by
  rw [mul_comm,sinh_mul_I,← ofReal_sin]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).ne') I_ne_zero

theorem physical (p s : ℕ) (t : ℝ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hps : p.Coprime s)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hc : b = 0 ∨ ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃! ρ, Common (anchor_strip hs hp hps (angle_nonzero ht)) ν b ρ :=
  all_chains (anchor_strip hs hp hps (angle_nonzero ht)) hr ht hν hν' hc


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.anchor_limit
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.sector_sequence
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.basis_laws
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.all_chains
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.angle_nonzero
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.physical
end XXZ.StringsIX.Resonance.Opp.Absolute
end
