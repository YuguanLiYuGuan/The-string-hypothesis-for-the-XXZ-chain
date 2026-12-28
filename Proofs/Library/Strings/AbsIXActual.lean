import StringsIX.AbsIXDifference
import StringsIX.NodeIXTogetherHalf
import StringsIX.VertHotTerminal

/-! The two closest-edge equations hold off a null set with one constant
per half-strip shared by both shifts. All the extracted strict segments,
root measures and weak convergence statements are retained. -/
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

variable {per : Bool} {a g ν : ℝ} {G : Frames per c.t a g}
  {d : Schedule Route.Interval} {B : Sigma Index → Prop} {u : ℕ → Sigma Index}
  {m : ℕ → Measure Root}
local notation "Lst" => Route.last
variable {W : ℝ → ℝ}

def Pair (hs : c.strip) (b z : ℝ) (W : ℝ → ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ C : Bool → ℝ, ∀ᵐ w : ℂ ∂volume, w ∈ central c.s →
    V ρ (w-I*c.t) = minusPotential hs b z W w + C (decide (0 < w.re)) ∧
    V ρ (w+I*c.t) = plusPotential hs b z W w + C (decide (0 < w.re))

def PairZero (hs : c.strip) (b : ℝ) (ρ : FiniteMeasure (OnePoint ℂ)) :=
  ∃ C : Bool → ℝ, ∀ᵐ w : ℂ ∂volume, w ∈ central c.s →
    V ρ (w-I*c.t) = (physicalHeight w + correction hs b 0 w)/2 + C (decide (0 < w.re)) ∧
    V ρ (w+I*c.t) = (physicalHeight w - correction hs b 0 w)/2 + C (decide (0 < w.re))

theorem absolute_ae {hs : c.strip} (h : Node hs b z ρ) (he : Gap hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (hW : Integrable W) (ho : OddAE c b z W) :
    Pair hs b z W ρ := by
  obtain ⟨C,hC⟩ := minus_ae h hu hW ho
  refine ⟨C,?_⟩
  filter_upwards [hC,he] with w hm hg hw
  have hh := hm hw
  exact ⟨hh,by linarith only [hg hw,hh,potentials_sub hs b z W w]⟩

theorem terminal_extracted {hs : c.strip} (hd : d.coupling Lst = b)
    (e : Sample G d ν z B u m ρ) (h : Node hs b z ρ)
    (hu : uniformBulk b z (Real.cos c.t)) (hW : Integrable W) (ho : OddAE c b z W) :
    Pair hs b z W ρ :=
  absolute_ae h (extracted_gap hs hd e) hu hW ho

theorem absolute_zero_ae {hs : c.strip} (h : Node hs b 0 ρ) (he : Gap hs b 0 ρ)
    (hu : uniformBulk b 0 (Real.cos c.t)) : PairZero hs b ρ := by
  simpa [Pair,PairZero,minusPotential,plusPotential,Odd.potential] using
    absolute_ae h he hu (show Integrable (fun _ : ℝ => (0:ℝ)) by simp) (odd_ae_zero c b)

def Strong (hs : c.strip) (G : Frames per c.t a g)
    (d : Schedule Route.Interval) (ν b z : ℝ) :=
  ∀ B : Sigma Index → Prop, (∃ᶠ y in large (G.activeWeights d Lst), B y) →
    ∃ u m ρ, Sample G d ν z B u m ρ ∧ Node hs b z ρ ∧ Gap hs b z ρ ∧
      FieldPair hs b z ρ ∧ (∀ W, Integrable W → OddAE c b z W → Pair hs b z W ρ) ∧
      (z = 0 → PairZero hs b ρ)

theorem strong_limits (hs : c.strip) (hd : d.coupling Lst = b)
    (hu : uniformBulk b z (Real.cos c.t))
    (h : G.TerminalLimits d ν b z c.p c.s c.hs c.hp hs.1 c.hn) :
    Strong hs G d ν b z := by
  intro B hB
  obtain ⟨u,m,ρ,e,h⟩ := h B hB
  have he := extracted_gap hs hd e
  refine ⟨u,m,ρ,e,h,he,field_pair h he hu,fun _ hW ho => absolute_ae h he hu hW ho,?_⟩
  rintro rfl
  exact absolute_zero_ae h he hu


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.absolute_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.terminal_extracted
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.absolute_zero_ae
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.strong_limits
end XXZ.StringsIX.Resonance.Opp.Absolute
end

/-! Open and twisted Gibbs laws under the hypotheses of actual_terminal.
On the same weakly convergent subsequence the absolute potentials follow
for every admissible W. At half filling the odd identity is automatic. -/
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

variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)} {per : Bool} {a g : ℝ}

def anchor (p s : ℕ) (t : ℝ) (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hn : sinh (I*t) ≠ 0) : Model :=
  observation p s t hs hp hn (1+Real.pi*I) (by simp)

theorem anchor_strip (hs : 0 < s) (hp : (s:ℝ)*t = p*Real.pi)
    (hps : p.Coprime s) (hn : sinh (I*t) ≠ 0) :
    (anchor p s t hs hp hn).strip := by
  refine ⟨hps,?_⟩
  change |((1:ℂ)+Real.pi*I).im-Real.pi| < Real.pi/s
  simp only [add_im,one_im,mul_I_im,ofReal_re,zero_add,sub_self,abs_zero]
  positivity

theorem actual (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      Strong hs G d ν b z ∧ Strong hs P d ν b z := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h₁,h₂⟩ :=
    actual_terminal hr c.hn ht hν hν' b a g φ hm c.p c.s c.hs c.hp hs.1 hc
  have hu := bulk_cited hc b z (Real.cos c.t)
  exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,
    strong_limits hs hB hu h₁,strong_limits hs hB hu h₂⟩

theorem actual_hot (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (hν : 0 < ν) (hν' : ν ≤ 1/2) (a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν)) :
    ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      z ≤ 0 ∧ HasDerivAt (pressure 0 (Real.cos c.t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = 0 ∧
      Strong hs G d ν 0 z ∧ Strong hs P d ν 0 z := by
  obtain ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,h₁,h₂⟩ :=
    General.Hot.terminal hr c.hn ht hν hν' a g φ hm c.p c.s c.hs c.hp hs.1
  have hu := bulk_zero z (Real.cos c.t)
  exact ⟨G,P,z,d,hG,hP,hz,hD,hM,hB,
    strong_limits hs hB hu h₁,strong_limits hs hB hu h₂⟩

def Half (hs : c.strip) (G : Frames per c.t a g)
    (d : Schedule Route.Interval) (b : ℝ) :=
  ∀ B : Sigma Index → Prop, (∃ᶠ y in large (G.activeWeights d Route.last), B y) →
    ∃ u m ρ, Sample G d (1/2) 0 B u m ρ ∧ Node hs b 0 ρ ∧ Gap hs b 0 ρ ∧ PairZero hs b ρ

theorem to_half {hs : c.strip} {G : Frames per c.t a g} {d : Schedule Route.Interval}
    (h : Strong hs G d (1/2) b 0) : Half hs G d b := by
  intro B hB
  obtain ⟨u,m,ρ,e,hn,hg,_,_,ha⟩ := h B hB
  exact ⟨u,m,ρ,e,hn,hg,ha rfl⟩

theorem physical_half (hs : c.strip)
    (hr : ∀ L (k : Fin (L+1)), Selection.Rellich (Sector L k))
    (ht : c.t ∈ Ioo (0:ℝ) Real.pi) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 (1/2:ℝ)))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false c.t a g) (P : Frames true c.t φ 0) (d : Schedule Route.Interval),
      (∀ L (k : Fin (L+1)), Selection.Prescribed false L k c.p c.s c.t a g
        (G.V L k) (G.F L k) (G.Q L k)) ∧
      (∀ L (k : Fin (L+1)), Selection.Prescribed true L k c.p c.s c.t φ 0
        (P.V L k) (P.F L k) (P.Q L k)) ∧
      HasDerivAt (pressure b (Real.cos c.t)) 0 0 ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧ Half hs G d b ∧ Half hs P d b := by
  obtain ⟨G,P,z,d,hG,hP,_,hD,hM,hB,h₁,h₂⟩ :=
    actual hs hr ht (by norm_num : (0:ℝ) < 1/2) le_rfl b a g φ hm hc
  rw [sub_self] at hD
  have hz := half_field hD
  subst z
  exact ⟨G,P,d,hG,hP,hD,hM,hB,to_half h₁,to_half h₂⟩


#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.anchor_strip
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.actual
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.actual_hot
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.to_half
#print axioms XXZ.StringsIX.Resonance.Opp.Absolute.physical_half
end XXZ.StringsIX.Resonance.Opp.Absolute
end
