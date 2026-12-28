import StringsIX.CenterPhysics
import StringsIX.CenterOpen
import StringsIX.CenterTwo
import StringsIX.CenterLift

/-! §5, eq:m1limit. All finite spectra, Gibbs weights and derivatives
in the conclusion use the same selected frame. The remaining inputs are
local estimates in the free state and, only above level two, a bound on
a circle for the lower fused term. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1800000


open Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator
variable {c : Model} {b z Δ B C γ δ : ℝ} {r a : Bool}
  {Z : ℝ → ℕ → ℂ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob


open Reorder.Fusion Selection
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}

def sectorLaw (c : Model) (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))] (V : ∀ L, Frame L (m L)) (b : ℝ) :=
  Boundary.thermal b (c.basisEnergy m V)

def M1 (c : Model) (m : ℕ → ℕ) [∀ L, Nonempty (Sector L (m L))] (V : ∀ L, Frame L (m L)) (b : ℝ) (μ₀ μₛ : ℂ) : Prop :=
  Tendsto (fun L => ∑ i, (c.sectorLaw m V b).p L i *
      ‖c.dValue m V L i / (c.multiplicity * (L:ℂ)) -
        ((c.withLength m L).m*μ₀ + μₛ)‖) atTop (𝓝 0)

theorem fixed_m1 {μ₀ μₛ : ℂ}
    (h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (h₀ : c.localMean false b z (Real.cos c.t) μ₀)
    (hₛ : c.localMean true b z (Real.cos c.t) μₛ)
    (hR : c.PassBounds b z (Real.cos c.t))
    (hd : c.cutTest m V (c.sectorLaw m V b) ∨
      (c.s = 2 ∧ c.t = Real.pi / 2 ∧ |c.w.im - Real.pi| < Real.pi / 2)) :
    c.M1 m V b μ₀ μₛ := by
  have he := at_angle h
  have hν₁ : ν < 1 := hν'.trans_lt (by norm_num)
  refine m1_limit h₀ hₛ hν hν₁ ht hz he (hR.neglect hν hν₁ ht hz he) ?_
  rcases hd with hd|⟨hs,ha,hw⟩
  · exact hd.neglect
  · exact neglect₂ hs ha hw _

theorem selected_m1 {μ₀ μₛ : ℂ}
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (h₀ : c.localMean false b z (Real.cos c.t) μ₀)
    (hₛ : c.localMean true b z (Real.cos c.t) μₛ)
    (hR : c.PassBounds b z (Real.cos c.t))
    (hs : 2 ≤ c.s) (hp : c.p < c.s)
    (hw : |c.w.im - Real.pi| < Real.pi / (c.s:ℝ))
    (hd : 2 < c.s → c.cutTest m V (c.sectorLaw m V b)) :
    c.M1 m V b μ₀ μₛ := by
  apply fixed_m1 (fun L => (h L).fixed c.hn) hν hν' ht hz h₀ hₛ hR
  rcases eq_or_lt_of_le hs with he|he
  · have ha := c.hp
    have hn := c.hn
    have hpn : c.p ≠ 0 := by
      intro ep
      rw [←he,ep] at ha
      norm_num at ha
      have : c.t = 0 := by linarith
      simp [this] at hn
    have h1 : c.p = 1 := by omega
    rw [←he,h1] at ha
    norm_num at ha
    rw [←he] at hw
    norm_num at hw
    exact Or.inr ⟨he.symm,by linarith,hw⟩
  · exact Or.inl (hd he)

#print axioms fixed_m1
#print axioms selected_m1
end XXZ.StringsIX.Resonance.Model
end
