import StringsIX.CoreLowMean
import StringsIX.LowerIXIdentify
import StringsIX.CoreFamily

/-! Proposition 5.5 in the 52-page text. No hypothesis on derivatives
of lower-level passes, or on technical cuts, or on analytic perturbations.
For nonzero inverse temperature the remaining estimate is uniform
finite-chain bulk clustering for the ordinary free Hamiltonian. -/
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

theorem strip.lower_negligible (h : c.strip)
    (hν : 0 < ν) (hν' : ν < 1)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (he : ∀ᶠ L in atTop, ∀ i,
      reduced Δ gL gR (φ L) periodic L *ᵥ ofLp (liftVector (spinBasis (V L) i)) =
        (E L i:ℂ) • ofLp (liftVector (spinBasis (V L) i))) :

    Negligible (Boundary.thermal b E) (c.cutValue m V) := by
  have ha := h.lower_mean hν hν' ht hz he
  unfold tiny at ha
  refine (ha.mul (x:=fun L => (c.withLength m L).omega⁻¹) (C:=1)
    (Eventually.of_forall fun L => (c.withLength m L).norm_omega_inv.le)).congr ?_
  filter_upwards with L i
  have eq (u : Model) (W : u.Basis) (j : u.Site) (X : u.Mat) :
      u.omega⁻¹ * u.element W j X = u.element W j (u.omega⁻¹ • X) := by
    rw [map_smul,smul_eq_mul]
  simp only [cutValue,diag,cutC_lower_deriv,withLength,lowerTrace_deriv_length]
  exact eq (c.withLength m L) (V L) i _

theorem strip.centered (hs : c.strip) (hU : uniformBulk b z (Real.cos c.t))
    (h : ∀ L, Fixed c.per L (m L) c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.M1 m V b (c.mu false b z (Real.cos c.t)) (c.mu true b z (Real.cos c.t)) := by
  have he := at_angle h
  have hν₁ : ν < 1 := hν'.trans_lt (by norm_num)
  exact m1_limit (hs.means hU false) (hs.means hU true) hν hν₁ ht hz he
    ((hs.passes _ _ _).neglect hν hν₁ ht hz he) (hs.lower_negligible hν hν₁ ht hz he)

theorem strip.prescribed (hs : c.strip) (hU : uniformBulk b z (Real.cos c.t))
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z) :
    c.M1 m V b (c.mu false b z (Real.cos c.t)) (c.mu true b z (Real.cos c.t)) :=
  hs.centered hU (fun L => (h L).fixed c.hn) hν hν' ht hz

theorem strip.infinite_temperature (hs : c.strip)
    (h : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (ht : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν)) :
    ∃ z : ℝ, z ≤ 0 ∧ HasDerivAt (pressure 0 (Real.cos c.t)) (ν-1/2) z ∧
    c.M1 m V 0 (c.mu false 0 z (Real.cos c.t)) (c.mu true 0 z (Real.cos c.t)) := by
  obtain ⟨z,⟨hz,hz'⟩,_⟩ := field_unique 0 (Real.cos c.t) hν hν'
  exact ⟨z,hz,hz',hs.prescribed (bulk_zero _ _) h hν hν' ht hz'⟩

#print axioms strip.lower_negligible
#print axioms strip.centered
#print axioms strip.prescribed
#print axioms strip.infinite_temperature
end XXZ.StringsIX.Resonance.Model
end
