import Bridge.StepsBase

/-!
(5.23) for the finite chains at the rational angles α = p/s ∈ (0,1/2] (11_resonance.tex:258-265), without a premise on the chain.

The joint eigenvectors and the projective Baxter polynomials of the sectors N = m_L are those of the prescription
02_spectrum.tex:197-211 (`Selection.Prescribed`); the law is the Gibbs law e^{-bE} of the sector, m_L/L → ν ∈ (0,1/2] and
p_z(b,z) = ν - 1/2.  In `Rows.limitDp_preset` the premises are Rellich's theorem, clustering near z, (P3) at the last row and
(5.24); they are proved in `Rellich.lean`, `Uncond.lean`, `Boundary.lean` and `TermActual.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed Prescribed)
open Gibbs.Bond (pressure)

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b z ν α : ℝ} {p s J : ℕ}

/-- The prescribed bases at α = p/s ∈ (0,1/2] are bases of joint eigenvectors with Baxter polynomials (Lemma 2.1). -/
theorem fixed_preset (h0 : 0 < α) (h1 : α ≤ 1/2) (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L)) (L : ℕ) :
    Fixed per L (m L) (π*α) a g (V L) (f L) (q L) :=
  (hF L).fixed (Lines.sinh_ne h0 (h1.trans_lt (by norm_num)))

/-- **(5.23) for the finite chain**: for the prescribed bases at α = p/s ∈ (0,1/2], p and s coprime, (rL)⁻¹Q'(w-η₀)/Q(w-η₀)
converges to 𝒫(w) in measure for the product of the law and area on compact subsets of |y| < π/s, x ≠ 0, w = x + i(π+y), with 𝒫
from (5.21), where I_s has the data (3.16), (4.28) and W = T_J - ρ_J - τ, both for resonant and for nonresonant parameters. -/
theorem node_plane [∀ L, Nonempty (Sector L (m L))] (hps : p.Coprime s) (hα : α = p / s) (h0 : 0 < α) (h1 : α ≤ 1/2)
    (hJ : Complete α J) (hF : ∀ L, Prescribed per L (m L) p s (π*α) a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν-1/2) z)
    {r : ∀ L (_ : Sector L (m L)), Fin ((ends per a g).r * m L) → ℂ ⊕ Bool}
    (hr : ∀ L i, ∃ C : ℂ, C ≠ 0 ∧ ∀ w, Bax.poly Complex.sinh Complex.cosh (q L i) (ends per a g) w = C * Qplane (r L i) w)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
      (gibbs per (π*α) a g V b) (fun L => (((ends per a g).r * L : ℕ) : ℝ)) fun L i => Qplane (r L i) := by
  obtain ⟨K, c, hK, hs, hc, hsK, rfl, rfl⟩ := Rational.model_of hps hα h0 h1
  obtain rfl : J = K := by exact_mod_cast hJ.isLen.eq_len.trans hK.isLen.eq_len.symm
  let c' : XXZ.StringsIX.Resonance.Model := {c with per := per, b := a, d := g}
  have hc' : c'.t = π * α := hc
  exact Rows.limitDp_preset (c := c') hJ hs hc hsK (fun L => Rel.rellich_sector L ⟨m L, Nat.lt_succ_of_le (hm L)⟩)
    (fun L => hc'.symm ▸ hF L) hν hν' hn (hc'.symm ▸ hz) (clusters b z _) (mid428 h0 h1 hJ.isLen)
    (Rows.returns524_actual hJ hs hc hsK b z) r hr hIs

#print axioms fixed_preset
#print axioms node_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
