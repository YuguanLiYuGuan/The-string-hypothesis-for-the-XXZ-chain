import Bridge.StepsAngleRes

/- Corollary 5.8 of annals_final. The point w in the terminal strip is fixed
before passage to the probability limit. There is no area measure here. -/
set_option autoImplicit false
set_option linter.ambiguousOpen false
noncomputable section
open Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Plane Ang
open Inversion.Reorder.Fusion.Selection (Frame Coeff Prescribed)
open Gibbs.Bond (pressure)

theorem terminal_point {m : ℕ → ℕ} {c : XXZ.StringsIX.Resonance.Model} {b z ν α : ℝ}
    {J : ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m}
    {q : ∀ L, Coeff L (m L)} [∀ L, Nonempty (Sector L (m L))]
    (hs : c.strip) (hα : c.t = π * α) (h0 : 0 < α) (h1 : α ≤ 1/2) (hJ : Complete α J)
    (hm : ∀ L, m L ≤ L)
    (hf : ∀ L, Prescribed c.per L (m L) c.p c.s c.t c.b c.d (V L) (f L) (q L))
    (hν : 0 < ν) (hν' : ν ≤ 1/2)
    (hn : Tendsto (fun n => (m n:ℝ)/n) atTop (𝓝 ν))
    (hz : HasDerivAt (pressure b (Real.cos c.t)) (ν-1/2) z)
    (hw : ∀ L i, (c.withLength m L).poly (q L i) (c.w - Complex.I*c.t) ≠ 0)
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) :
    Tendsto (fun x : Sigma (fun L => Sector L (m L)) =>
      let Q := (c.withLength m x.1).poly (q x.1 x.2)
      deriv Q (c.w - Complex.I*c.t) / Q (c.w - Complex.I*c.t) / (c.multiplicity*(x.1:ℂ)))
      (XXZ.StringsIX.Prob.large (c.sectorLaw m V b))
      (𝓝 (calP ((row α J).u + (row α J).v : ℕ) Is
        (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x)
        c.w.re (c.w.im - π))) := by
  rw [← target_chain hs hα h0 h1 hJ b z hIs]
  exact hs.logarithmic_limit (fun L => Rel.rellich_sector L ⟨m L, Nat.lt_succ_of_le (hm L)⟩)
    hf hν hν' hn hz (clusters b z _) hw

#print axioms terminal_point
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
