import StringsIX.VertActual
import StringsIX.OppIXPrimitiveAny

/-! Fixed parameter selection for easy-plane differences. This needs
no variation of the anisotropy and has no Rellich input. It does not
replace prescribed analytic selection in the terminal equation. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder
open AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Gibbs.Bond AnnalsGibbs.Q.Generic
open Segment.Plane Filter Prob
open scoped Topology Classical
set_option maxHeartbeats 700000
variable {per : Bool} {t a g : ℝ} {T : Type}

open Model

open Selection MeasureTheory

theorem fixed_frames (per : Bool) (t a g : ℝ) : Nonempty (Frames per t a g) := by
  choose V F Q hq using fun L k => Primitive.fixed_exists per L k t a g
  exact ⟨⟨fun L k => V L k,fun L k => F L k,fun L k => Q L k,fun L k => hq L k⟩⟩

variable {ν : ℝ} {m : (L : ℕ) → Fin (L+1)}
theorem fixed_limits (hn : Complex.sinh (Complex.I*t) ≠ 0)
    (ht : t ∈ Set.Ioo (0:ℝ) Real.pi)
    (hν : 0 < ν) (hν' : ν ≤ 1/2) (b a g φ : ℝ)
    (hm : Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν))
    (hc : ∀ B : ℝ, 0 < B → BergamaschiChen B) :
    ∃ (G : Frames false t a g) (P : Frames true t φ 0) (z : ℝ) (d : Schedule Route.Interval),
      z ≤ 0 ∧ HasDerivAt (pressure b (Real.cos t)) (ν-1/2) z ∧
      d.m Route.last = m ∧ d.coupling Route.last = b ∧
      G.Limits d ν z ∧ P.Limits d ν z := by
  obtain ⟨G⟩ := fixed_frames false t a g
  obtain ⟨P⟩ := fixed_frames true t φ 0
  obtain ⟨z,d,hz,hu,hM,hb,h⟩ := two_chains (μ:=horizontal) (η:=angular)
    G P hn ht.1.le hν hν' b hm hc
  rw [← hM] at hm
  exact ⟨G,P,z,d,hz,hu,hM,hb,G.limits ht hm hc (h.mono fun _ he => he.1),
    P.limits ht hm hc (h.mono fun _ he => he.2)⟩

#print axioms fixed_frames
#print axioms fixed_limits
end XXZ.StringsIX.Resonance.Opp.General
end
