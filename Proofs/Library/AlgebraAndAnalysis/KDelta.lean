import XXZ.PhaseFourSiteCommon
import XXZ.PhaseThreeAxisRoute

/-!
# The local parameter in Theorem 3.1

Use the same δ and angle as in the scaled equations. Coprimality ensures
that the denominator does not vanish at the centre. Site.delta_deriv gives the
nonzero derivative, so the two inverse identities hold for the same germ.
-/

open Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step60.Fusion Step61.Orbit Step61.Chart Step61.Site

theorem delta_chart {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ e : ℂ → ℂ, e 0 = angle d m ∧ AnalyticAt ℂ e 0 ∧
      (∀ᶠ t in 𝓝 0, δ m (e t) = t) ∧ ∀ᶠ z in 𝓝 (angle d m), e (δ m z) = z := by
  have hm' : 0 < m := by omega
  have hs : Complex.sinh (angle d m) ≠ 0 := by
    simpa using angle_regular hm' hd 1 (by omega) hm
  have ha : AnalyticAt ℂ (δ m) (angle d m) :=
    Family.delta (η := id) analyticAt_id hs m
  obtain ⟨e, he, h₀, hl, hr⟩ := Arithmetic.Axis.coordinate_inverse ha (delta_deriv hm hd)
  rw [delta_zero hm' d] at he h₀ hr
  exact ⟨e, h₀, he, hr, hl⟩

end XXZ.Paper93B.Centre
