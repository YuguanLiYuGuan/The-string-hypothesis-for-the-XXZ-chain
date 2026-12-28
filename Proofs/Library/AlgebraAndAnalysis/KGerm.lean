import XXZ.Paper93BKImplicit
import XXZ.Paper93BKDelta
import XXZ.Paper93BKComplete

/-! Use δ as first coordinate. Both inverse identities are proved at the
same angle. The other 2n coordinates are the nonleading coefficients of C. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational


def JointLine (n : ℕ) (a b : ℂ → ℂ[X]) (e : ℂ → ℂ)
    (v : SiteVariables n → Values n 0) : Prop :=
  AnalyticAt ℂ v 0 ∧
  (∀ᶠ t in 𝓝 0, v (t,0) = Site.data n a b (e t)) ∧
  ∀ᶠ z in 𝓝 (0 : SiteVariables n), z.1 ≠ 0 →
    original n (e z.1) (unscaled n z.1⁻¹ (v z)) = z.2

theorem line_joint (hm : 2 ≤ m) (hd : d.Coprime m) {e : ℂ → ℂ}
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t)=t) {a b : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0} {p : ℂ → Param n m k 0}
    (hx : Base d (a (angle d m)) (b (angle d m)) w x)
    (hl : Site.Lift d a b w x p)
    (hr : Directions d w (p (angle d m))) :
    ∃ v : SiteVariables n → Values n 0, JointLine n a b e v := by
  obtain ⟨u,hu,hs,hg⟩ := actual_joint hm hd hx hl hr
  let l := fun z : SiteVariables n => (e z.1,z.2)
  have ha : AnalyticAt ℂ l 0 :=
    (he.comp (f:=Prod.fst) (x:=(0:SiteVariables n)) analyticAt_fst).prod analyticAt_snd
  have heq : l 0=(angle d m,0) := Prod.ext he₀ rfl
  have hlim := ha.continuousAt.tendsto
  rw [heq] at hlim
  have hu' : AnalyticAt ℂ u (l 0) := by rwa [heq]
  refine ⟨u ∘ l, hu'.comp ha, ?_,?_⟩
  · have hlim' := he.continuousAt.tendsto
    rw [he₀] at hlim'
    exact hlim'.eventually hs
  · have hleft : Tendsto (fun z : SiteVariables n => z.1) (𝓝 0) (𝓝 0) :=
      continuousAt_fst.tendsto
    filter_upwards [hlim.eventually hg,hleft.eventually her] with z hz hd' hne
    have hd'' : δ m (l z).1=z.1 := hd'
    have hv := hz (hd''.trans_ne hne)
    rw [hd''] at hv
    exact hv

end XXZ.Paper93B.Centre
