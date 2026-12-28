import XXZ.Paper93BKRaw
import XXZ.Paper93BKInverse

/-! Retain the moving right-hand side in the inverse function theorem.
On the slice of fixed sites use uniqueness to identify the original line. -/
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

open Module

theorem actual_joint (hm : 2 ≤ m) (hd : d.Coprime m) {a b : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0} {p : ℂ → Param n m k 0}
    (hx : Base d (a (angle d m)) (b (angle d m)) w x)
    (hl : Site.Lift d a b w x p)
    (hr : Directions d w (p (angle d m))) :
    ∃ u : SiteVariables n → Values n 0,
      AnalyticAt ℂ u (angle d m,0) ∧
      (∀ᶠ z in 𝓝 (angle d m), u (z,0) = Site.data n a b z) ∧
      ∀ᶠ z in 𝓝 ((angle d m,0) : SiteVariables n), δ m z.1 ≠ 0 →
        original n z.1 (unscaled n (δ m z.1)⁻¹ (u z)) = z.2 := by
  let α := angle d m
  have hk := hx.bound
  have hdim : finrank ℂ (Param n m k 0) = finrank ℂ (Limit.Point n) := by
    rw [param_dim (by omega) hk (Nat.zero_le k)]
    simp [Limit.Point,Limit.Id]
  have hin (v : Param n m k 0)
      (ht : HasDerivAt (fun t : ℂ => output w d (α,p α+t • v)) 0 0) : v=0 := by
    have hu := (Jac.partial_has (output_at w hm hd (p α))).comp_hasDerivAt_of_eq
      (0:ℂ) (line_has_deriv (p α) v) (by simp)
    exact hr.injective hm hd hk ((hu.unique ht).trans (map_zero _).symm)
  obtain ⟨g,h0,hg,he,hu⟩ := joint_inverse (output_at w hm hd (p α)) hdim hin
  rw [hl.solved.self_of_nhds] at h0 hg he hu
  let q := fun z : SiteVariables n => (z.1,g (moveTarget n z))
  have ht := move_analytic n (α,0)
  have hg' : AnalyticAt ℂ (fun z : SiteVariables n => g (moveTarget n z)) (α,0) := by
    apply AnalyticAt.comp (f:=moveTarget n) (x:=(α,0)) _ ht
    rwa [move_zero]
  have hq : AnalyticAt ℂ q (α,0) := analyticAt_fst.prod hg'
  have hq0 : q (α,0) = (α,p α) := by simp only [q,move_zero,h0,α]
  refine ⟨fun z => rawPair d w (q z),?_,?_,?_⟩
  · have hraw : AnalyticAt ℂ (rawPair d w) (q (α,0)) := by
      rw [hq0]
      exact raw_joint hm hd w _
    exact hraw.comp hq
  · have ht' : Tendsto (fun z => ((z,baseOffset n),p z)) (𝓝 α) (𝓝 ((α,baseOffset n),p α)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).prodMk_nhds hl.analytic.continuousAt.tendsto
    filter_upwards [hl.decoded,hl.solved,ht'.eventually hu] with z hz hz' hg''
    have heq : p z=g (z,baseOffset n) := hg'' hz'
    simp only [q,move_zero,←heq,rawPair]
    exact hz
  · have hlim := ht.continuousAt.tendsto
    rw [move_zero] at hlim
    have hs : ∀ᶠ z in 𝓝 ((α,0) : SiteVariables n), Complex.sinh z.1 ≠ 0 :=
      (Complex.continuous_sinh.continuousAt.tendsto.comp
        (continuousAt_fst.tendsto (x:=(α,(0:Values n 0))))).eventually_ne (Nodes.xi_sinh hm hd)
    filter_upwards [hlim.eventually he,hs] with z hz hs' hδ
    exact raw_original hm hk hs' hδ (w:=w) (d:=d) (p:=g (moveTarget n z)) hz

end XXZ.Paper93B.Centre
