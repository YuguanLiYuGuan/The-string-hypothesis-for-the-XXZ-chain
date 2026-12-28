import XXZ.Paper93BJLine

/-! Lift a prescribed first variation of f through the actual scaled chart.
Both the residual polynomial and the chosen complement coordinates in
the group equation stay fixed. -/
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

theorem lifted_variation (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0} (hr : Directions d w p)
    (v : Values k 0) :
    ∃ u : Param n m k 0, u.2.1 = v ∧
      Jac.partialMap (atChart w d) (angle d m,p) u =
        trim n (normPoly (angle d m) (Chart.monic p.1) *
          (basePoly k (fderiv ℂ (auxiliaryMap k) p.2.1 v)).comp (orbitEll m d)) := by
  classical
  obtain ⟨U,hu,hU⟩ := correction hm hd
  have hb := (Specialize.regular hm hd hk hr hu hU).1
  have hn := (Nat.le_mul_of_pos_right k (show 0 < m by omega)).trans hk
  let L : Limit.Point n →L[ℂ] Values k 0 :=
    ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℂ) (Limit.order hn (Nat.zero_le k) i))
  let T : Param n m k 0 →L[ℂ] Values k 0 :=
    (ContinuousLinearMap.fst ℂ (Values k 0) (Coordinates n m k)).comp
      (ContinuousLinearMap.snd ℂ _ _)
  have he : L ∘ encodeInput w d U = auxiliaryMap k ∘ T := by
    funext x i
    change encodeInput w d U x (Limit.order hn (Nat.zero_le k) i) = MvPolynomial.eval x.2.1 (center i)
    rw [← centerPolynomial_low]
    exact ite_eq_left (show eqIndex i < 2*k from (finSumFinEquiv i).isLt.trans_le (by omega))
  let y := fderiv ℂ (auxiliaryMap k) p.2.1 v
  let z := encodeInput w d U p
  obtain ⟨u,hu'⟩ := hb.2 (embedLow n y)
  have ha : AnalyticAt ℂ (encodeInput w d U) p :=
    Family.encoded_at (by omega) (Nat.zero_le k) w d U analyticAt_id
  refine ⟨u,?_,?_⟩
  · have h₁ := L.hasFDerivAt.comp p ha.differentiableAt.hasFDerivAt
    have h₂ := (centre_analytic (T p)).differentiableAt.hasFDerivAt.comp p T.hasFDerivAt
    rw [he] at h₁
    apply (centre_regular hm hd hk hr).1
    change ((fderiv ℂ (auxiliaryMap k) (T p)).comp T) u = y
    rw [←h₁.unique h₂,ContinuousLinearMap.comp_apply,hu']
    exact funext (low_at hn y)
  have hs : AnalyticAt ℂ (sitePart (n:=n) m k d) z := by
    have hs' : AnalyticAt ℂ (siteMap n m k d) z := Family.mv_map analyticAt_id _
    exact analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hs' (baseIndex n i)
  have hc := Jac.partial_has (chart_analytic hm hd w p)
  rw [show (fun x => atChart w d (angle d m,x)) = sitePart m k d ∘ encodeInput w d U from
    funext (chart_site_part hm hd hk hu hU w)] at hc
  have h₀ := hc.unique (hs.differentiableAt.hasFDerivAt.comp p ha.differentiableAt.hasFDerivAt)
  rw [h₀,ContinuousLinearMap.comp_apply,hu']
  have hi := hs.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (line_has_deriv z (embedLow n y)) (by simp)
  have hi' := line_has_deriv (sitePart m k d z) (trim n (perturbation m k d z y))
  have hv : sitePart m k d ∘ (fun t : ℂ => z + t • embedLow n y) =
      (fun t : ℂ => sitePart m k d z + t • trim n (perturbation m k d z y)) :=
    funext (site_line hm hd hk z y)
  rw [hv] at hi
  have ht := hi.unique hi'
  have hR : Limit.monicValue (2*k) (n-k*m) z = Chart.monic p.1 :=
    (encoded (by omega) hk (Nat.zero_le k) hu w d p).1
  rw [perturbation,hR] at ht
  rw [normPoly,(monic_degree p.1).2]
  exact ht

end XXZ.Paper93B.Centre
