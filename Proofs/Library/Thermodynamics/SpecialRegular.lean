import XXZ.PhaseFourSpecialLift

/-! Injectivity of the differential of the *actual* auxiliary system
follows by factoring the regular map at fixed angle through that system.
This direction does not assume that the target avoids an exceptional locus. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}

theorem middle {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]
    {x : E} {a : E → F} {b c : F → F} {r : E →L[ℂ] F}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b (a x)) (hc : AnalyticAt ℂ c (b (a x)))
    (he : finrank ℂ E = finrank ℂ F)
    (hf : HasFDerivAt (c ∘ b ∘ a) r x) (hi : Function.Injective r) :
    Function.Bijective (fderiv ℂ a x) ∧ Function.Injective (fderiv ℂ b (a x)) := by
  have hh := hf.unique (hc.differentiableAt.hasFDerivAt.comp x
    (hb.differentiableAt.hasFDerivAt.comp x ha.differentiableAt.hasFDerivAt))
  rw [hh] at hi
  simp only [Function.Injective, ContinuousLinearMap.comp_apply] at hi
  have hj : Function.Injective (fderiv ℂ a x) := fun u v huv => hi (by rw [huv])
  have hs : Function.Surjective (fderiv ℂ a x) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(fderiv ℂ a x).toLinearMap) he).mp hj
  refine ⟨⟨hj,hs⟩,?_⟩
  intro u v huv
  obtain ⟨u,rfl⟩ := hs u
  obtain ⟨v,rfl⟩ := hs v
  have eh : u = v := hi (by rw [huv])
  rw [eh]

theorem regular (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {w : Normal n m k 0} {p : Param n m k 0} (hr : Directions d w p)
    {U : ℂ[X]} (hu : U.degree < m) (he : Corrects m d U) :
    Function.Bijective (fderiv ℂ (encodeInput w d U) p) ∧
    Function.Injective (fderiv ℂ (siteMap n m k d) (encodeInput w d U p)) := by
  have ha : AnalyticAt ℂ (encodeInput w d U) p :=
    Family.encoded_at (by omega) (Nat.zero_le k) w d U analyticAt_id
  have hb : AnalyticAt ℂ (siteMap n m k d) (encodeInput w d U p) :=
    Family.mv_map analyticAt_id _
  have hc : AnalyticAt ℂ target (siteMap n m k d (encodeInput w d U p)) :=
    analyticAt_pi_iff.mpr fun i =>
      (Family.monic_value (n:=n) analyticAt_id 0 (2*n)).value
        (a:=fun _ => s (node i)) analyticAt_const
  have he' : finrank ℂ (Param n m k 0) = finrank ℂ (Limit.Point n) := by
    rw [param_dim (by omega) hk (Nat.zero_le k)]
    simp [Limit.Point,Limit.Id]
  have hf := Jac.partial_has (output_at w hm hd p)
  simp_rw [output_site hm hd hk (Nat.zero_le k) hu he] at hf
  exact middle ha hb hc he' hf (hr.injective hm hd hk)

end XXZ.Step61.Specialize

