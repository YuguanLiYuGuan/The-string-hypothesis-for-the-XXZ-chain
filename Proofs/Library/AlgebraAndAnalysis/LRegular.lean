import XXZ.Paper93BFlatMain
import XXZ.Paper93BKDelta

/-! Only the finite exceptional set of Lemma 2.1 has to be avoided.
No non-resonance condition on all positive integers is imposed. -/
noncomputable section
open Filter Polynomial
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step60.Fusion Step61.Orbit Step61.Chart Step61.Site


theorem regular_around (n : ℕ) {α : ℂ} (ha : Complex.sinh α ≠ 0) :
    ∀ᶠ η in 𝓝[≠] α, Flat.Regular n (2 * Complex.cosh η) := by
  have hd : Flat.discriminantFactors n ≠ 0 := by
    unfold Flat.discriminantFactors
    have hp : (X+2 : ℂ[X]) ≠ 0 := by
      simpa only [map_ofNat] using (monic_X_add_C (2 : ℂ)).ne_zero
    have hm : (X-2 : ℂ[X]) ≠ 0 := by
      simpa only [map_ofNat] using (monic_X_sub_C (2 : ℂ)).ne_zero
    exact mul_ne_zero (mul_ne_zero hp hm)
      (Finset.prod_ne_zero_iff.mpr fun j _ => (Step65.Angle.monic j).ne_zero)
  have ht := ((Complex.hasDerivAt_cosh α).const_mul (2 : ℂ)).tendsto_nhdsNE
    (mul_ne_zero two_ne_zero ha)
  exact (ht.eventually ((eventually_eval_ne_zero_cofinite hd).filter_mono
    (nhdsNE_le_cofinite _))).mono fun _ hz => Flat.regular_iff.mpr hz

theorem regular_delta (n : ℕ) {m d : ℕ} (hm : 2 ≤ m) (hd : d.Coprime m) {e : ℂ → ℂ}
    (he₀ : e 0 = angle d m) (he : AnalyticAt ℂ e 0)
    (her : ∀ᶠ t in 𝓝 0, δ m (e t)=t) :
    ∀ᶠ t in 𝓝 (0:ℂ), t ≠ 0 → Flat.Regular n (2 * Complex.cosh (e t)) := by
  have ht : Tendsto e (𝓝 0) (𝓝 (angle d m)) := he₀ ▸ he.continuousAt.tendsto
  have hs : Complex.sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm
  have h := eventually_nhdsWithin_iff.mp (regular_around n hs)
  filter_upwards [ht.eventually h,her] with t ht' he' hn
  apply ht'
  change e t ≠ angle d m
  intro heq
  rw [heq,delta_zero (by omega : 0 < m) d] at he'
  exact hn he'.symm

end XXZ.Paper93B.Centre
