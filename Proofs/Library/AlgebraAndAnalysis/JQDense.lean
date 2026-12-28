import XXZ.PhaseFourSpecialCount
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Algebra.MvPolynomial.Monad

/-! Approximation in the input space of the group equation, §3.
It suffices to have one regular point of the polynomial map for the
chosen k. No regularity at the point being approximated is assumed. -/
noncomputable section
open Filter
open scoped Topology
namespace XXZ.Paper93B.JQ
open Step37 Step61 Step61.Chart Step61.Nearby Step61.UnitCount

variable {n m d k : ℕ}

/-- The count at any generic target gives the required regular point
when its k-th entry is positive. -/
theorem regular_of_count (hm : 2 ≤ m) (hk : k*m ≤ n)
    {y : Limit.Point n} (hy : Counts m d y) (ht : 0 < t m d y k) :
    ∃ z, Function.Injective (fderiv ℂ (siteMap n m k d) z) := by
  have hk' : k ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hk
  obtain ⟨x⟩ := (Nat.card_pos_iff.mp ht).1
  exact ⟨x.val, ((hy.regular k hk').2 x).1.1⟩

/-- The inverse function theorem at a single regular point shows that
the given nonzero polynomial remains nonzero after substitution. -/
theorem pullback_ne_zero (hreg : ∃ z, Function.Injective (fderiv ℂ (siteMap n m k d) z))
    {p : Limit.Polys n} (hp : p ≠ 0) :
    MvPolynomial.bind₁ (Glue.system n m d k) p ≠ 0 := by
  obtain ⟨z,hz⟩ := hreg
  have ha : AnalyticAt ℂ (siteMap n m k d) z := Family.mv_map analyticAt_id _
  have hs := (LinearMap.injective_iff_surjective
    (f := (fderiv ℂ (siteMap n m k d) z).toLinearMap)).mp hz
  have he := ha.hasStrictFDerivAt.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs)
  have hf : ∃ᶠ y in 𝓝 (siteMap n m k d z), MvPolynomial.eval y p ≠ 0 :=
    mem_closure_iff_frequently.mp (fc_dense_nonzero hp _)
  rw [← he, frequently_map] at hf
  obtain ⟨x,hx⟩ := hf.exists
  have hv : MvPolynomial.eval x (MvPolynomial.bind₁ (Glue.system n m d k) p) =
      MvPolynomial.eval (siteMap n m k d x) p :=
    MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ _ _
  intro hb
  exact hx (hv.symm.trans (by rw [hb,map_zero]))

/-- Every group input can be approximated by inputs whose images admit
the simultaneous generic count for *all* degrees. -/
theorem counts_frequently (hm : 2 ≤ m) (hd : d.Coprime m) (_hk : k*m ≤ n)
    (hreg : ∃ z, Function.Injective (fderiv ℂ (siteMap n m k d) z)) (x : Limit.Point n) :
    ∃ᶠ z in 𝓝 x, Counts m d (siteMap n m k d z) := by
  obtain ⟨p,hp,h⟩ := UnitCount.general_count n hm hd
  have hf := mem_closure_iff_frequently.mp (fc_dense_nonzero (pullback_ne_zero hreg hp) x)
  refine hf.mono fun z hz => h _ ?_
  have hv : MvPolynomial.eval z (MvPolynomial.bind₁ (Glue.system n m d k) p) =
      MvPolynomial.eval (siteMap n m k d z) p :=
    MvPolynomial.eval₂Hom_bind₁ (RingHom.id ℂ) _ _ _
  exact hv ▸ (show MvPolynomial.eval z (MvPolynomial.bind₁ (Glue.system n m d k) p) ≠ 0 from hz)

end XXZ.Paper93B.JQ
end
