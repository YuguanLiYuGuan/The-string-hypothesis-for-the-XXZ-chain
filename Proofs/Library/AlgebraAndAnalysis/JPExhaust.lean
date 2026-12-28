import XXZ.Paper93BJPNearby
import XXZ.Paper93BJQDense

/-!
The converse in §3.5 at homogeneous sites, used in Proposition 3.7.
Suppose the residual polynomial of x is missing from the actual lines.
At x every continued section for the same k then has a different value.
This inequality persists near x simultaneously for the finitely many
actual lines. Approximate x in the input space by z with a generic output.
The covering of the generic fibre forces one of the sections to take
the value z, giving a contradiction.

The regular point required for density may be anywhere in the input space.
No regularity of the solution x is assumed.
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre

open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize Step61.UnitCount

variable {n m d k : ℕ} {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {R f P : Word n → ℂ[X]}

theorem all_residual_of_regular (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (h : Homogeneous n m d O H A B τ) (ha : CT.Attached A B m d R f P)
    (hreg : ∃ z, Function.Injective (fderiv ℂ (siteMap n m k d) z))
    (x : Limit.Point n) (hx : siteMap n m k d x = 0) :
    ∃ i, R i = Glue.core m k x := by
  obtain ⟨s, g, hg, hs⟩ := nearby_groups hm hd h ha
  have hφ : Tendsto (siteMap n m k d) (𝓝 x) (𝓝 0) := by
    have hA : AnalyticAt ℂ (siteMap n m k d) x := Family.mv_map analyticAt_id _
    rw [← hx]
    exact hA.continuousAt.tendsto
  by_contra! hmiss
  have hne (i : Word n) : ∀ᶠ z in 𝓝 x,
      (k,z) ≠ (s i, g i (siteMap n m k d z)) := by
    by_cases hi : k = s i
    · have hdiff : x ≠ g i 0 := by
        intro he
        apply hmiss i
        rw [hi, he]
        exact (hg i).residual.symm
      have ht : Tendsto (fun z => z - g i (siteMap n m k d z))
          (𝓝 x) (𝓝 (x - g i 0)) := tendsto_id.sub ((hg i).continuous.tendsto.comp hφ)
      filter_upwards [ht.eventually_ne (sub_ne_zero.mpr hdiff)] with z hz
      exact fun he => hz (sub_eq_zero.mpr (Prod.mk.inj he).2)
    exact Eventually.of_forall fun _ he => hi (Prod.mk.inj he).1
  have hfreq := JQ.counts_frequently hm hd hk hreg x
  obtain ⟨z, hc, hcov, hdis⟩ :=
    (hfreq.and_eventually ((hφ.eventually hs).and (eventually_all.mpr hne))).exists
  obtain ⟨i, hi⟩ := hcov hc k hk z rfl
  exact hdis i hi

/-- A nonempty k-th fibre at one generic target suffices. -/
theorem all_residual (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (h : Homogeneous n m d O H A B τ) (ha : CT.Attached A B m d R f P)
    (hex : ∃ y : Limit.Point n, Counts m d y ∧ ∃ z, siteMap n m k d z = y)
    (x : Limit.Point n) (hx : siteMap n m k d x = 0) :
    ∃ i, R i = Glue.core m k x := by
  obtain ⟨y, hy, z, hz⟩ := hex
  have hk' : k ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hk
  have hb := ((hy.regular k hk').2 ⟨z, congrFun hz⟩).1
  exact all_residual_of_regular hm hd hk h ha ⟨z, hb.1⟩ x hx

/-- Version using the entry of the generic counting formula directly. -/
theorem all_residual_of_count (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (h : Homogeneous n m d O H A B τ) (ha : CT.Attached A B m d R f P)
    {y : Limit.Point n} (hy : Counts m d y) (ht : 0 < t m d y k)
    (x : Limit.Point n) (hx : siteMap n m k d x = 0) :
    ∃ i, R i = Glue.core m k x :=
  all_residual_of_regular hm hd hk h ha (JQ.regular_of_count hm hk hy ht) x hx

end XXZ.Paper93B.Centre
