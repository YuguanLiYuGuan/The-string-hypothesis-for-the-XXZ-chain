import XXZ.Paper93BCTActual
import XXZ.PhaseFourSpecialGroups

/-!
Proposition 3.7 and the realization argument in §3.5.
The proof of XXZ.Step61.Specialize.transport gives an equivalence at
one generic target. Here the sections are chosen first. They cover
the fibre at every sufficiently near target satisfying UnitCount.Counts.
This order of quantifiers allows the target to come from a perturbation
of a prescribed solution in the input space.
-/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre

open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize Step61.UnitCount

variable {n m d : ℕ} {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {R f P : Word n → ℂ[X]}

set_option maxHeartbeats 1100000 in
theorem nearby_groups (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : Homogeneous n m d O H A B τ) (ha : CT.Attached A B m d R f P) :
    ∃ (s : Word n → ℕ) (g : Word n → Limit.Point n → Limit.Point n),
      (∀ i, Specialize.Solution m d (R i) (s i) (g i)) ∧
      ∀ᶠ y in 𝓝 (0 : Limit.Point n), Counts m d y →
        ∀ k : ℕ, k*m ≤ n → ∀ z, siteMap n m k d z = y →
          ∃ i, (k,z) = (s i, g i y) := by
  classical
  unfold CT.Attached at ha
  choose s w x a hx hl hr hR hf hP using ha
  have hsep := Specialize.separation h hm hd (h.variations hm hd) hx hl
  choose u g hu hg he using fun i => Specialize.auxiliary hm hd (hx i).bound (hr i)
    (hl i).solved.self_of_nhds
  refine ⟨s, g, ?_, ?_⟩
  · intro i
    rw [hR i, ← (hl i).initial]
    exact hg i
  have hi : ∀ᶠ y in 𝓝 (0 : Limit.Point n),
      Function.Injective (fun i => Specialize.coeffs (u i y)) := by
    have hs : ∀ᶠ y in 𝓝 (0 : Limit.Point n), ∀ i j,
        Specialize.coeffs (u i y) = Specialize.coeffs (u j y) → i = j := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ _ => hij
      filter_upwards [Specialize.stable (hu i) (hu j) (hsep.ne hij)]
        with y hy using fun e => (hy e).elim
    filter_upwards [hs] with _ h' using fun {_ _} => h' _ _
  filter_upwards [hi, eventually_all.mpr he] with y hy ha'
  intro hcount k hk z hz
  choose j hj hidx using ha'
  have hj' : Function.Injective j := by
    intro i l e
    apply hy
    exact (hj i).symm.trans ((congrArg Specialize.code e).trans (hj l))
  let _ := hcount.modelType 0
  have hsurj := ((Fintype.bijective_iff_injective_and_card j).mpr
    ⟨hj', (Specialize.model_card hcount).symm⟩).2
  have hk' : k ≤ n/m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr hk
  let c : Specialize.ClassIndex m d y := ⟨⟨k,Nat.lt_succ_of_le hk'⟩, z, congrFun hz⟩
  obtain ⟨b, hb⟩ := Specialize.projects hcount c
  obtain ⟨i, rfl⟩ := hsurj b
  have hi' : Specialize.index (j i) = (k,z) :=
    congrArg (fun v : Specialize.ClassIndex m d y => (v.1.val, v.2.val)) hb
  exact ⟨i, hi'.symm.trans (hidx i)⟩

end XXZ.Paper93B.Centre
