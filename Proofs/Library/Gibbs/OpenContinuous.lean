import AnnalsGibbs.OpenSector

/-! The equation after clearing denominators holds at every spectral
parameter, including the roots and the zeros of the boundary factors. -/
noncomputable section
open Matrix Complex Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Open
variable {L : ℕ}

theorem avoid (x : ℂ) : ∀ᶠ h in 𝓝[≠] (0 : ℂ), sinh (x+h) ≠ 0 := by
  by_cases hx : sinh x ≠ 0
  · have h : ContinuousAt (fun z => sinh (x+z)) 0 := by fun_prop
    exact h.continuousWithinAt.eventually_ne (by simpa using hx)
  push Not at hx
  have hc : cosh x ≠ 0 := by
    intro h
    have k := cosh_sq_sub_sinh_sq x
    simp [hx,h] at k
  filter_upwards [(hasDerivAt_sinh _).tendsto_slope_zero.eventually_ne hc] with h hh
  intro he
  simp [hx,he] at hh

theorem avoid2 (x : ℂ) : ∀ᶠ h in 𝓝[≠] (0 : ℂ), sinh (x+(h+h)) ≠ 0 := by
  have hc : Tendsto (fun h : ℂ => h+h) (𝓝[≠] 0) (𝓝 0) := by
    have h : Tendsto (fun z : ℂ => z+z) (𝓝[≠] 0) (𝓝 ((0:ℂ)+0)) :=
      (continuousAt_id.add continuousAt_id).continuousWithinAt
    simpa only [zero_add] using h
  refine (tendsto_nhdsWithin_iff.mpr ⟨hc,?_⟩).eventually (avoid x)
  filter_upwards [self_mem_nhdsWithin] with h hh
  change h ≠ 0 at hh
  change h+h ≠ 0
  rw [← two_mul]
  exact mul_ne_zero two_ne_zero hh

variable {l : List (Fin L)} {η : ℂ} (θ : Fin L → ℂ) (p q u : ℂ)

theorem tau_continuous (l : List (Fin L)) (η : ℂ) : ContinuousAt (tau l η θ p q) u := by
  have hp := (Block.ContinuousEntries.ends (x := u) (L := L)
    (a := fun _ => 1) (d := fun _ => 1) continuousAt_const continuousAt_const).row
    (η := fun _ => η) continuousAt_const
    (w := fun x j => x + θ j) (fun j => continuousAt_id.add continuousAt_const) l.reverse
  have hk := Block.ContinuousEntries.ends (L := L) (x := u)
    (a := fun x => b q x) (d := fun x => b q (-x)) (by unfold b; fun_prop) (by unfold b; fun_prop)
  have h := (hk.join hp (η := fun _ => sinh η) continuousAt_const).row
    (η := fun _ => η) continuousAt_const
    (w := fun x j => x - θ j) (fun j => continuousAt_id.sub continuousAt_const) l
  have hc : ContinuousAt (fun x => b p (x+η)) u := by unfold b; fun_prop
  have hd : ContinuousAt (fun x => b p (-x-η)) u := by unfold b; fun_prop
  exact (hc.smul h.a).add (hd.smul h.d)

set_option maxHeartbeats 2000000 in
theorem all_parameters {N : ℕ} (s : Sector L N) (v : s.val → ℂ)
    (hl : l.Nodup) (hall : ∀ i, i ∈ l) (he : sinh η ≠ 0)
    (hv : ∀ i j, i ≠ j → Regular η (v i) (v j)) (hb : Bethe η θ p q v)
    (ht : ∀ i, t η (v i) ≠ 0) (hr : ∀ i, r η (v i) ≠ 0) :
    let ψ := vector s (fun i => creation l η θ q (v i))
    (poly η v Finset.univ u * t η u) • (transfer N l η θ p q u *ᵥ ψ) =
      numerator η θ p q v u • ψ := by
  let ψ := vector s (fun i => creation l η θ q (v i))
  have hc : Continuous (fun x => transfer N l η θ p q (u+x)) := by
    have h := continuous_iff_continuousAt.mpr (fun v => tau_continuous θ p q v l η)
    exact (h.comp (continuous_const.add continuous_id)).matrix_submatrix _ _
  have hp (a : ℂ) : Continuous (fun x => poly η v Finset.univ (a+x)) := by
    unfold poly
    apply continuous_finsetProd
    intro i _
    fun_prop
  have hb' : Continuous (bulk θ) := by
    unfold bulk
    apply continuous_finsetProd
    intro i _
    fun_prop
  have hn : Continuous (poly η v Finset.univ) := by
    simpa using hp 0
  have h1 : ContinuousAt (fun x => (poly η v Finset.univ (u+x) * t η (u+x)) •
      (transfer N l η θ p q (u+x) *ᵥ ψ)) 0 := by
    have ht' : Continuous (fun x => t η (u+x)) := by unfold t; fun_prop
    exact (((hp u).mul ht').smul (hc.matrix_mulVec (continuous_const (y := ψ)))).continuousAt
  have hnum : Continuous (fun x => numerator η θ p q v (u+x)) := by
    have he' : Continuous (ends p q) := by unfold ends b; fun_prop
    have hu : Continuous (fun x : ℂ => u+x) := continuous_const.add continuous_id
    have hr' : Continuous (fun x : ℂ => r η (u+x)) :=
      continuous_sinh.comp (((hu.add hu).add continuous_const).add continuous_const)
    have hd := hu.add (continuous_const (y := η))
    exact (((hr'.mul (he'.comp hu)).mul (hb'.comp hd)).mul
      (hn.comp (hu.sub continuous_const))).add
      ((((continuous_sinh.comp (hu.add hu)).mul
        (he'.comp (hu.neg.sub continuous_const))).mul (hb'.comp hu)).mul (hn.comp hd))
  have h2 : ContinuousAt (fun x => numerator η θ p q v (u+x) • ψ) 0 :=
    (hnum.smul (continuous_const (y := ψ))).continuousAt
  have ha : ∀ᶠ x in 𝓝[≠] (0 : ℂ), r η (u+x) ≠ 0 := by
    unfold r
    filter_upwards [avoid2 (u+u+η+η)] with x hx
    rwa [show u+x+(u+x)+η+η = u+u+η+η+(x+x) by ring]
  have hz (i) : ∀ᶠ x in 𝓝[≠] (0 : ℂ), Regular η (u+x) (v i) := by
    filter_upwards [ha,avoid (u-v i),avoid (u+v i+η),avoid (u+v i),avoid (u-v i+η)]
      with x hx h k m n
    refine ⟨?_,?_,?_,?_,ht i,hx,hr i⟩
    · unfold X; rwa [show u+x-v i = u-v i+x by ring]
    · unfold Y; rwa [show u+x+v i+η = u+v i+η+x by ring]
    · rwa [show u+x+v i = u+v i+x by ring]
    · rwa [show u+x-v i+η = u-v i+η+x by ring]
  have h := tendsto_nhds_unique_of_eventuallyEq
    (h1.continuousWithinAt (s := ({0} : Set ℂ)ᶜ))
    (h2.continuousWithinAt (s := ({0} : Set ℂ)ᶜ))
    ((ha.and (eventually_all.mpr hz)).mono fun x h =>
      on_shell θ p q (u+x) s v hl hall he hv hb h.1 h.2)
  simpa only [add_zero] using h

#print axioms all_parameters

end XXZ.AnnalsGibbs.Q.Generic.ABA.Open
