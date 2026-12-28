import XXZ.PhaseThreeJacRepresent

/-! Step 61 count §§5.3–6. Separate labels in the whole punctured
neighbourhood. The recovered branch need not be regular at the
exceptional angle. Compare the analytic, scaled coordinates first,
then undo the scaling where δ is nonzero. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step61.Chart.Jac
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary Nearby
variable {n m k d : ℕ} {η : ℕ → ℂ} {y : Limit.Point n}

def scaled (w : Normal n m k 0) (d : ℕ) (a : ℂ → Param n m k 0) (z : ℂ) :=
  baseRaw w d (z,scaleParam (δ m z) (a z))

theorem scaledRaw_analytic (hm : 2 ≤ m) (hd : d.Coprime m) (w : Normal n m k 0)
    {a : ℂ → Param n m k 0} (ha : AnalyticAt ℂ a (angle d m)) :
    AnalyticAt ℂ (scaled w d a) (angle d m) := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  have hδ : AnalyticAt ℂ (δ m) (angle d m) := Family.delta analyticAt_id hs m
  have ha' : AnalyticAt ℂ (fun z => scaleParam (δ m z) (a z)) (angle d m) :=
    (analyticAt_fst.comp ha).prod ((analyticAt_fst.comp (analyticAt_snd.comp ha)).prod
      (hδ.smul (analyticAt_snd.comp (analyticAt_snd.comp ha))))
  exact (baseRaw_at w hm' d _).comp (f:=fun z => (z,scaleParam (δ m z) (a z)))
    (analyticAt_id.prod ha')

theorem unscaled_injective (n : ℕ) {c : ℂ} (hc : c ≠ 0) :
    Function.Injective (unscaled n c) := by
  intro x y h
  funext i
  have e := congrFun h i
  rw [unscaled_apply,unscaled_apply] at e
  exact mul_left_cancel₀ (by cases i <;> simp [hc]) e

theorem delta_punctured (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m))) :
    ∀ᶠ z in 𝓝[≠] (angle d m), δ m z ≠ 0 := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  have hδ : AnalyticAt ℂ (δ m) (angle d m) := Family.delta analyticAt_id hs m
  refine hδ.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro h
  obtain ⟨j,hj⟩ := (he.eventually h).exists
  exact delta_ne hm' (hη j) hj

theorem Represents.sequence (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m))) (hs : Source m d η (Glue.system n m d) y)
    {b : Glue.Label m d 0 y} {f : ℂ → Values n 0} (hf : Represents m d b f) :
    ∃ u : ∀ i, At m 0 y (η i), ∀ᶠ i in atTop, f (η i) = valueCast n (Nat.zero_mul m) (u i).val := by
  obtain ⟨w,a,_,_,_,ho,rfl⟩ := hf
  obtain ⟨u,hu⟩ := Glue.select_at hm hη hs (Nat.le_of_lt_succ b.1.isLt) (Nat.zero_le _)
    w (a ∘ η) (he.eventually ho)
  refine ⟨u,?_⟩
  filter_upwards [hu] with i hi
  rw [←hi,scaled_recovery];rfl

theorem Represents.near (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m)))
    {b : Glue.Label m d 0 y} {f : ℂ → Values n 0} (hf : Represents m d b f)
    (u : ∀ i, At m 0 y (η i))
    (hu : ∀ᶠ i in atTop, f (η i) = valueCast n (Nat.zero_mul m) (u i).val) :
    Glue.Near η b id u := by
  obtain ⟨w,a,ha,h₁,h₂,_,rfl⟩ := hf
  have hk : b.1.val*m ≤ n := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mp
    (Nat.le_of_lt_succ b.1.isLt)
  have hb : ∀ᶠ i in atTop, recoverAt w d (η i) (a (η i)) = (u i).val := by
    filter_upwards [hu] with i hi
    apply (valueCast n (Nat.zero_mul m)).injective
    rw [scaled_recovery]
    exact hi
  have h := Glue.make_raw (y:=y) (u:=a ∘ η) hm hd hk (Nat.zero_le _) hη he w _
    (ha.continuousAt.tendsto.comp he) strictMono_id u hb
  rw [h₁,h₂] at h
  exact h

theorem separate (hm : 2 ≤ m) (hd : d.Coprime m) (hη : ∀ i, 0 < (η i).re)
    (he : Tendsto η atTop (𝓝 (angle d m))) (hs : Source m d η (Glue.system n m d) y)
    {b b' : Glue.Label m d 0 y} {f f' : ℂ → Values n 0}
    (hf : Represents m d b f) (hf' : Represents m d b' f') (hne : b ≠ b') :
    ∀ᶠ z in 𝓝[≠] (angle d m), f z ≠ f' z := by
  have hh : ¬ (∀ᶠ z in 𝓝 (angle d m), f z = f' z) := by
    intro h
    have hm' : 0 < m := by omega
    obtain ⟨u,hu⟩ := hf.sequence hm' hη he hs
    have hv : ∀ᶠ i in atTop, f' (η i) = valueCast n (Nat.zero_mul m) (u i).val := by
      filter_upwards [he.eventually h,hu] with i hi hu
      exact hi.symm.trans hu
    exact hne (Glue.separate hm' hs b b' id strictMono_id u
      (hf.near hm hd hη he u hu) (hf'.near hm hd hη he u hv))
  obtain ⟨w,a,ha,_,_,_,rfl⟩ := hf
  obtain ⟨w',a',ha',_,_,_,rfl⟩ := hf'
  rcases (scaledRaw_analytic hm hd w ha).eventually_eq_or_eventually_ne
    (scaledRaw_analytic hm hd w' ha') with h|h
  · exact False.elim (hh (h.mono fun z hz => congrArg (unscaled n (δ m z)⁻¹) hz))
  filter_upwards [h,delta_punctured hm hd hη he] with z hz hn
  exact fun e => hz (unscaled_injective n (inv_ne_zero hn) e)

end XXZ.Step61.Chart.Jac
