import XXZ.PhaseFourShiftMove
/-! Reindex a full sequence estimate. Even when j tends to infinity with
repetitions, a failure at j(i) produces a failure on a full sequence.
We can fill missing indices with any admissible comparison sequence. -/
noncomputable section
open Filter Set Real
open scoped Topology
namespace XXZ.Step70.Shift

theorem reindex {a b : ℝ} {P : ℕ → ℝ → Prop} {f : ℕ → ℝ → ℝ}
    {v u : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 a)) (hp : ∀ᶠ n in atTop, P n (v n))
    (h : ∀ w : ℕ → ℝ, Tendsto w atTop (𝓝 a) →
      (∀ᶠ n in atTop, P n (w n)) → Tendsto (fun n => f n (w n)) atTop (𝓝 b))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hu : Tendsto u atTop (𝓝 a)) (hu' : ∀ᶠ i in atTop, P (j i) (u i)) :
    Tendsto (fun i => f (j i) (u i)) atTop (𝓝 b) := by
  classical
  apply tendsto_def.mpr
  intro t ht
  let Q (n : ℕ) := ∃ i, j i = n ∧ f n (u i) ∉ t
  let w (n : ℕ) := if e : Q n then u (Classical.choose e) else v n
  have aux (R : ℕ → ℝ → Prop) (h1 : ∀ᶠ n in atTop, R n (v n))
      (h2 : ∀ᶠ i in atTop, R (j i) (u i)) : ∀ᶠ n in atTop, R n (w n) := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp h2
    filter_upwards [h1,eventually_gt_atTop ((Finset.range m).sup j)] with n hn ht'
    by_cases e : Q n
    · rw [show w n = u (Classical.choose e) from dif_pos e]
      have he := (Classical.choose_spec e).1
      have hi : m ≤ Classical.choose e := by
        by_contra! hi
        exact ht'.not_ge (he ▸ (Finset.le_sup (f:=j) (Finset.mem_range.mpr hi)))
      exact (congrArg (fun m => R m (u (Classical.choose e))) he).mp (hm _ hi)
    · unfold w; rw [dif_neg e]; exact hn
  have hw : Tendsto w atTop (𝓝 a) :=
    tendsto_def.mpr fun s hs => aux (fun _ x => x ∈ s) (hv.eventually hs) (hu.eventually hs)
  have he := h w hw (aux P hp hu')
  change ∀ᶠ i in atTop, f (j i) (u i) ∈ t
  filter_upwards [hj.eventually (he.eventually ht)] with i hi
  change f (j i) (w (j i)) ∈ t at hi
  by_contra hh
  have e : Q (j i) := ⟨i,rfl,hh⟩
  rw [show w (j i) = u (Classical.choose e) from dif_pos e] at hi
  exact (Classical.choose_spec e).2 hi

end XXZ.Step70.Shift
end
