import AnnalsGibbs.ClaudeTBAMainF3

/-! Annals 2ceadfc, 08_easyplane.tex:662–671. In a fixed row,
the ordinary-row identity holds for all sufficiently large indices. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

/-- Reaching row j+1 excludes the terminal correction to the holes in row j. -/
theorem rhoP_eq_sub_of_reached_succ {α b z : ℝ} {l T H : ℕ → ℝ → ℝ}
    (hS : Equil α b z l T H) {j : ℕ} (hj : 1 ≤ j) (hr : Reached α (j+1)) :
    rhoP α z l T j = T j - H j := by
  have hr' : Reached α j := fun i hi hij => hr i hi (Nat.lt_succ_of_lt hij)
  rw [holes_equil hS hj hr']
  funext x
  rw [Pi.sub_apply, holeP, ite_eq_left (hr j hj (Nat.lt_succ_self j)), add_zero,
    sub_sub_cancel]

/-- Proposition 4.11. For any angles approaching an irrational angle from
the allowed interval, each fixed row is eventually ordinary. All four
functions converge uniformly on ℝ, and the three densities converge in L¹. -/
theorem irrational_row_convergence {α : ℝ} (h0 : 0 < α) (h : α < 1/2)
    (hi : Irrational α) {a b z : ℕ → ℝ} {b₀ z₀ : ℝ}
    (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 b₀)) (hz : Tendsto z atTop (𝓝 z₀))
    {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) (b n) (z n) (l n) (T n) (H n))
    {l₀ T₀ H₀ : ℕ → ℝ → ℝ} (hS₀ : Equil α b₀ z₀ l₀ T₀ H₀) {j : ℕ} (hj : 1 ≤ j) :
    Reached α (j+1) ∧ (∀ᶠ n in atTop, Reached (a n) (j+1)) ∧
    TendstoUniformly (fun n => l n j) (l₀ j) atTop ∧
    TendstoUniformly (fun n => T n j) (T₀ j) atTop ∧
    TendstoUniformly (fun n => H n j) (H₀ j) atTop ∧
    TendstoUniformly (fun n => rhoP (a n) (z n) (l n) (T n) j) (rhoP α z₀ l₀ T₀ j) atTop ∧
    Tendsto (fun n => ∫ x, |T n j x - T₀ j x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |H n j x - H₀ j x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |rhoP (a n) (z n) (l n) (T n) j x - rhoP α z₀ l₀ T₀ j x|)
      atTop (𝓝 0) := by
  obtain ⟨hr, -, -, hl, hT, hH, -, hTi, hHi, hρi⟩ :=
    irrational_solution_limit h0 h.le hi ha0 ha2 ha hb hz hS hS₀ hj
  have hr₀ : Reached α (j+1) := (reached_iff h0 h.le _).2 (by
    rw [(len_eq_top_iff h0 h.le).2 hi]
    exact le_top)
  refine ⟨hr₀, hr.mono fun _ hn => hn.1, hl, hT, hH, ?_, hTi, hHi, hρi⟩
  have heq : (fun n => rhoP (a n) (z n) (l n) (T n) j) =ᶠ[atTop]
      (fun n => T n j) - (fun n => H n j) :=
    hr.mono fun n hn => rhoP_eq_sub_of_reached_succ (hS n) hj hn.1
  rw [rhoP_eq_sub_of_reached_succ hS₀ hj hr₀, tendstoUniformly_congr heq]
  exact hT.sub hH

#print axioms rhoP_eq_sub_of_reached_succ
#print axioms irrational_row_convergence

end XXZ.AnnalsGibbs.TBA.Main
end
