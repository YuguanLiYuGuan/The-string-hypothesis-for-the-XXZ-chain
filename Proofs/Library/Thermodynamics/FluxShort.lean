import XXZ.PhaseFourFluxRemainder

/-! A shifted observation with at most two excluded indices. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Volume
open Step68.Shift Angles
variable {n q b p a : ℕ} {w : Window n q b p a}
namespace Window

open Smooth
variable {l M K : ℝ}


def Short (w : Window n q b p a) (i : Fin q) (e : Bool) (K l M : ℝ) : Prop :=
  ∃ I : Finset (Fin q), (univ \ I).card ≤ 2 ∧
    (∀ h ∈ I, K⁻¹ ≤ ‖w.root h-z w.η (w.v i) e‖) ∧
    |w.shiftLog w.cost i e - ∑ h ∈ I, log ‖w.root h-z w.η (w.v i) e‖| ≤
      2*remBound l M

theorem rem_y (h : w.Strip l M K) (i : Fin q) (e : Bool) :
    1+y w.η (w.v i) e ≠ 0 ∧ |log ‖1+y w.η (w.v i) e‖| ≤ remBound l M := by
  unfold y
  apply boundary_rem h.low
  · cases e <;> simpa [h.imag] using h.lower i
  cases e <;> simpa [h.imag] using h.upper i

theorem short_end (h : w.Strip l M K) {i : Fin q} {e : Bool}
    (hc : w.cost i e = 0)
    (hd : ∀ j ≠ i, K⁻¹ ≤ ‖w.root j-z w.η (w.v i) e‖) :
    w.Short i e K l M := by
  obtain ⟨hu,hv⟩ := rem_y h i e
  refine ⟨univ.erase i,?_,fun j hj => hd j (ne_of_mem_erase hj),
    (side_factors hu (fun j h' => (reciprocal_distance h.one (hd j h')).1) hc hv).trans
      (by linarith [rem_nonneg l M])⟩
  refine le_trans (card_le_card (t:=({i} : Finset (Fin q))) ?_) (by simp)
  intro j hj
  simpa using (mem_sdiff.mp hj).2

set_option maxHeartbeats 650000 in
theorem short_adj (h : w.Strip l M K) {i j : Fin q} {e : Bool} {γ : ℂ}
    (hji : j ≠ i)
    (hc : w.cost i e = -log ‖γ‖)
    (hh : γ = 2*(w.fullArg i e-w.v j) ∨ γ = -(2*(w.fullArg i e-w.v j)))
    (hγ : γ ≠ 0)
    (hs : 1/4 ≤ ‖sincH γ‖ ∧ ‖sincH γ‖ ≤ 1)
    (hd : ∀ u ≠ i, u ≠ j → K⁻¹ ≤ ‖w.root u-z w.η (w.v i) e‖) :
    w.Short i e K l M := by
  obtain ⟨hu,hv⟩ := rem_y h i e
  have ha : (w.fullArg i e).re = (w.v i).re := by cases e <;> simp [fullArg,h.imag]
  have hn : l ≤ (w.fullArg i e + w.v j).re := by
    rw [Complex.add_re,ha];linarith [h.low,h.lower i,h.lower j]
  have hb : (w.fullArg i e + w.v j).re ≤ 2*M := by
    rw [Complex.add_re,ha];linarith [h.upper i,h.upper j]
  obtain ⟨hne,hrem⟩ := adj_quotient h.low hn hb hh hγ hs
  refine ⟨(univ.erase i).erase j,?_,fun u h' => hd u
      (ne_of_mem_erase (mem_of_mem_erase h')) (ne_of_mem_erase h'),
    adj_factors hji hu ?_ hc hγ hv hrem⟩
  · refine le_trans (card_le_card (t:=({i,j} : Finset (Fin q))) ?_) (card_le_two)
    intro v hv
    have := (mem_sdiff.mp hv).2
    simp only [mem_erase,mem_univ,mem_insert,mem_singleton] at this ⊢
    exact Classical.byContradiction fun hx => this ⟨fun h => hx (Or.inr h),fun h => hx (Or.inl h),trivial⟩
  intro u hi
  by_cases hj : u=j
  · subst u
    exact hne
  exact (reciprocal_distance h.one (hd u hi hj)).1

end Window
end XXZ.Step70.Volume
end

