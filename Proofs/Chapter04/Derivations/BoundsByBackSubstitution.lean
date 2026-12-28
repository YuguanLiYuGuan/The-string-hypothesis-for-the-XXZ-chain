import AFOCompare

/-! The final two-sided estimate in 08_easyplane.tex. The proof of the
lower estimate is the project's ClaudeTBAGapB5.density_chain; for the
upper estimate the residual is iterated on the entire run. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical
namespace XXZ.AnnalsGibbs.TBA.Plane.Direct
variable {α b z : ℝ} {r ℓ i j : ℕ}


open BoundedContinuousFunction
variable (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ)
include h0 h

theorem comparison (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) :
    mr α j • tot α b z j ≤ capT α b z r j := by
  have hex := exists_end h0 h h2
  let t := Nat.find hex
  obtain ⟨hj,ht,he⟩ := Nat.find_spec hex
  change j ≤ t at hj
  let ℓ := t-r+1
  have het : r+ℓ-1 = t := by unfold ℓ; omega
  have hrun : ∀ k, r ≤ k → k+1 < r+ℓ → ¬ (row α k).sw := by
    intro k hk hk' hs
    rcases lt_or_ge k j with hlt|hle
    · exact hr k hk hlt hs
    · have hkt : k < Nat.find hex := by change k < t; omega
      exact Nat.find_min hex hkt ⟨hle,
        (show (k:ℕ∞) ≤ (t:ℕ∞) by exact_mod_cast hkt.le).trans ht, Or.inl hs⟩
  let a : Fin ℓ := ⟨j-r, by unfold ℓ; omega⟩
  have h' := err_eq h0 h b z hr1 (by rw [het]; exact ht)
    hrun (by rw [het]; exact he) a
  rw [show r+a.val = j from Nat.add_sub_of_le hrj] at h'
  exact excess_zero.mp h'

theorem backsub {r j : ℕ} (hr1 : 1 ≤ r) (hrj : r ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (hr : ∀ i, r ≤ i → i < j → ¬ (row α i).sw) (x : ℝ) :
    0 < (if j = 1 then sP α x else conv (sP (row α j).c) (hole α b z (j-1)).fn x) ∧
      (if j = 1 then sP α x else conv (sP (row α j).c) (hole α b z (j-1)).fn x) ≤ (tot α b z j).fn x ∧
      mr α j * (tot α b z j).fn x ≤ Hmax α b z r j x := by
  have h1 : 1 ≤ j := hr1.trans hrj
  have hc := (isLen_len h0 h).c_pos h1 h2
  refine ⟨?_, ?_, ?_⟩
  · by_cases hj : j = 1
    · rw [ite_eq_left hj]; exact sP_pos h0 x
    · rw [ite_eq_right hj]
      refine conv_pos (den_sP hc) (sP_pos hc) _ (fun y => (pos_all h0 h b z (j-1) (by omega) (le_trans ?_ h2) y).2) x
      exact_mod_cast Nat.sub_le j 1
  · have h3 := totB_ge h0 h b z h1 h2 x
    rw [tot_fn h0 h]
    refine le_trans (le_of_eq ?_) h3
    by_cases hj : j = 1
    · subst hj
      have h4 : (hole α b z (1-1)).fn = 0 := by
        rw [hole_fn h0 h, ((solC_spec h0 h b z).sol 0 (by simp)).R0, smul_zero]
      rw [ite_eq_left rfl, ite_eq_left rfl, h4, map_zero]
      exact (add_zero _).symm
    · rw [ite_eq_right hj, ite_eq_right hj, zero_add, conv_sP hc]
  · rw [← capT_fn h0 h b z hr1 hrj h2]
    exact BInt.le_iff.1 (comparison h0 h b z hr1 hrj h2 hr) x


#print axioms backsub
end XXZ.AnnalsGibbs.TBA.Plane.Direct
