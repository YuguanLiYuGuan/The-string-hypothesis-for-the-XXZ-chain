import FnSpinPlace
import InsState

/-! Real finite-chain estimates for insertions up to the free ends.
For adjacent intervals no decay estimate is required. -/
noncomputable section
open scoped Classical Matrix.Norms.L2Operator
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Product Step61.Site.Fusion.Spin.Pass Gibbs Gibbs.Bond

variable {L d e p u : ℕ}

theorem norm_place (X : Physical d) (h : p+d ≤ L) : ‖place L p X‖ = ‖X‖ := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [place_insertAt,Centered.Cluster.norm_insert]

theorem norm_mean_place (b z Δ : ℝ) (X : Physical d) (hp : p+d ≤ L) :
    ‖Insertion.mean b z Δ (place L p X)‖ ≤ ‖X‖ := by
  rw [mean_state]
  exact (norm_state_trace (free_self b z Δ L) _).trans_eq (norm_place X hp)

theorem norm_mean_place_mul (b z Δ : ℝ) (X : Physical d) (Y : Physical e)
    (hp : p+d ≤ L) (hu : u+e ≤ L) :
    ‖Insertion.mean b z Δ (place L p X * place L u Y)‖ ≤ ‖X‖ * ‖Y‖ := by
  rw [mean_state]
  refine (norm_state_trace (free_self b z Δ L) _).trans ((norm_mul_le _ _).trans_eq ?_)
  rw [norm_place X hp,norm_place Y hu]

theorem norm_covariance (b z Δ : ℝ) (X : Physical d) (Y : Physical e)
    (hp : p+d ≤ L) (hu : u+e ≤ L) :
    ‖Insertion.mean b z Δ (place L p X * place L u Y) -
      Insertion.mean b z Δ (place L p X) * Insertion.mean b z Δ (place L u Y)‖ ≤
      2 * ‖X‖ * ‖Y‖ := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,mul_assoc,two_mul]
  exact add_le_add (norm_mean_place_mul b z Δ X Y hp hu)
    (mul_le_mul (norm_mean_place b z Δ X hp) (norm_mean_place b z Δ Y hu)
      (norm_nonneg _) (norm_nonneg _))

end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
