import AnnalsGibbs.SpinSupport
import AnnalsGibbs.SpinHomogeneous
import AnnalsGibbs.TailCluster

/-! Alhambra, Capel, Gondolf, Ruiz-de-Alarcón and Scalet (2026),
doi:10.1007/s00023-026-01655-6, Proposition 2.9, specialized to
homogeneous spin-1/2 chains of range one. The published result is an
explicit premise. Only nonempty separating intervals are needed.
Operators on the first and last segments include the exterior identity.
The first operator in the published estimate is Xᴴ. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1100000
variable {n : ℕ}

def OnPrefix (i : ℕ) (X : Physical n) : Prop :=
  ∃ d : ℕ, ∃ h : i+d = n, ∃ A : Physical i, X = (h ▸ leftPart false i d A)

def OnSuffix (j : ℕ) (Y : Physical n) : Prop :=
  ∃ d : ℕ, ∃ h : j+d = n, ∃ B : Physical d, Y = (h ▸ rightPart false j d B)

def UniformClustering : Prop :=
  ∀ H : Product.State, HomogeneousNearestNeighbour H →
    ∃ c α : ℝ, 0 < c ∧ 0 < α ∧
      ∀ n i j : ℕ, 0 < i → i < j → j < n →
        ∀ X Y : Physical n, OnPrefix i X → OnSuffix j Y →
          ‖connected (H n) X Y‖ ≤ c * ‖X‖ * ‖Y‖ * Real.exp (-α * (j-i : ℕ))

theorem prefix_of_acts {x y i : ℕ} {X : Physical n}
    (h : ActsOn n x y X) (hy : y < i) (hi : i ≤ n) : OnPrefix i X := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
  refine ⟨d,rfl,exists_leftPart_of_away (r:=false) (n:=i) (d:=d) ?_⟩
  intro p hp hn
  change i ≤ p at hp
  exact h.1 p (mem_range.mpr hn) (fun hm => by have := (mem_filter.mp hm).2.2; omega)

theorem suffix_of_acts {x y j : ℕ} {X : Physical n}
    (h : ActsOn n x y X) (hx : j ≤ x) (hj : j ≤ n) : OnSuffix j X := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hj
  refine ⟨d,rfl,exists_rightPart_of_away (r:=false) (n:=j) (d:=d) ?_⟩
  intro p _ hn
  simp only [leftStart,Bool.false_eq_true,ite_false,zero_add] at hn
  exact h.1 p (mem_range.mpr (by omega))
    (fun hm => by have := (mem_filter.mp hm).2.1; omega)

theorem norm_connected_swap {K : Physical n} (hk : IsSelfAdjoint K) (X Y : Physical n) :
    ‖connected K X Y‖ = ‖connected K Y X‖ := by
  have hs : (state K)ᴴ = state K := (state_pos hk).posSemidef.isHermitian
  have he (A : Physical n) : star ((state K * A).trace) = (state K * Aᴴ).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,hs,trace_mul_comm]
  have h : star (connected K X Y) = connected K Y X := by
    simp only [connected,star_sub,star_mul,he,conjTranspose_mul,conjTranspose_conjTranspose]
  rw [← h,norm_star]

theorem norm_connected_le {K : Physical n} (hk : IsSelfAdjoint K) (X Y : Physical n) :
    ‖connected K X Y‖ ≤ 2 * ‖X‖ * ‖Y‖ := by
  unfold connected
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,mul_assoc,two_mul]
  exact add_le_add (norm_state_pair hk _ _) (mul_le_mul
    ((norm_state_trace hk Xᴴ).trans (Matrix.l2_opNorm_conjTranspose X).le)
    (norm_state_trace hk Y) (norm_nonneg _) (norm_nonneg _))

theorem intervalDecay_of_uniform (h : UniformClustering) (b z Δ : ℝ) :
    IntervalDecay (freeExponent b z Δ) := by
  obtain ⟨c,α,hc,hα,hdec⟩ := h _ (free_homogeneous b z Δ)
  let C := max 2 c
  have h2 : 2 ≤ C := le_max_left _ _
  have h1 : 1 ≤ C := by linarith
  refine ⟨C,α,h1,hα,?_⟩
  intro n x y a t m X Y _ _ hx ha hX hY hg
  have hpow : C ≤ C^((y+1-x)+(t+1-a)+1) := by
    simpa only [pow_one] using pow_le_pow_right₀ h1
      (show 1 ≤ (y+1-x)+(t+1-a)+1 by omega)
  have hk := free_self b z Δ n
  by_cases hm : m = 0
  · subst m
    rw [Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact (norm_connected_le hk X Y).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h2.trans hpow)
        (norm_nonneg _)) (norm_nonneg _))
  have hleft (x y a t : ℕ) (X Y : Physical n) (ha : a < n)
      (hX : ActsOn n x y X) (hY : ActsOn n a t Y) (hg : y+m < a) :
      ‖connected (freeExponent b z Δ n) X Y‖ ≤ c * ‖X‖ * ‖Y‖ * Real.exp (-α * m) := by
    have hdis := hdec n (y+1) (y+1+m) (by omega) (by omega) (by omega) X Y
      (prefix_of_acts hX (by omega) (by omega)) (suffix_of_acts hY (by omega) (by omega))
    rw [Nat.add_sub_cancel_left] at hdis
    exact hdis
  refine le_trans (b:=c * ‖X‖ * ‖Y‖ * Real.exp (-α * m)) ?_ ?_
  · rcases hg with hg | hg
    · exact hleft x y a t X Y ha hX hY hg
    · rw [norm_connected_swap hk, mul_right_comm c]
      exact hleft a t x y Y X hx hY hX hg
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ((le_max_right 2 c).trans hpow) (norm_nonneg _))
      (norm_nonneg _)) (Real.exp_pos _).le

#print axioms prefix_of_acts
#print axioms suffix_of_acts
#print axioms norm_connected_swap
#print axioms norm_connected_le
#print axioms intervalDecay_of_uniform
end XXZ.AnnalsGibbs.Gibbs.Bond
end
