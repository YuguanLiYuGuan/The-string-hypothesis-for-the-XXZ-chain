import AnnalsGibbs.TailInsert

/-! Apply the second, finite-volume inequality of eq:cluster. Intervals
[x,y] are clipped to the chain. A matrix supported there commutes
with all exterior matrix units and must preserve spin on the interval. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

def ActsOn (n x y : ℕ) (A : Physical n) : Prop :=
  let s := (range n).filter fun p => x ≤ p ∧ p ≤ y
  (∀ p ∈ range n, p ∉ s → Away A p) ∧ Commute (∑ p ∈ s, Sz n p) A

def IntervalDecay (H : Product.State) : Prop :=
  ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧
    ∀ (n x y a b m : ℕ) (X Y : Physical n), x ≤ y → a ≤ b → x < n → a < n →
      ActsOn n x y X → ActsOn n a b Y → (y + m < a ∨ b + m < x) →
      ‖connected (H n) X Y‖ ≤ C^((y+1-x)+(b+1-a)+1) * ‖X‖ * ‖Y‖ * Real.exp (-γ*m)

theorem actsOn_neighbourhood {n d R : ℕ} {i : Site d n} {r : Bool} {X : Physical n}
    (hX : LocalObservable r d R n i X) :
    let x := offset r i.val (n-(i.val+d))
    ActsOn n (x-(R+1)) (x+d+R) X := by
  have eq : ∀ x : ℕ, neighbourhood n x d R =
      (range n).filter (fun p => x-(R+1) ≤ p ∧ p ≤ x+d+R) := by
    intro x
    ext p
    simp only [neighbourhood,mem_filter]
    have e : x ≤ p+R+1 ↔ x-(R+1) ≤ p := by omega
    rw [e]
  unfold LocalObservable at hX
  rw [eq] at hX
  exact hX

theorem interval_implies_local {b z Δ : ℝ} (h : IntervalDecay (freeExponent b z Δ)) :
    LocalCluster b z Δ := by
  obtain ⟨C,γ,hC,hγ,h⟩ := h
  intro r d hd R
  let w := d+2*R+2
  have h0 : 0 ≤ C := by linarith
  refine ⟨w,C^(w+w+1),γ,by positivity,hγ,?_⟩
  filter_upwards [eventually_ge_atTop d] with n hn m i j X Y hX hY hg
  let x := offset r i.val (n-(i.val+d))
  let a := offset r j.val (n-(j.val+d))
  have hx : x < n := by unfold x offset; split <;> omega
  have ha : a < n := by unfold a offset; split <;> omega
  have hs : x+d+R+m < a-(R+1) ∨ a+d+R+m < x-(R+1) := by
    unfold w at hg
    unfold x a offset
    cases r <;> simp <;> omega
  refine (h n (x-(R+1)) (x+d+R) (a-(R+1)) (a+d+R) m X Y
    (by omega) (by omega) (by omega) (by omega)
    (actsOn_neighbourhood hX) (actsOn_neighbourhood hY) hs).trans ?_
  have he : (x+d+R+1-(x-(R+1)))+(a+d+R+1-(a-(R+1)))+1 ≤ w+w+1 := by
    unfold w
    omega
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC he) (norm_nonneg _))
    (norm_nonneg _)) (Real.exp_pos _).le

theorem from_intervals {b z Δ : ℝ} (h : IntervalDecay (freeExponent b z Δ)) :
    ∀ r d, 0 < d → Clustering (freeExponent b z Δ) r d :=
  xxz_clustering b z Δ (interval_implies_local h)

#print axioms actsOn_neighbourhood
#print axioms interval_implies_local
#print axioms from_intervals
end XXZ.AnnalsGibbs.Gibbs.Bond
end
