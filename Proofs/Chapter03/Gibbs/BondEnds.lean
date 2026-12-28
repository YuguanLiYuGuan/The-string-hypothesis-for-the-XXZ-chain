import AnnalsGibbs.BondLocal

/-! Free, open and twisted periodic ends. The end contribution is set
to zero for n < 2, outside the model's stated range. This allows all
three exponents to be used as Product.State on natural lengths. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000
variable {n d : ℕ}

variable (b z Δ gL gR φ : ℝ) (periodic : Bool)

/-- Site 0 is the left end. The twisted bond is ordered from n-1 to 0. -/
def boundary (n : ℕ) : Physical n :=
  if 2 ≤ n then
    if periodic then pair b Δ φ n (n-1) 0
    else field (2*b*gL) n 0 + field (2*b*gR) n (n-1)
  else 0

def exponent : Product.State := fun n =>
  freeExponent b z Δ n + boundary b Δ gL gR φ periodic n

theorem free_sum (n : ℕ) :
    freeExponent b z Δ n =
      (∑ i ∈ range n, field z n i) + ∑ i ∈ range (n-1), pair b Δ 0 n i (i+1) := by
  unfold freeExponent cutExponent masked
  rw [sum_add_distrib]
  cases n with
  | zero => simp
  | succ n =>
    congr 1
    rw [sum_range_succ]
    simp only [Nat.succ_lt_succ_iff,lt_self_iff_false,false_and,ite_false,
      Nat.succ_sub_one,add_zero]
    exact sum_congr rfl fun i hi => by simp [mem_range.mp hi]

theorem cut_self (n c : ℕ) : IsSelfAdjoint (cutExponent b z Δ n c) := by
  unfold IsSelfAdjoint cutExponent
  rw [star_sum]
  exact sum_congr rfl fun i _ => masked_star _ _ _ _ _ i

theorem free_self (n : ℕ) : IsSelfAdjoint (freeExponent b z Δ n) := cut_self b z Δ n 0

theorem boundary_self (n : ℕ) : IsSelfAdjoint (boundary b Δ gL gR φ periodic n) := by
  unfold IsSelfAdjoint boundary
  split
  · split
    · rw [pair_star _ _ _ (by omega)]
    · rw [star_add,field_star,field_star]
  · rw [star_zero]

theorem exponent_self (n : ℕ) : IsSelfAdjoint (exponent b z Δ gL gR φ periodic n) :=
  (free_self b z Δ n).add (boundary_self b Δ gL gR φ periodic n)

theorem free_ends (n : ℕ) :
    exponent b z Δ 0 0 φ false n = freeExponent b z Δ n := by
  simp [exponent,boundary,field]

def bound := 16*size b z Δ + (|2*b*gL| + |2*b*gR|)

theorem le_bound : 16*size b z Δ ≤ bound b z Δ gL gR :=
  le_add_of_nonneg_right (add_nonneg (abs_nonneg _) (abs_nonneg _))

theorem boundary_norm (n : ℕ) : ‖boundary b Δ gL gR φ periodic n‖ ≤ bound b z Δ gL gR := by
  have hs := size_nonneg b z Δ
  have hc := le_bound b z Δ gL gR
  unfold boundary
  split
  · split
    · have hp : pairBound b Δ ≤ size b z Δ := le_add_of_nonneg_left (abs_nonneg _)
      exact (pair_norm _ _ _ _ _ _).trans (by linarith)
    · refine (norm_add_le _ _).trans ((add_le_add (field_norm _ _ _) (field_norm _ _ _)).trans ?_)
      exact le_add_of_nonneg_left (by positivity)
  · rw [norm_zero]; linarith

theorem boundary_local (n : ℕ) {C : ℝ} (hc : bound b z Δ gL gR ≤ C) :
    LocalCut (freeExponent b z Δ n) (exponent b z Δ gL gR φ periodic n) C := by
  have he : exponent b z Δ gL gR φ periodic n - cutExponent b z Δ n 0 =
      boundary b Δ gL gR φ periodic n := add_sub_cancel_left _ _
  apply local_of_two_sites b z Δ 0 0 (n-1) ((le_bound b z Δ gL gR).trans hc)
  · rw [he]; exact (boundary_norm b z Δ gL gR φ periodic n).trans hc
  · intro k hk hk'
    rw [he,boundary]
    split
    · split
      · exact pair_away hk' hk b Δ φ
      · exact fun a c => (field_away hk _ a c).add_left (field_away hk' _ a c)
    · exact fun _ _ => Commute.zero_left _

#print axioms free_sum
#print axioms free_self
#print axioms exponent_self
#print axioms boundary_local
end XXZ.AnnalsGibbs.Gibbs.Bond
end
