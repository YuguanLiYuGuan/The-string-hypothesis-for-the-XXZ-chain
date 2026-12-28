import AnnalsGibbs.ShiftTrace

/-! The single conjugation in oneSide needs time one. Apply the
half-time bound at twice the interaction strength. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder
set_option maxHeartbeats 1500000
variable {n l d k : ℕ} {r : Bool} {H : Product.State}

def shiftCost (C : ℝ) (d : ℕ) := 1 + 2^d * localSize (2*C)
def shiftError (C : ℝ) (d R : ℕ) := 2^d * (tailWeight (R+1) 1 * localSize (2*(2*C)))

variable {a b : Finset ℤ} {T : ℤ → Physical (l+d+k)} {C J : ℝ}
    (hJ : 0 ≤ J) (hC : 4*b.card*J ≤ C)
    (hT : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hR : ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j))
    (r : Bool) (hmem : ∀ i j, unitBlock r l d k i j ∈ supported a b T 1)
include hJ hC hT hR hmem in
theorem oneSide_bonds (R : ℕ) :
    ‖oneSide r l d k (∑ i ∈ a, T i)‖ ≤ shiftCost C d ∧
    ‖oneSide r l d k (∑ i ∈ a, T i) - oneSide r l d k (cutAt a b T (R+1))‖ ≤
      shiftError C d R := by
  let U := fun i => (2:ℝ) • T i
  have hU : ∀ i ∈ a, ‖U i‖ ≤ 2*J := by
    intro i hi
    unfold U
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hT i hi) (by norm_num)
  have hr : ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (U i) (U j) :=
    fun i hi j hj he => ((hR i hi j hj he).smul_left _).smul_right _
  have hV : ∀ i j, unitBlock r l d k i j ∈ supported a b U 1 :=
    fun i j t ht hd => (hmem i j t ht hd).smul_right _
  have hc : 4*b.card*(2*J) ≤ 2*C := by linarith
  have hj : 0 ≤ 2*J := by positivity
  have hp : (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹ := by constructor <;> norm_num
  have hu : (2:ℝ) • cutAt a b T (R+1) = cutAt a b U (R+1) := by
    simp only [cutAt, U, Finset.smul_sum]
  unfold oneSide
  rw [hu,show (2:ℝ) • ∑ i ∈ a, T i = ∑ i ∈ a, U i from Finset.smul_sum]
  constructor
  · refine (norm_sub_le _ _).trans (add_le_add (by simp) (unit_average_le ?_))
    intro i j
    have hk := uniform_conjugate (le_trans (by positivity) hc)
      (bond_commutator hj hc hU hr) 1 _ (hV i j) _ hp
    rw [one_mul] at hk
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (mul_le_of_le_one_right (norm_nonneg _) (unitBlock_le _ _ _ _ _ _)).trans
      (hk.trans (mul_le_of_le_one_left (Real.exp_pos _).le (unitBlock_le _ _ _ _ _ _)))
  · rw [sub_sub_sub_cancel_left,← smul_sub, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    apply unit_average_le
    intro i j
    rw [← Matrix.sub_mul]
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose,norm_sub_rev]
    have hd := cut_tail hj hc hU hr (R+1) 1 _ (hV i j) _ hp
    refine (mul_le_of_le_one_right (norm_nonneg _) (unitBlock_le _ _ _ _ _ _)).trans
      (hd.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (unitBlock_le _ _ _ _ _ _))
      (by unfold tailWeight; positivity)

variable (t z Δ : ℝ)
theorem oneSide_xxz (r : Bool) (l d k R : ℕ) :
    let C := controlSize t z Δ d
    let X := oneSide r l d k (freeExponent t z Δ (l+d+k))
    ‖X‖ ≤ shiftCost C d ∧ ‖X - oneSide r l d k (inside t z Δ r l d k R)‖ ≤ shiftError C d R := by
  have h : 4 * ((meeting (offset r l k) d).card:ℝ) * size t z Δ ≤ controlSize t z Δ d := by
    simp [meeting_card, controlSize]
  simp only [freeExponent, sum_term]
  exact oneSide_bonds (size_nonneg t z Δ) h (fun i _ => term_norm t z Δ _ 0 i)
    (fun _ hi _ hj => term_commute t z Δ 0 hi hj) r (unit_mem t z Δ r l d k) R

theorem truncated_away (r : Bool) (l d k R : ℕ) {p : ℕ}
    (hp : p+R+1 < offset r l k ∨ offset r l k+d+R < p) :
    Away (oneSide r l d k (inside t z Δ r l d k R)) p := by
  intro a e
  unfold oneSide
  refine (Commute.one_left _).sub_left (Commute.smul_left ?_ _)
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_left _ _ _ fun j _ => ?_
  have ha := (inside_away t z Δ r l d k R hp a e).smul_left (2:ℝ)
  have hv := unitBlock_away r l d k i j (p:=p) (by omega)
  exact (((ha.neg_left.smul_left (2:ℝ)⁻¹).exp_left.mul_left (hv a e)).mul_left
    (ha.smul_left (2:ℝ)⁻¹).exp_left).mul_left (away_adjoint hv a e)

#print axioms oneSide_bonds
#print axioms oneSide_xxz
#print axioms truncated_away

end XXZ.AnnalsGibbs.Gibbs.Bond
end
