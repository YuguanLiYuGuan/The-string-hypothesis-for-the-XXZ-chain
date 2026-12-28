import AnnalsGibbs.TailBonds
import AnnalsGibbs.TailMatrix

/-! Uniform approximation of the centred insertion at a fixed interval. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Matrix Finset
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker
open Step61.Site.Fusion.Spin.Pass Product
set_option maxHeartbeats 1300000
variable {n l d k : ℕ} {B δ : ℝ}

theorem square_error {X Y : Physical n} (hx : ‖X‖ ≤ B) (hy : ‖Y‖ ≤ B)
    (he : ‖X-Y‖ ≤ δ) : ‖X * Xᴴ - Y * Yᴴ‖ ≤ 2 * B * δ := by
  have hb := (norm_nonneg _).trans hx
  have hd := (norm_nonneg _).trans he
  rw [show X * Xᴴ - Y * Yᴴ = (X-Y) * Xᴴ + Y * (X-Y)ᴴ by
    rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_)
  rw [Matrix.l2_opNorm_conjTranspose,Matrix.l2_opNorm_conjTranspose]
  exact (add_le_add (mul_le_mul he hx (norm_nonneg _) hd)
    (mul_le_mul hy he (norm_nonneg _) hb)).trans (by linarith)

theorem unit_average_le {F : Bits d → Bits d → Physical n} {c : ℝ}
    (hf : ∀ i j, ‖F i j‖ ≤ c) :
    ‖((2:ℂ)^d)⁻¹ • ∑ i, ∑ j, F i j‖ ≤ 2^d*c := by
  have h : ‖∑ i, ∑ j, F i j‖ ≤ ∑ _i : Bits d, ∑ _j : Bits d, c :=
    (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
      (sum_le_sum fun j _ => hf i j))
  rw [norm_smul,norm_inv,norm_pow,Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans ?_
  simp only [sum_const,card_univ, nsmul_eq_mul,show Fintype.card (Bits d) = 2^d by simp [Bits],
    Nat.cast_pow,Nat.cast_ofNat]
  rw [← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

def localSize (C : ℝ) := majorant C 1 (2:ℝ)⁻¹
def errorSize (C : ℝ) (d R : ℕ) :=
  2^d * (2 * localSize C * (tailWeight (R+1) 1 * localSize (2*C)))

theorem errorSize_zero (C : ℝ) (d : ℕ) :
    Tendsto (errorSize C d) atTop (𝓝 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num)
  unfold errorSize
  simpa only [tailWeight,Nat.add_sub_cancel,mul_zero,zero_mul] using
    (((h.const_mul 2).mul_const (localSize (2*C))).const_mul (2 * localSize C)).const_mul ((2:ℝ)^d)

variable {a b : Finset ℤ} {T : ℤ → Physical (l+d+k)} {C J : ℝ}
    (hJ : 0 ≤ J) (hC : 4*b.card*J ≤ C)
    (hT : ∀ i ∈ a, ‖T i‖ ≤ J)
    (hR : ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j))
    (r : Bool) (hmem : ∀ i j, unitBlock r l d k i j ∈ supported a b T 1)
include hJ hC hT hR hmem

theorem replacement_approx (R : ℕ) :
    let Z := replacement r l d k (cutAt a b T (R+1))
    ‖Z‖ ≤ 1 + 2^d*(localSize C * localSize C) ∧
    ‖replacement r l d k (∑ i ∈ a, T i) - Z‖ ≤ errorSize C d R := by
  let V := unitBlock r l d k
  have hp : (2:ℝ)⁻¹ ∈ Set.Icc (0:ℝ) (2:ℝ)⁻¹ := by constructor <;> norm_num
  have hx : ∀ i j, ‖conjugate (cutAt a b T (R+1)) (V i j) (2:ℝ)⁻¹‖ ≤ localSize C :=
    fun i j => (cut_estimate hJ hC hT hR (R+1) 1 _ (hmem i j) _ hp).trans
      (mul_le_of_le_one_left (Real.exp_pos _).le (unitBlock_le _ _ _ _ _ _))
  dsimp only [replacement]
  constructor
  · refine (norm_sub_le _ _).trans (add_le_add (by simp) (unit_average_le ?_))
    intro i j
    unfold insertTerm
    refine (norm_mul_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact mul_self_le_mul_self (norm_nonneg _) (hx i j)
  · rw [sub_sub_sub_cancel_left,← smul_sub, ← sum_sub_distrib]
    simp_rw [← sum_sub_distrib]
    apply unit_average_le
    intro i j
    have hk := uniform_conjugate (le_trans (by positivity) hC)
      (bond_commutator hJ hC hT hR) 1 _ (hmem i j) _ hp
    rw [one_mul] at hk
    have hd := cut_tail hJ hC hT hR (R+1) 1 _ (hmem i j) _ hp
    rw [norm_sub_rev]
    refine square_error (hk.trans (mul_le_of_le_one_left (Real.exp_pos _).le
      (unitBlock_le _ _ _ _ _ _))) (hx i j) (hd.trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (Real.exp_pos _).le (unitBlock_le _ _ _ _ _ _))
      (by unfold tailWeight; positivity)

#print axioms square_error
#print axioms unit_average_le
#print axioms errorSize_zero
#print axioms replacement_approx
end XXZ.AnnalsGibbs.Gibbs
end
