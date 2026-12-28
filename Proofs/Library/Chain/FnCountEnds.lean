import FnEndHead
import FnEndTail
import InsRankLocal

/-! At either free end of a block, p exterior sites contribute p−1
transfer steps for p positive. At p=0 they give the fixed functional
readBase or the fixed vector atom. The block estimate uses d+1 links,
so one power of t is restored before estimating the d-site factor.
The composition bounds are ContinuousLinearMap.opNorm_comp_le and
ContinuousLinearMap.le_opNorm in mathlib4 v4.36.0 (Apache-2.0). -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Insertion.Ends
open Filter Product Gibbs.Centered.Cluster
open scoped Classical Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 1150000

def left (Δ : ℝ) (t : Params → ℂ) (w : Params) (p : ℕ) {d : ℕ} (X : Physical d) :
    H →L[ℂ] ℂ :=
  ((t w)⁻¹ ^ (p+d)) • ((frontMap Δ w p).comp (inserted Δ w (data (decide (p=0)) false d) X))

def right (Δ : ℝ) (t : Params → ℂ) (w : Params) (q : ℕ) {d : ℕ} (X : Physical d) : H :=
  ((t w)⁻¹ ^ (d+q)) • (inserted Δ w (data false (decide (q=0)) d) X (tailVec Δ w q))

variable {b Δ z : ℝ} {t : Params → ℂ} {P : Params → H →L[ℂ] H}
  {C γ B : ℝ} {w : Params}

private theorem exterior (h : Estimates (transfer Δ t P w) C γ)
    (hi : ‖(t w)⁻¹‖ ≤ B) (p : ℕ) :
    let A := 1 + ‖readBase‖ + ‖atom‖ + B * (C*C)
    ‖(t w)⁻¹‖^p * ‖frontMap Δ w p‖ ≤ A ∧
      ‖(t w)⁻¹‖^p * ‖tailVec Δ w p‖ ≤ A := by
  intro A
  have hc := h.nonneg
  have hb := (norm_nonneg _).trans hi
  cases p with
  | zero =>
    simp only [pow_zero,one_mul,frontMap,tailVec,ite_true]
    have h0 : 0 ≤ B * (C*C) := by positivity
    unfold A
    constructor <;> linarith [norm_nonneg readBase,norm_nonneg atom]
  | succ p =>
    have hp : ‖(t w)⁻¹‖^p * ‖pairStep Δ w ^ p‖ ≤ C := by
      simpa only [transfer,smul_pow,norm_smul,norm_pow] using h.powers p
    have hl : ‖pairLeft w‖ ≤ C := h.left
    have hr : ‖rightEnd‖ ≤ C := h.right
    have ha : B * (C*C) ≤ A := le_add_of_nonneg_left (by positivity)
    simp only [frontMap,tailVec,Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,pow_succ']
    constructor
    · refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
        (by positivity)).trans ?_
      rw [mul_assoc,mul_left_comm (‖(t w)⁻¹‖^p)]
      exact (mul_le_mul hi (mul_le_mul hl hp (by positivity) hc) (by positivity) hb).trans ha
    · refine (mul_le_mul_of_nonneg_left ((pairStep Δ w ^ p).le_opNorm _)
        (by positivity)).trans ?_
      rw [mul_assoc,← mul_assoc (‖(t w)⁻¹‖^p)]
      exact (mul_le_mul hi (mul_le_mul hp hr (norm_nonneg _) hc) (by positivity) hb).trans ha

theorem end_bounds (h : AnalyticBranch (pairStep Δ) (b,z) (lambda b Δ z)
    (leftEnd b z) rightEnd t P) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ w in 𝓝 ((b:ℂ),(z:ℂ)), ∀ (p d : ℕ) (X : Physical d),
      ‖left Δ t w p X‖ ≤ K^(d+1) * ‖X‖ ∧
      ‖right Δ t w p X‖ ≤ K^(d+1) * ‖X‖ := by
  obtain ⟨C,γ,hC,_,hs⟩ := branch_estimates h
  obtain ⟨D,hD,hd⟩ := block_bound h
  let v : Params := (b,z)
  let B := ‖(t v)⁻¹‖ + 1
  let R := ‖t v‖ + 1
  let A := 1 + ‖readBase‖ + ‖atom‖ + B * (C*C)
  have hc := zero_le_one.trans hC
  have hb : 0 ≤ B := by unfold B; positivity
  have hr : 1 ≤ R := le_add_of_nonneg_left (norm_nonneg _)
  have ha : 1 ≤ A :=
    ((le_add_of_nonneg_right (norm_nonneg readBase)).trans
      (le_add_of_nonneg_right (norm_nonneg atom))).trans (le_add_of_nonneg_right (by positivity))
  have hx : 1 ≤ A*R := one_le_mul_of_one_le_of_one_le ha hr
  have hi : ContinuousAt (fun w => ‖(t w)⁻¹‖) v :=
    (h.root.continuousAt.inv₀ h.near.self_of_nhds.1).norm
  have ht : ContinuousAt (fun w => ‖t w‖) v := h.root.continuousAt.norm
  refine ⟨A*R*(D+1),one_le_mul_of_one_le_of_one_le hx (le_add_of_nonneg_left hD),?_⟩
  filter_upwards [hs,hd,h.near,hi.eventually (gt_mem_nhds (lt_add_one _)),
    ht.eventually (gt_mem_nhds (lt_add_one _))] with w hw hu hn hi' ht' p d X
  obtain ⟨hf,hq⟩ := exterior hw.1 (show ‖(t w)⁻¹‖ ≤ B from hi'.le) p
  have hX (U : Data d) :
      ‖(t w)⁻¹‖^d * ‖inserted Δ w U X‖ ≤ R * (D^(d+1)*‖X‖) := by
    have hy := hu d U X
    rw [block,norm_smul,norm_pow] at hy
    refine le_trans (le_of_eq ?_) (mul_le_mul (show ‖t w‖ ≤ R from ht'.le) hy
      (by positivity) (by positivity))
    rw [pow_succ',← mul_assoc,← mul_assoc,← norm_mul,mul_inv_cancel₀ hn.1,norm_one,one_mul]
  have hk : A * (R * (D^(d+1)*‖X‖)) ≤ (A*R*(D+1))^(d+1) * ‖X‖ := by
    have hy : A*R ≤ (A*R)^(d+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ hx (show 1 ≤ d+1 by omega)
    rw [← mul_assoc,← mul_assoc,mul_pow (A*R)]
    gcongr
    exact le_add_of_nonneg_right zero_le_one
  constructor
  · rw [left,norm_smul,norm_pow,pow_add]
    refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (by positivity)).trans ?_
    rw [mul_mul_mul_comm]
    exact (mul_le_mul hf (hX _) (by positivity) (zero_le_one.trans ha)).trans hk
  · rw [right,norm_smul,norm_pow,pow_add]
    refine (mul_le_mul_of_nonneg_left ((inserted Δ w _ X).le_opNorm _)
      (by positivity)).trans ?_
    rw [mul_mul_mul_comm,mul_comm]
    exact (mul_le_mul hq (hX _) (by positivity) (zero_le_one.trans ha)).trans hk

#print axioms exterior
#print axioms end_bounds
end XXZ.AnnalsGibbs.Original.Insertion.Ends
end
