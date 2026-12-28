import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

/-! A normalized transfer operator on the balanced states with two
boundary vectors. We take the rank-one power approximation as input.
The uniform bound on the reciprocal partition factors is derived. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Transfer (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] where
  T : E →L[ℂ] E
  P : E →L[ℂ] E
  left : E →L[ℂ] ℂ
  right : E

def factor (F : Transfer E) (n : ℕ) := F.left ((F.T^n) F.right)
def amplitude (F : Transfer E) := F.left (F.P F.right)

def rankOne (A : E →L[ℂ] E) : Prop :=
  ∃ (v : E) (u : E →L[ℂ] ℂ), ∀ x, A x = u x • v

/-- Multiplication by the Perron root has already been removed from T. -/
structure Approximation (F : Transfer E) (C γ : ℝ) : Prop where
  pos : 0 < γ
  rank : rankOne F.P
  gap : ∀ n : ℕ, ‖F.T^n - F.P‖ ≤ C * Real.exp (-γ*n)
  leading : amplitude F ≠ 0

/-- Bounds needed below. They may be uniform in parameters if supplied
uniformly. At a single parameter they follow from Approximation. -/
structure Estimates (F : Transfer E) (C γ : ℝ) : Prop extends Approximation F C γ where
  one : 1 ≤ C
  left : ‖F.left‖ ≤ C
  right : ‖F.right‖ ≤ C
  projection : ‖F.P‖ ≤ C
  powers : ∀ n : ℕ, ‖F.T^n‖ ≤ C
  normal : ∀ n : ℕ, ‖(factor F n)⁻¹‖ ≤ C
  limit : ‖(amplitude F)⁻¹‖ ≤ C

variable {F : Transfer E}

theorem rank_cancel {A : E →L[ℂ] E} (h : rankOne A)
    (a b : E →L[ℂ] ℂ) (x y : E) :
    a (A x) * b (A y) = a (A y) * b (A x) := by
  obtain ⟨v,u,hu⟩ := h
  simp only [hu,map_smul,smul_eq_mul]
  ring

theorem exp_limit (hγ : 0 < γ) (C : ℝ) :
    Tendsto (fun m : ℕ => C * Real.exp (-γ*m)) atTop (𝓝 0) := by
  have he := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-γ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hγ))
  simpa only [mul_comm (-γ), Real.exp_nat_mul, mul_zero] using he.const_mul C

theorem power_limit (h : Approximation F C γ) :
    Tendsto (fun n : ℕ => F.T^n) atTop (𝓝 F.P) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ => norm_nonneg _) h.gap (exp_limit h.pos C)

theorem factor_limit (h : Approximation F C γ) :
    Tendsto (factor F) atTop (𝓝 (amplitude F)) := by
  have hc : Continuous (fun A : E →L[ℂ] E => A F.right) :=
    continuous_id.clm_apply continuous_const
  exact (F.left.continuous.comp hc).continuousAt.tendsto.comp (power_limit h)

theorem estimate {L : ℝ} (h : Approximation F C γ) :
    ∃ B : ℝ, L ≤ B ∧ Estimates F B γ := by
  obtain ⟨M,hM⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ (power_limit h))
  obtain ⟨D,hD⟩ := isBounded_iff_forall_norm_le.mp
    (Metric.isBounded_range_of_tendsto _ ((factor_limit h).inv₀ h.leading))
  let B := max (max (max (max L M) (max D C)) (max ‖F.left‖ ‖F.right‖))
    (max (max 1 ‖F.P‖) ‖(amplitude F)⁻¹‖)
  have hb : L ≤ B ∧ M ≤ B ∧ D ≤ B ∧ C ≤ B ∧ ‖F.left‖ ≤ B ∧ ‖F.right‖ ≤ B ∧
       1 ≤ B ∧ ‖F.P‖ ≤ B ∧ ‖(amplitude F)⁻¹‖ ≤ B := by
    simp [B,le_max_iff]
  obtain ⟨hl,hm,hd,hc,ha,hr,h1,hp,hv⟩ := hb
  exact ⟨B,hl,⟨⟨h.pos,h.rank,fun n => (h.gap n).trans
    (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le),h.leading⟩,h1,ha,hr,hp,
    fun n => (hM _ (Set.mem_range_self n)).trans hm,
    fun n => (hD _ (Set.mem_range_self n)).trans hd,hv⟩⟩

theorem Estimates.nonneg (h : Estimates F C γ) : 0 ≤ C := zero_le_one.trans h.one

theorem Estimates.gap_le (h : Estimates F C γ) (hm : m ≤ n) :
    ‖F.T^n - F.P‖ ≤ C * Real.exp (-γ*m) := by
  exact (h.gap n).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hm) (neg_nonpos.mpr h.pos.le))) h.nonneg)

theorem Estimates.factor_bound (h : Estimates F C γ) (n : ℕ) :
    ‖factor F n‖ ≤ C^3 := by
  have hc := h.nonneg
  refine (F.left.le_opNorm _).trans ?_
  rw [show C^3=C*(C*C) by ring]
  exact mul_le_mul h.left (((F.T^n).le_opNorm _).trans
    (mul_le_mul (h.powers n) h.right (norm_nonneg _) hc)) (norm_nonneg _) hc

theorem Estimates.factor_error (h : Estimates F C γ) (hm : m ≤ n) :
    ‖factor F n - amplitude F‖ ≤ C^3 * Real.exp (-γ*m) := by
  have hc := h.nonneg
  rw [factor,amplitude,←map_sub,←sub_apply]
  refine (F.left.le_opNorm _).trans ?_
  rw [show C^3 * Real.exp (-γ*m) = C * (C * Real.exp (-γ*m) * C) by ring]
  exact mul_le_mul h.left (((F.T^n - F.P).le_opNorm _).trans
    (mul_le_mul (h.gap_le hm) h.right (norm_nonneg _) (by positivity))) (norm_nonneg _) hc

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.rank_cancel
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.exp_limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.power_limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.factor_limit
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.estimate
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Estimates.nonneg
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Estimates.gap_le
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Estimates.factor_bound
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Estimates.factor_error
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
