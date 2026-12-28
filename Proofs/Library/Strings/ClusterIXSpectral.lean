import StringsIX.ClusterIXRank
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

/-! Uniform estimates for a continuous family of reduced operators on
a compact parameter space. An element of the spectrum of a continuous
family belongs to the spectrum at some parameter. Gelfand's formula
in the algebra of continuous maps then yields one exponential bound
for all the parameters at once. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
open Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n d e m p q k : ℕ} {C D γ : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
open scoped NNReal ENNReal

variable {ι : Type*} [TopologicalSpace ι]
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

theorem spectrum_point (f : C(ι,A)) {z : ℂ} (hz : z ∈ spectrum ℂ f) :
    ∃ t, z ∈ spectrum ℂ (f t) := by
  simp only [spectrum.mem_iff,ContinuousMap.isUnit_iff_forall_isUnit,not_forall,
    ContinuousMap.sub_apply,Algebra.algebraMap_eq_smul_one,ContinuousMap.smul_apply,
    ContinuousMap.one_apply] at hz ⊢
  exact hz

theorem uniform_radius [CompactSpace ι] [Nonempty ι] [Nontrivial A]
    (f : C(ι,A)) (h : ∀ t, ∀ z ∈ spectrum ℂ (f t), ‖z‖ < 1) :
    gelfandRadius f < 1 := by
  have he : spectralRadius ℂ f < ((1:ℝ≥0):ℝ≥0∞) := by
    refine spectrum.spectralRadius_lt_of_forall_lt f ?_
    intro z hz
    obtain ⟨t,ht⟩ := spectrum_point f hz
    exact_mod_cast h t z ht
  rw [spectrum.spectralRadius_eq_gelfandRadius,ENNReal.coe_one,
    ←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at he
  exact he

theorem uniform_power [CompactSpace ι] [Nonempty ι] [Nontrivial A]
    (f : C(ι,A)) (h : ∀ t, ∀ z ∈ spectrum ℂ (f t), ‖z‖ < 1) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧
      ∀ t, ∀ n : ℕ, ‖(f t)^n‖ ≤ M * Real.exp (-γ*n) := by
  obtain ⟨u,hu,hu'⟩ := exists_between (uniform_radius f h)
  have hp := (gelfandRadius_nonneg f).trans_lt hu
  obtain ⟨M,hM,hm⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt f hu
  refine ⟨M,-Real.log u,hM,neg_pos.mpr (Real.log_neg hp hu'),fun t n => ?_⟩
  have ht := ((f^n).norm_coe_le_norm t).trans (hm n)
  rw [neg_neg,mul_comm (Real.log u),Real.exp_nat_mul,Real.exp_log hp]
  simpa only [ContinuousMap.pow_apply] using ht

/-- The complementary operator is F.T - F.P. The gap is a strict
pointwise spectral condition on that operator. -/
structure Gap (F : Transfer E) : Prop where
  rank : rankOne F.P
  idempotent : F.P * F.P = F.P
  left : F.P * F.T = F.P
  right : F.T * F.P = F.P
  nonzero : amplitude F ≠ 0
  spectrum_lt : ∀ z ∈ spectrum ℂ (F.T - F.P), ‖z‖ < 1

theorem Gap.left_power {F : Transfer E} (h : Gap F) (n : ℕ) :
    F.T^n * F.P = F.P := by
  induction n with
  | zero => rw [pow_zero,one_mul]
  | succ n ih => rw [pow_succ,mul_assoc,h.right,ih]

theorem Gap.reduced_power {F : Transfer E} (h : Gap F) {n : ℕ} (hn : 0 < n) :
    (F.T - F.P)^n = F.T^n - F.P := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases n.eq_zero_or_pos with rfl|hp
    · simp
    rw [pow_succ,ih hp,sub_mul,mul_sub,mul_sub,h.left,h.idempotent,h.left_power,
      sub_self,sub_zero,←pow_succ]

/-- Continuity is used only on the real compact set. -/
structure Family (V : ι → Transfer E) : Prop where
  transfer : Continuous fun t => (V t).T
  projection : Continuous fun t => (V t).P
  left : Continuous fun t => (V t).left
  right : Continuous fun t => (V t).right
  gap : ∀ t, Gap (V t)

variable [CompleteSpace E] [Nontrivial E] [CompactSpace ι] [Nonempty ι]

theorem Family.approximation {V : ι → Transfer E} (h : Family V) :
    ∃ M γ : ℝ, 0 < M ∧ 0 < γ ∧ ∀ t, Approximation (V t) M γ := by
  let f : C(ι,E →L[ℂ] E) := ⟨_,h.transfer.sub h.projection⟩
  let G : C(ι,E →L[ℂ] E) := ⟨fun t => 1 - (V t).P, continuous_const.sub h.projection⟩
  obtain ⟨M,γ,hM,hg,hu⟩ := uniform_power f (fun t => (h.gap t).spectrum_lt)
  refine ⟨max M ‖G‖,γ,hM.trans_le (le_max_left _ _),hg,fun t =>
    ⟨hg,(h.gap t).rank,?_,(h.gap t).nonzero⟩⟩
  intro n
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [pow_zero,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    exact (G.norm_coe_le_norm t).trans (le_max_right _ _)
  rw [← (h.gap t).reduced_power hn]
  exact (hu t n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)

#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.spectrum_point
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.uniform_radius
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.uniform_power
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Gap.left_power
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Gap.reduced_power
#print axioms XXZ.AnnalsGibbs.Gibbs.Centered.Cluster.Family.approximation
end XXZ.AnnalsGibbs.Gibbs.Centered.Cluster
end
