import StringsIX.SpinImpSource
import StringsIX.RatDifferentExtension
import StringsIX.LocalUniform
import StringsIX.ImpxIXFree

/-! Compare both physical traces to the same open-chain trace.
Division is now legitimate also in the limit, by the uniform lower
bound for the change from free ends to the periodic bond. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {R m d : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

theorem weighted_ratio (b z Δ : ℝ) (H : JointOp d) (v : Fin d → ℂ) (R : ℕ) :
    weighted b z Δ H v R b =
      partitionC (H R) (allWeights R v (spinWeight z)) b / freeTrace b z Δ R := by
  change Centered.mean (freeExponent b z Δ R)
    (partialTrace v (sandwich (base d Δ R) (H R) 1 b)) = _
  rw [← mean_eq]
  have he : sandwich (base d Δ R) (H R) 1 b = correction (reference Δ R) (H R) b := by
    rw [sandwich,Matrix.mul_one,smul_neg,correction,evolution,evolution,neg_smul]
    rfl
  rw [he]
  exact (partial_ratio (reference Δ R) (H R) v (ordinaryWeights R (spinWeight z)) b).symm

theorem ordinary_ratio (W : Q.Weights) (b z Δ : ℝ) (R : ℕ) :
    weighted b z Δ (ordinary W 1) (fun _ => 1) R b = relativeTrace W b z Δ R := by
  rw [weighted_ratio,relativeTrace]
  congr 1
  let A := evolution (ordinaryJ (R:=R) W) b
  let u := ordinaryWeights R (spinWeight z)
  change Matrix.trace (Matrix.diagonal (allWeights R (fun _ : Fin 1 => (1:ℂ)) (spinWeight z)) *
    evolution (extend (Fin 1) (ordinaryJ W)) b) =
    Matrix.trace (Matrix.diagonal u * A)
  rw [extend_time]
  simp [u,A,Matrix.trace,Matrix.diagonal_mul,Fintype.sum_prod_type,allWeights,ordinaryWeights,
    extend,Matrix.blockDiagonal_apply]

theorem physical_ratio (W : Q.Weights) (b z Δ : ℝ) (R m : ℕ) (y : ℂ) :
    Chain.ratio (model W) z R (m+1) y b =
    weighted b z Δ (extra W (m+1) y) (columnWeight z m) R b / relativeTrace W b z Δ R := by
  change Chain.partition (J W y) (jointField R m z) b /
      Chain.partition (ordinaryJ W) (Grid.field R z) b = _
  rw [physical_partition _ _ (commute_extra W z R m y),
    physical_partition _ _ (commute_basic W z R),←extra_weights,←basic_weights,
    weighted_ratio,relativeTrace,div_div_div_cancel_right₀ (freeTrace_ne b z Δ R)]
  rfl

theorem relative_limit (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hc : EndLimits (freeExponent b z Δ)) :
    ∃ a : ℂ, a ≠ 0 ∧ Tendsto (relativeTrace W b z Δ) atTop (𝓝 a) := by
  obtain ⟨a,h⟩ := (ordinary_insertion (d:=1) hW hw hΔ).converges hc (fun _ => 1) b
  have hh : Tendsto (relativeTrace W b z Δ) atTop (𝓝 a) :=
    h.congr fun n => ordinary_ratio W b z Δ n
  refine ⟨a, norm_pos_iff.mp ((lower_pos b z Δ).trans_le ?_),hh⟩
  exact ge_of_tendsto hh.norm ((eventually_ge_atTop 2).mono fun _ hR =>
    relativeTrace_lower hW hw hΔ b z hR)

def Z (W : Q.Weights) (z b : ℝ) (d : ℕ) (y : ℂ) : ℂ :=
  if d = 0 then 0 else limUnder atTop (fun R => Chain.ratio (model W) z R d y b)

theorem Z_zero (W : Q.Weights) (z b : ℝ) (y : ℂ) : Z W z b 0 y = 0 := ite_eq_left rfl

theorem Z_limit_of_ends (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hc : EndLimits (freeExponent b z Δ)) (hy : Good W (m+1) y) :
    Tendsto (fun R => Chain.ratio (model W) z R (m+1) y b) atTop (𝓝 (Z W z b (m+1) y)) := by
  obtain ⟨a,ha,ht⟩ := relative_limit hW hw hΔ hc
  obtain ⟨q,hq⟩ := (extra_insertion hW hw hΔ hy le_rfl).converges hc (columnWeight z m) b
  have h : Tendsto (fun R => Chain.ratio (model W) z R (m+1) y b) atTop (𝓝 (q/a)) :=
    (hq.div ht ha).congr fun R => (physical_ratio W b z Δ R m y).symm
  rw [Z,ite_eq_right (Nat.succ_ne_zero _),h.limUnder_eq]
  exact h

theorem Z_limit (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re)) (hy : Good W (m+1) y) :
    Tendsto (fun R => Chain.ratio (model W) z R (m+1) y b) atTop (𝓝 (Z W z b (m+1) y)) :=
  Z_limit_of_ends hW hw (Complex.conj_eq_iff_re.mp (real_delta W)).symm (end_limits hc) hy

theorem bounded_ratio (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (b z : ℝ) {K : Set ℂ}
    (hk : IsCompact K) (hg : ∀ y ∈ K, Good W (m+1) y) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ R, 2 ≤ R → ∀ y ∈ K, ‖Chain.ratio (model W) z R (m+1) y b‖ ≤ B := by
  obtain ⟨C,hC,h⟩ := compact_bound hW hw hk hg
  refine ⟨cost Δ (C+pairBound 1 Δ) ‖(b:ℂ)‖ (columnWeight z m) / lower b z Δ,
    div_nonneg (cost_nonneg ..) (lower_pos ..).le,fun R hR y hy => ?_⟩
  have hv := h 0 y hy
  rw [norm_difference hW hw (hg y hy)] at hv
  rw [physical_ratio W b z Δ,norm_div]
  exact div_le_div₀ (cost_nonneg ..) ((extra_insertion hW hw hΔ (hg y hy) hv).weighted_le
    (u:=b) b z (columnWeight z m) hR le_rfl) (lower_pos ..)
    (relativeTrace_lower hW hw hΔ b z hR)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.physical_ratio
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.relative_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Z_limit
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.bounded_ratio
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end

/-! §6.3. The open set of regular rapidities can be taken in full.
There is no assumption on the infinite-volume impurity trace, its
spectral limit or its holomorphy in the rapidity. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Complex Finset Matrix
open Filter hiding join
open Gibbs Gibbs.Bond Product XXZ.StringsIX.Resonance.Model
open Centered Centered.Cluster Step61.Site.Fusion.Spin.Pass
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000

variable {m : ℕ} {W : Q.Weights} {b z : ℝ} {y : ℂ}

theorem regular_open (W : Q.Weights) (d : ℕ) : IsOpen {a | Good W d a} :=
  isOpen_iff_mem_nhds.mpr fun _ h => Good.eventually h

theorem spectral_of_ends (hW : Physical W) (hw : W.s W.η ≠ 0)
    {Δ : ℝ} (hΔ : W.c W.η = Δ) (hc : EndLimits (freeExponent b z Δ)) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a b)
      (Z W z b (m+1)) atTop {a | Good W (m+1) a} ∧
    AnalyticOnNhd ℂ (Z W z b (m+1)) {a | Good W (m+1) a} := by
  let U := {a | Good W (m+1) a}
  have ho : IsOpen U := regular_open _ _
  let F := fun R a => if 2 ≤ R then Chain.ratio (model W) z R (m+1) a b else 0
  have ha (R : ℕ) : DifferentiableOn ℂ (F R) U := by
    by_cases h : 2 ≤ R
    · simp only [F,ite_eq_left h]
      obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' h
      exact fun a ha => (finite_value hW hw ha L z b).differentiableAt.differentiableWithinAt
    simp only [F,ite_eq_right h]
    exact differentiableOn_const _
  have hb (a : ℂ) (ha : a ∈ U) : ∃ B : ℝ, ∀ᶠ y in 𝓝 a, ∀ R, ‖F R y‖ ≤ B := by
    obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds ha)
    obtain ⟨B,hB,h⟩ := bounded_ratio (m:=m) hW hw hΔ b z (isCompact_closedBall a r)
      (fun _ ht => hs ht)
    refine ⟨B,?_⟩
    filter_upwards [Metric.closedBall_mem_nhds a hr] with y hy R
    unfold F
    split
    · exact h R (by assumption) y hy
    rwa [norm_zero]
  have ht (a : ℂ) (ha : a ∈ U) : Tendsto (fun R => F R a) atTop (𝓝 (Z W z b (m+1) a)) := by
    refine (Z_limit_of_ends hW hw hΔ hc ha).congr' ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    exact (ite_eq_left hR).symm
  obtain ⟨hl,hd⟩ := XXZ.StringsIX.locally_of_pointwise ho ha hb ht
  refine ⟨hl.congr_inseparable ?_,fun _ h => hd.analyticAt (ho.mem_nhds h)⟩
  filter_upwards [eventually_ge_atTop 2] with R hR a _
  exact Inseparable.of_eq (ite_eq_left hR)

theorem spectral (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re)) (m : ℕ) :
    TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a b)
      (Z W z b (m+1)) atTop {a | Good W (m+1) a} ∧
    AnalyticOnNhd ℂ (Z W z b (m+1)) {a | Good W (m+1) a} :=
  spectral_of_ends hW hw (Complex.conj_eq_iff_re.mp (real_delta W)).symm (end_limits hc) m

theorem spectral_derivatives (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re)) (m k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun R => iteratedDeriv k (fun a => Chain.ratio (model W) z R (m+1) a b))
      (iteratedDeriv k (Z W z b (m+1))) atTop {a | Good W (m+1) a} := by
  apply derivative_convergence (regular_open W (m+1)) (spectral hW hw hc m).1
  filter_upwards [eventually_ge_atTop 2] with R hR
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hR
  exact fun a ha => (finite_value hW hw ha L z b).differentiableAt.differentiableWithinAt

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.spectral_of_ends
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.spectral
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.spectral_derivatives
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
