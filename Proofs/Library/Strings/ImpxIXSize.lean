import StringsIX.SpinImpPositive
import StringsIX.ImpxIXFree
import StringsIX.ImpxIXBoundary

/-! Exponential growth in the length on the complex thermal unit disk.
The reference at zero thermal parameter accounts for the real field
exactly. In particular the estimate of the numerator uses only the
local norm of the perturbation and allows complex rapidities. -/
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

variable {W : Q.Weights} {R m : ℕ} {Δ : ℝ} {u y : ℂ}

def linearCost (Δ : ℝ) := |Δ| + Gibbs.Bond.size 1 0 Δ + pairBound 1 Δ

theorem ordinary_norm (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hR : 2 ≤ R) :
    ‖ordinaryJ (R:=R) W‖ ≤ linearCost Δ * R := by
  have hr : (1:ℝ) ≤ R := by exact_mod_cast (show 1 ≤ R by omega)
  rw [ring_eq hW hw hΔ hR,reference,linearCost,add_mul,add_mul]
  refine (norm_add_le ..).trans (add_le_add ?_
    ((pair_norm ..).trans (le_mul_of_one_le_right (pairBound_nonneg ..) hr)))
  refine (norm_add_le ..).trans (add_le_add ?_ (free_norm ..))
  rw [norm_smul,norm_one,mul_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_natCast,mul_comm]

theorem extra_norm (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hy : Good W (m+1) y) (hR : 2 ≤ R) :
    ‖J (R:=R) (d:=m+1) W y‖ ≤ linearCost Δ * R + ‖perturbation (d:=m+1) W y‖ := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  let K := extend (Fin (m+1)) (ordinaryJ (R:=n+2) W)
  have h := norm_add_le (J (d:=m+1) (R:=n+2) W y - K) K
  rw [sub_add_cancel] at h
  unfold K at h
  rw [norm_difference hW hw hy,norm_extend,add_comm ‖perturbation (d:=m+1) W y‖] at h
  exact h.trans (add_le_add (ordinary_norm hW hw hΔ hR) le_rfl)

/-- The proof of Bond.exp_operator_bound applies on the additional
spin tensor factor as well. -/
theorem time_norm {I : Type} [Fintype I] [Nonempty I] [DecidableEq I] {A : Square I ℂ}
    {c : ℝ} (ha : ‖A‖ ≤ c) (hu : ‖u‖ ≤ 1) :
    ‖evolution A u‖ ≤ Real.exp c := by
  have he (K : Square I ℂ) : ‖NormedSpace.exp K‖ ≤ Real.exp ‖K‖ := by
    rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum ℝ,NormedSpace.exp_eq_tsum ℝ]
    have h := NormedSpace.norm_expSeries_summable' (𝕂:=ℝ) K
    refine (norm_tsum_le_tsum_norm h).trans (h.tsum_le_tsum ?_
      (NormedSpace.expSeries_summable' (𝕂:=ℝ) ‖K‖))
    intro j
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (norm_pow_le K j) (by positivity)
  rw [evolution]
  refine (he _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans ha

theorem ordinary_trace_bound (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hR : 2 ≤ R) (A : Product.Physical R) :
    ‖Matrix.trace (Matrix.diagonal (ordinaryWeights R (spinWeight z)) * A)‖ ≤
      (Cumulant.spinSum z)^R * ‖A‖ := by
  have h := mean_eq 0 z 0 A
  have he : partitionC (reference 0 R) (ordinaryWeights R (spinWeight z)) 0 =
      D W z R 0 := by
    rw [D,←basic_weights,partitionC,partitionC,at_time_zero,at_time_zero]
  rw [periodic,Complex.ofReal_zero,at_time_zero,Matrix.mul_one,he,D_zero hW hw z (by omega)] at h
  have hu : ‖Centered.mean (freeExponent 0 z 0 R) A‖ ≤ ‖A‖ := norm_state_trace (free_self ..) _
  rw [← h,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Cumulant.spinSum_pos _),div_le_iff₀ (pow_pos (Cumulant.spinSum_pos _) _),mul_comm ‖A‖] at hu
  exact hu

theorem D_bound (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R, 2 ≤ R → ∀ u : ℂ, ‖u‖ ≤ 1 → ‖D W z R u‖ ≤ M^R := by
  let Δ := (W.c W.η).re
  have hΔ : W.c W.η = Δ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  let M := Cumulant.spinSum z * Real.exp (linearCost Δ)
  refine ⟨max 1 M,le_max_left ..,fun R hR u hu => ?_⟩
  rw [D,←basic_weights,partitionC]
  have hs := Cumulant.spinSum_pos z
  refine (ordinary_trace_bound hW hw z hR _).trans ?_
  refine (mul_le_mul_of_nonneg_left (time_norm (ordinary_norm hW hw hΔ hR) hu)
    (pow_nonneg hs.le R)).trans ?_
  rw [mul_comm (linearCost Δ),Real.exp_nat_mul,←mul_pow]
  exact pow_le_pow_left₀ (by positivity) (le_max_right ..) _

def N (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) (R : ℕ) :=
  partitionC (J W y) (gibbs (jointField R m z))

def growth (W : Q.Weights) (z : ℝ) :=
  max 1 (Cumulant.spinSum z * Real.exp (linearCost (W.c W.η).re))

theorem N_control (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hy : Good W (m+1) y)
    (hR : 2 ≤ R) (hu : ‖u‖ ≤ 1) :
    ‖N W z m y R u‖ ≤ (costWeight (columnWeight z m) *
      Real.exp ‖perturbation (d:=m+1) W y‖) * growth W z ^ R := by
  let Δ := (W.c W.η).re
  have hΔ : W.c W.η = Δ := (Complex.conj_eq_iff_re.mp (real_delta W)).symm
  let v := columnWeight z m
  let A := evolution (J (R:=R) (d:=m+1) W y) u
  have he := trace_out v (ordinaryWeights R (spinWeight z)) 1 A
  rw [extend_one,Matrix.one_mul,Matrix.mul_one] at he
  rw [N,←extra_weights,partitionC]
  refine (congrArg norm he).le.trans ((ordinary_trace_bound hW hw z hR _).trans ?_)
  have hs := Cumulant.spinSum_pos z
  have ht : ‖A‖ ≤ Real.exp (linearCost Δ*R + ‖perturbation (d:=m+1) W y‖) :=
    time_norm (extra_norm hW hw hΔ hy hR) hu
  have hv : 0 ≤ costWeight v := by unfold costWeight; positivity
  refine (mul_le_mul_of_nonneg_left ((partial_bound v A).trans
    (mul_le_mul_of_nonneg_left ht hv)) (pow_nonneg hs.le R)).trans ?_
  rw [Real.exp_add,mul_comm (linearCost Δ),Real.exp_nat_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity : 0 ≤ Cumulant.spinSum z * Real.exp (linearCost Δ))
      (le_max_right 1 _) R) (mul_nonneg hv (Real.exp_pos _).le))
  rw [mul_pow]
  unfold v
  exact le_of_eq (by ring)

theorem N_bound (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hy : Good W (m+1) y) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ R, 2 ≤ R → ∀ u : ℂ, ‖u‖ ≤ 1 → ‖N W z m y R u‖ ≤ M^R := by
  let B := max 1 (costWeight (columnWeight z m) * Real.exp ‖perturbation (d:=m+1) W y‖)
  have hb : 1 ≤ B := le_max_left ..
  have hg : 1 ≤ growth W z := le_max_left ..
  refine ⟨B * growth W z,one_le_mul_of_one_le_of_one_le hb hg,fun R hR u hu => ?_⟩
  refine (N_control hW hw z hy hR hu).trans ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ((le_max_right 1 _).trans ?_) (by positivity)
  simpa only [pow_one] using pow_le_pow_right₀ hb (show 1 ≤ R by omega)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.N_control
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.time_norm
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.D_bound
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.N_bound
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
