import StringsIX.ImpxIXTaylor
import StringsIX.ImpxIXCoupling
import StringsIX.ImpxIXBoundary
import StringsIX.SpinImpLocalLimit
import StringsIX.ImpxIXGenerator
import StringsIX.ThermoCut

/-! Free-chain reference in the convention of the spin insertion.
The shift b R Δ is retained in both traces until it cancels. The
periodic-to-free partition ratio is bounded away from zero uniformly. -/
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

variable {R : ℕ} {W : Q.Weights} {Δ : ℝ}

theorem scale_free (b z Δ : ℝ) (R : ℕ) :
    (b:ℂ) • reference Δ R + Grid.diag (Grid.field R z) =
      (((b*(R:ℝ)*Δ:ℝ):ℂ) • (1:Product.Physical R)) + freeExponent b z Δ R := by
  have hb := Gibbs.Bond.exponent_eq 1 0 0 0 b z Δ 0 false one_ne_zero R
  have ht := Gibbs.Bond.exponent_eq 1 0 0 0 1 0 Δ 0 false one_ne_zero R
  simp only [div_one,free_ends,neg_smul,one_smul,zero_smul,add_zero] at hb ht
  have hs (A : Product.Physical R) : (b:ℂ) • A = b • A := by
    ext i j
    simp [Complex.real_smul]
  rw [reference,Cumulant.charge_eq,ht,hb,smul_add,smul_smul,hs,smul_neg,
    Complex.ofReal_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc,add_assoc]

theorem commute_free (z Δ : ℝ) (R : ℕ) :
    Commute (reference Δ R) (Grid.diag (Grid.field R z)) := by
  rw [reference,Cumulant.charge_eq,centeredNumber,← totalSz_eq]
  exact ((Commute.one_left _).smul_left _).add_left
    ((totalSz_cutExponent 1 0 Δ R 0).symm.neg_right.smul_right z)

theorem weight_free (b z Δ : ℝ) (R : ℕ) :
    Matrix.diagonal (ordinaryWeights R (spinWeight z)) * evolution (reference Δ R) b =
      (Real.exp (b*R*Δ):ℂ) • NormedSpace.exp (freeExponent b z Δ R) := by
  rw [basic_weights,←gibbs_diag,evolution,
    ←Matrix.exp_add_of_commute _ _ ((commute_free z Δ R).symm.smul_right _),
    add_comm,scale_free,Cumulant.exp_scalar]

def freeTrace (b z Δ : ℝ) (R : ℕ) :=
  partitionC (reference Δ R) (ordinaryWeights R (spinWeight z)) b

theorem freeTrace_eq (b z Δ : ℝ) (R : ℕ) :
    freeTrace b z Δ R =
      (Real.exp (b*R*Δ):ℂ) * (Gibbs.partition (freeExponent b z Δ R):ℂ) := by
  rw [freeTrace,partitionC,weight_free,Matrix.trace_smul,smul_eq_mul,
    Cumulant.trace_real (free_self ..)]

theorem freeTrace_ne (b z Δ : ℝ) (R : ℕ) : freeTrace b z Δ R ≠ 0 := by
  rw [freeTrace_eq]
  exact mul_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos _).ne')
    (ofReal_ne_zero.mpr (partition_pos (free_self ..)).ne')

theorem mean_eq (b z Δ : ℝ) (A : Product.Physical R) :
    periodic (reference Δ R) (ordinaryWeights R (spinWeight z)) b A =
      Centered.mean (freeExponent b z Δ R) A := by
  have hf := freeTrace_eq b z Δ R
  unfold freeTrace at hf
  rw [periodic,weight_free,hf,smul_mul_assoc,
    Matrix.trace_smul,smul_eq_mul,mul_div_mul_left _ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    Centered.mean,state,Gibbs.normalized,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,div_eq_inv_mul,Gibbs.partition]

def relativeTrace (W : Q.Weights) (b z Δ : ℝ) (R : ℕ) :=
  partitionC (ordinaryJ W) (ordinaryWeights R (spinWeight z)) b / freeTrace b z Δ R

theorem relativeTrace_eq (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (b z : ℝ) (hR : 2 ≤ R) :
    relativeTrace W b z Δ R = ((Gibbs.partition (Cumulant.K z Δ R b) /
      Gibbs.partition (freeExponent b z Δ R) : ℝ) : ℂ) := by
  rw [relativeTrace,basic_weights,Cumulant.periodic_partition hW hw hΔ z b hR,freeTrace_eq,
    ofReal_mul,ofReal_div,mul_div_mul_left _ _ (ofReal_ne_zero.mpr (Real.exp_pos _).ne')]

def lower (b z Δ : ℝ) := Real.exp (-uniformCost (Gibbs.Bond.bound b z Δ 0 0))

theorem lower_pos (b z Δ : ℝ) : 0 < lower b z Δ := Real.exp_pos _

theorem relativeTrace_lower (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (b z : ℝ) (hR : 2 ≤ R) :
    lower b z Δ ≤ ‖relativeTrace W b z Δ R‖ := by
  have hk : IsSelfAdjoint (Cumulant.K z Δ R b) := exponent_self ..
  have hf := free_self b z Δ R
  have ht := (abs_le.mp (split_logs hk hf (boundary_local b z Δ 0 0 0 true R le_rfl))).1
  have hp := partition_pos hk
  have hq := partition_pos hf
  rw [relativeTrace_eq hW hw hΔ b z hR,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (div_pos hp hq),lower]
  rw [← Real.log_div hp.ne' hq.ne'] at ht
  exact (Real.exp_le_exp.mpr ht).trans_eq (Real.exp_log (div_pos hp hq))

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.weight_free
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.mean_eq
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.relativeTrace_lower
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end

/-! An approximate product identity for the ordinary periodic partition
functions. Orders k strictly below the smaller length agree exactly.
This uses the earlier rank-one computation directly on the traces
without taking a logarithm. -/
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

variable {n r s : ℕ} {W : Q.Weights} {z : ℝ}
open Cumulant

def D (W : Q.Weights) (z : ℝ) (R : ℕ) :=
  partitionC (ordinaryJ W) (gibbs (Grid.field R z))

theorem D_analytic (W : Q.Weights) (z : ℝ) (R : ℕ) (u : ℂ) :
    AnalyticAt ℂ (D W z R) u := partition_entire _ _ _

theorem D_same (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hr : n < r) :
    Same (fun b : Variables n => D W z r (∑ i, b i))
      (fun b => leading hW hw z n b ^ r) := by
  have hs := spin_same hW hw z hr
  have he : Same (basicPartition (n:=n) r W z) (fun b => D W z r (∑ i, b i)) := by
    rw [D,←basic_weights]
    exact (ordinary_first hW hw (by omega)).same _ _
  exact ⟨he.right,hs.right,fun S => (he.equal S).symm.trans (hs.equal S)⟩

theorem D_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hr : 0 < r) :
    D W z r 0 = (Cumulant.spinSum z:ℂ)^r := by
  simpa only [Pi.zero_apply,sum_const_zero,Cumulant.leading_zero] using Cumulant.value (D_same hW hw z hr)

theorem two_le_spinSum (z : ℝ) : 2 ≤ Cumulant.spinSum z := by
  rw [Cumulant.spinSum,mul_add,mul_one,← Real.exp_add,show -z/2+z = z/2 by ring]
  linarith [Real.add_one_le_exp (-z/2),Real.add_one_le_exp (z/2)]

theorem D_zero_large (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (hr : 2 ≤ r) :
    2 < ‖D W z r 0‖ := by
  rw [D_zero hW hw z (by omega),norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Cumulant.spinSum_pos z)]
  calc
    (2:ℝ) < 2^2 := by norm_num
    _ ≤ (Cumulant.spinSum z)^2 := pow_le_pow_left₀ (by norm_num) (two_le_spinSum z) _
    _ ≤ _ := pow_le_pow_right₀ (by linarith [two_le_spinSum z]) hr

def discrepancy (W : Q.Weights) (z : ℝ) (r s : ℕ) :=
  D W z (r+s) - D W z r * D W z s

theorem discrepancy_entire (W : Q.Weights) (z : ℝ) (r s : ℕ) :
    Differentiable ℂ (discrepancy W z r s) :=
  fun u => ((D_analytic W z (r+s) u).sub
    ((D_analytic W z r u).mul (D_analytic W z s u))).differentiableAt

theorem discrepancy_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    (hr : n < r) (hs : n < s) : iteratedDeriv n (discrepancy W z r s) 0 = 0 := by
  have h₁ := D_same hW hw z (show n < r+s by omega)
  have h₂ := (D_same hW hw z hr).times (D_same hW hw z hs)
  have he := h₁.equal (univ:Finset (Fin n))
  simp only [pow_add] at he
  have hx := he.trans (h₂.equal _).symm
  have ha : AnalyticAt ℂ (D W z r * D W z s) 0 :=
    (D_analytic W z r 0).mul (D_analytic W z s 0)
  change Jets.mixed direction _ (fun b : Variables n => D W z (r+s) (∑ i, b i)) 0 =
    Jets.mixed direction _ (fun b : Variables n => (D W z r * D W z s) (∑ i, b i)) 0 at hx
  rw [sum_jet (D_analytic ..),sum_jet ha,card_univ,Fintype.card_fin] at hx
  rw [discrepancy,iteratedDeriv_sub (D_analytic ..).contDiffAt ha.contDiffAt,hx,sub_self]

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.D_same
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.D_zero_large
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.discrepancy_zero
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end

/-! The left and right end observables produced by the derivatives at
time zero are fixed as the volume grows. Pass to the limit first on
these observables, then in the full Taylor expansion. -/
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

variable {d R : ℕ} {b z Δ C : ℝ} {H : JointOp d} {W : Q.Weights} {y : ℂ}

structure BoundaryInsertion (Δ : ℝ) (H : JointOp d) (C : ℝ) : Prop where
  locality : Local (H-base d Δ)
  nonneg : 0 ≤ C
  bound : ∀ R, 2 ≤ R → H R - base d Δ R ∈ touched (R-1) (link d Δ R) 1 ∧
    ‖H R - base d Δ R‖ ≤ C

theorem close_norm [NeZero d] (Δ : ℝ) (R : ℕ) : ‖close d Δ R‖ ≤ pairBound 1 Δ := by
  rw [close,up,norm_extend]
  exact pair_norm ..

theorem ordinary_insertion [NeZero d] (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) : BoundaryInsertion Δ (ordinary W d) (pairBound 1 Δ) := by
  refine ⟨(local_close d Δ).congr ?_,pairBound_nonneg 1 Δ,fun R hR => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with R hR
    exact (ordinary_base hW hw hΔ d hR).symm
  rw [ordinary_base hW hw hΔ d hR]
  exact ⟨⟨by decide,fun i _ hi hi' => close_comm d Δ i hi hi'⟩,close_norm Δ R⟩

theorem extra_insertion [NeZero d] (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hΔ : W.c W.η = Δ) (hy : Good W d y) (hc : ‖perturbation (d:=d) W y‖ ≤ C) :
    BoundaryInsertion Δ (extra W d y) (C + pairBound 1 Δ) := by
  refine ⟨((local_edgeOp (perturbation W y)).add (local_close d Δ)).congr ?_,
    add_nonneg ((norm_nonneg _).trans hc) (pairBound_nonneg _ _),fun R hR => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with R hR
    exact (extra_base hW hw hΔ hy hR).symm
  rw [extra_base hW hw hΔ hy hR]
  refine ⟨⟨by decide, fun i _ hi hi' => (edgeOp_comm _ _ i hi hi').add_left
    (close_comm d Δ i hi hi')⟩,(norm_add_le _ _).trans (add_le_add ?_ (close_norm Δ R))⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hR
  rw [edgeOp_eq,local_norm]
  exact hc

def weighted (b z Δ : ℝ) (H : JointOp d) (v : Fin d → ℂ) (R : ℕ) :=
  scalar (eval (freeExponent b z Δ) v R) (base d Δ R) (H R) 1

theorem BoundaryInsertion.derivatives (h : BoundaryInsertion Δ H C)
    (hs : EndLimits (freeExponent b z Δ)) (v : Fin d → ℂ) (k : ℕ) (A : JointOp d)
    (ha : Local A) :
    ∃ a : ℂ, Tendsto (fun R => iteratedDeriv k
      (scalar (eval (freeExponent b z Δ) v R) (base d Δ R) (H R) (A R)) 0) atTop (𝓝 a) := by
  induction k generalizing A with
  | zero =>
    simpa only [iteratedDeriv_zero,scalar,sandwich,zero_smul,NormedSpace.exp_zero,
      Matrix.one_mul,Matrix.mul_one] using ha.converges hs v
  | succ k ih =>
    simp only [iteratedDeriv_succ',scalar_step]
    exact ih _ (ha.step Δ h.locality)

def cost (Δ C M : ℝ) (v : Fin d → ℂ) :=
  costWeight v * majorant (4*(M*pairBound 1 Δ)+M*C) 1 1

theorem cost_nonneg (Δ C M : ℝ) (v : Fin d → ℂ) : 0 ≤ cost Δ C M v := by
  unfold cost costWeight majorant
  positivity

theorem BoundaryInsertion.weighted_le [NeZero d] (h : BoundaryInsertion Δ H C)
    (b z : ℝ) (v : Fin d → ℂ) (hR : 2 ≤ R) {M : ℝ} {u : ℂ} (hu : ‖u‖ ≤ M) :
    ‖weighted b z Δ H v R u‖ ≤ cost Δ C M v := by
  obtain ⟨he,hc⟩ := h.bound R hR
  refine (eval_le (H:=freeExponent b z Δ) (free_self b z Δ R) v _).trans ?_
  exact mul_le_mul_of_nonneg_left (sandwich_le (pairBound_nonneg 1 Δ) h.nonneg
    (base_eq d Δ R) (fun i _ j _ hj => links_comm d Δ R i j hj)
    (fun i _ => link_norm Δ R i) he hc hu) (by unfold costWeight; positivity)

theorem BoundaryInsertion.converges [NeZero d] (h : BoundaryInsertion Δ H C)
    (hs : EndLimits (freeExponent b z Δ)) (v : Fin d → ℂ) (u : ℂ) :
    ∃ a : ℂ, Tendsto (fun R => weighted b z Δ H v R u) atTop (𝓝 a) := by
  apply point_of_entire (F:=weighted b z Δ H v) (fun R =>
    scalar_entire (eval (freeExponent b z Δ) v R) (base d Δ R) (H R) 1)
  · intro M _
    refine ⟨cost Δ C M v,cost_nonneg ..,?_⟩
    filter_upwards [eventually_ge_atTop 2] with R hR u hu
    exact h.weighted_le b z v hR hu
  exact fun k => h.derivatives hs v k _ (local_one d)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.ordinary_insertion
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.extra_insertion
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.BoundaryInsertion.derivatives
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.BoundaryInsertion.converges
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
