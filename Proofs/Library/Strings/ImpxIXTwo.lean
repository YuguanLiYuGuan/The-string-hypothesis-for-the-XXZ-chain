import StringsIX.ImpxIXSlope
import StringsIX.SpinImpOne
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-! Two exact checks of nontriviality at arbitrary real temperature.
At d=1 the insertion is a scalar. At d=2,y=0 it adds one ordinary
site. In the second case the ratio of successive partition functions
has a limit by the insertion theorem. Its logarithm is identified
by Cesàro averaging. -/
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

variable {R : ℕ} {W : Q.Weights} {b z Δ : ℝ} {y : ℂ}

theorem Z_one_ne (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W 1 y)
    (z b : ℝ) : Z W z b 1 y ≠ 0 := by
  rw [Z,ite_eq_right one_ne_zero,(limit_one hW hw hy z b).limUnder_eq]
  exact Complex.exp_ne_zero _

def cutLast (R : ℕ) : Spins (R+1) ≃ Basis R 2 :=
  ((Fin.snocEquiv (fun _ : Fin (R+1) => Bool)).symm.trans
    (Equiv.prodComm Bool (Spins R))).trans ((Equiv.refl _).prodCongr finTwoEquiv.symm)

theorem ordinary_section (W : Q.Weights) (a : ℂ) (x y : Bool) :
    sectionB W 0 a (finTwoEquiv.symm x) (finTwoEquiv.symm y) = sectionK W a x y := by
  cases x <;> cases y <;> rfl

theorem marked_last (W : Q.Weights) (x v : Spins (R+1)) :
    J W 0 (cutLast R x) (cutLast R v) = ordinaryJ W x v := by
  have he (a : ℂ) : transfer W 0 a (cutLast R x) (cutLast R v) =
      Matrix.trace (line W a x v (List.finRange (R+1)).reverse) := by
    rw [transfer_eq,List.finRange_succ_last,List.reverse_append,
      List.reverse_singleton,List.singleton_append]
    change Matrix.trace (sectionB W 0 a (finTwoEquiv.symm (x (Fin.last R)))
      (finTwoEquiv.symm (v (Fin.last R))) * _) = _
    rw [ordinary_section]
    simp only [line,List.map_cons,List.prod_cons,List.map_reverse,List.map_map]
    rfl
  simp only [J,Matrix.of_apply,ordinaryJ,mark,he]

theorem field_last (z : ℝ) (x : Spins (R+1)) :
    jointField R 1 z (cutLast R x) = Grid.field (R+1) z x := by
  have h (t : Bool) : ((finTwoEquiv.symm t).val:ℝ) = if t then 1 else 0 := by
    cases t <;> norm_num [finTwoEquiv]
  change z * (Chain.charge (fun i : Fin R => x i.castSucc) +
    ((finTwoEquiv.symm (x (Fin.last R))).val-(((1+1:ℕ):ℝ)-1)/2)) = z * Chain.charge x
  rw [h,Chain.charge,Chain.charge,Fin.sum_univ_castSucc]
  push_cast
  ring

theorem N_last (W : Q.Weights) (z : ℝ) (R : ℕ) (t : ℂ) :
    N W z 1 0 R t = D W z (R+1) t := by
  let : NormedAlgebra ℚ (Big 2 R) := .restrictScalars ℚ ℂ _
  let e : Big 2 R ≃ₐ[ℂ] Product.Physical (R+1) :=
    Matrix.reindexAlgEquiv ℂ ℂ (cutLast R).symm
  have ht (A : Big 2 R) : Matrix.trace A = Matrix.trace (e A) :=
    (Equiv.sum_comp (cutLast R) (fun x => A x x)).symm
  have hc : Continuous e := e.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have hj : e (J W 0) = ordinaryJ W := by
    ext x v
    exact marked_last W x v
  have hg : e (Matrix.diagonal (gibbs (jointField R 1 z))) =
      Matrix.diagonal (gibbs (Grid.field (R+1) z)) := by
    ext x v
    change Matrix.diagonal (gibbs (jointField R 1 z)) (cutLast R x) (cutLast R v) = _
    simp only [Matrix.diagonal_apply,Equiv.apply_eq_iff_eq,gibbs,field_last]
  rw [N,D,partitionC,partitionC,ht,map_mul,hg,evolution,NormedSpace.map_exp e hc,
    map_smul,hj,evolution]

theorem ratio_two (W : Q.Weights) (z b : ℝ) (R : ℕ) :
    Chain.ratio (model W) z R 2 0 b = D W z (R+1) b / D W z R b := by
  rw [ratio_real W z R 1]
  change N W z 1 0 R b / D W z R b = _
  rw [N_last]

def ordinaryValue (z b Δ : ℝ) (R : ℕ) :=
  Real.exp (b*R*Δ) * Gibbs.partition (Cumulant.K z Δ R b)

theorem ordinaryValue_pos (z b Δ : ℝ) (R : ℕ) : 0 < ordinaryValue z b Δ R :=
  mul_pos (Real.exp_pos _) (partition_pos (Bond.exponent_self ..))

theorem pressure_error (z b Δ : ℝ) :
    ∃ C, ∀ R : ℕ, 0 < R → |Real.log (ordinaryValue z b Δ R) -
      (b*Δ + pressure b Δ z)*R| ≤ C := by
  let C := uniformCost (Gibbs.Bond.bound b z Δ 0 0)
  refine ⟨2*C,fun R hR => ?_⟩
  have hs := (pressure_rate b Δ z (le_bound b z Δ 0 0)).2 R hR
  have h₁ := split_logs (Bond.exponent_self b z Δ 0 0 0 true R) (free_self b z Δ R)
    (boundary_local b z Δ 0 0 0 true R le_rfl)
  rw [ordinaryValue,Cumulant.K,Real.log_mul (Real.exp_pos _).ne'
    (partition_pos (Bond.exponent_self ..)).ne',Real.log_exp]
  unfold freeLog at hs
  unfold C
  apply abs_le.mpr
  constructor <;> linarith [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp hs).1,(abs_le.mp hs).2]

theorem log_slope {a : ℕ → ℝ} {p r C : ℝ} (ha : ∀ n, 0 < a n)
    (h : ∀ n, 0 < n → |Real.log (a n) - p*n| ≤ C)
    (ht : Tendsto (fun n => a (n+1) / a n) atTop (𝓝 r)) : r = Real.exp p := by
  let f := fun n => Real.log (a n)
  have hh (n : ℕ) (hn : 0 < n) : p-2*C ≤ Real.log (a (n+1) / a n) := by
    rw [Real.log_div (ha _).ne' (ha _).ne']
    have h₁ := (abs_le.mp (h (n+1) (by omega))).1
    push_cast at h₁
    linarith [(abs_le.mp (h n hn)).2]
  have hr : 0 < r := by
    refine (Real.exp_pos (p-2*C)).trans_le (ge_of_tendsto ht ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (Real.exp_le_exp.mpr (hh n hn)).trans_eq (Real.exp_log (div_pos (ha _) (ha _)))
  have hs : Tendsto (fun n => f (n+1) - f n) atTop (𝓝 (Real.log r)) :=
    (ht.log hr.ne').congr fun n => Real.log_div (ha _).ne' (ha _).ne'
  have hp : Tendsto (fun n : ℕ => p*n/(n:ℝ)) atTop (𝓝 p) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn.ne')).symm
  have hf := bounded_correction (g:=f) (C:=C) hp ((eventually_gt_atTop 0).mono fun n hn => h n hn)
  have hc : Tendsto (fun n : ℕ => f 0 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Real.log r = p := by
    refine tendsto_nhds_unique hs.cesaro ?_
    simpa only [sum_range_sub,mul_sub,div_eq_inv_mul,sub_zero] using hf.sub hc
  exact (Real.exp_log hr).symm.trans (congrArg Real.exp he)

theorem Z_two (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (ht : Tendsto (fun R => Chain.ratio (model W) z R 2 0 b) atTop (𝓝 (Z W z b 2 0))) :
    Z W z b 2 0 = (Real.exp (b*Δ + pressure b Δ z):ℂ) := by
  let a := ordinaryValue z b Δ
  have hr : Tendsto (fun n => ((a (n+1) / a n:ℝ):ℂ)) atTop (𝓝 (Z W z b 2 0)) := by
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with R hR
    rw [ratio_two,D,D,Cumulant.periodic_partition hW hw hΔ z b (by omega),
      Cumulant.periodic_partition hW hw hΔ z b hR,ofReal_div]
    rfl
  have hx : Tendsto (fun n => a (n+1) / a n) atTop (𝓝 (Z W z b 2 0).re) :=
    (Complex.continuous_re.tendsto _).comp hr
  obtain ⟨C,hC⟩ := pressure_error z b Δ
  have he := log_slope (ordinaryValue_pos z b Δ) hC hx
  rw [←he]
  exact tendsto_nhds_unique hr ((Complex.continuous_ofReal.tendsto _).comp hx)

theorem Z_two_exp (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re)) :
    Z W z b 2 0 = (Real.exp (b*(W.c W.η).re + pressure b (W.c W.η).re z):ℂ) :=
  Z_two hW hw (Complex.conj_eq_iff_re.mp (real_delta W)).symm
    (Z_limit (m:=1) hW hw hc (good_ordinary hw))

theorem Window.Z_two_exp {ρ : ℝ} (h : Window W z ρ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hb : (b:ℂ) ∈ Metric.ball 0 ρ) :
    Z W z b 2 0 = (Real.exp (b*(W.c W.η).re + pressure b (W.c W.η).re z):ℂ) :=
  Z_two hW hw (Complex.conj_eq_iff_re.mp (real_delta W)).symm
    (h.point (m:=1) (good_ordinary hw) hb).2.1

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Z_two_exp
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.Z_two_exp
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Z_one_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.N_last
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.ratio_two
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.log_slope
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Z_two
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
