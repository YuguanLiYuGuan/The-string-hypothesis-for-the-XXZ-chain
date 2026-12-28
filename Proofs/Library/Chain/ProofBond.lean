import StringsIX.ZeroIXPhysical

/-! thermal/05_column.tex 79–84. Independent complex bond coefficients.
The equality of germs below precedes differentiating in any of the bonds. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Filter Metric
open scoped Topology
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond Matrix XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 800000
variable {R : ℕ} {U V S : Finset (Fin R)} {X : Product.Physical R}
def H (Δ : ℝ) (U : Finset (Fin R)) (w : Fin R → ℂ) :=
  ∑ i ∈ U, w i • unitTerm Δ i
def Z (z Δ : ℝ) (U : Finset (Fin R)) (w : Fin R → ℂ) :=
  evaluate _ z (H Δ U w)
def mean (z Δ : ℝ) (X : Product.Physical R) (U : Finset (Fin R)) (w : Fin R → ℂ) :=
  expected z (X * NormedSpace.exp (H Δ U w)) / Z z Δ U w

theorem support (Δ : ℝ) (w : Fin R → ℂ) (h : U.biUnion sites ⊆ S) :
    supported S (H Δ U w) := by
  intro i hi a b
  refine Commute.sum_left _ _ _ fun j hj => (unitTerm_away Δ j i ?_ a b).smul_left _
  exact fun e => hi (h (mem_biUnion.mpr ⟨j,hj,e⟩))

theorem disjoint_commute (Δ : ℝ) (w : Fin R → ℂ)
    (hd : Disjoint U V) (hv : Disjoint (U.biUnion (touching sites)) V) :
    Commute (H Δ U w) (H Δ V w) := by
  have hs := support Δ w (distant hd hv)
  refine Commute.symm (Commute.sum_right _ _ _ fun i hi => ?_)
  have ha := hs i (by simp only [mem_compl,not_not];exact mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩)
  have hb := hs (finRotate R i) (by
    simp only [mem_compl,not_not]
    exact mem_biUnion.mpr ⟨i,hi,by simp [sites]⟩)
  exact ((((Commute.one_right _).smul_right Δ).add_right (ha.pair_comm hb 1 Δ 0)).smul_right _).smul_right _

theorem factors (z Δ : ℝ) (w : Fin R → ℂ)
    (hs : supported S X) (hu : U.biUnion sites ⊆ S) (hv : V.biUnion sites ⊆ Sᶜ)
    (hd : Disjoint U V) (ht : Disjoint (U.biUnion (touching sites)) V) :
    expected z (X * NormedSpace.exp (H Δ (U ∪ V) w)) =
       expected z (X * NormedSpace.exp (H Δ U w)) * Z z Δ V w := by
  have hh : H Δ (U ∪ V) w = H Δ U w + H Δ V w := sum_union hd
  rw [hh,Matrix.exp_add_of_commute _ _ (disjoint_commute Δ w hd ht),←mul_assoc]
  exact independent z (fun i hi a b => (hs i hi a b).mul_left
    (support Δ w hu i hi a b).exp_left) (fun i hi a b => (support Δ w hv i hi a b).exp_left)

theorem Z_factors (z Δ : ℝ) (w : Fin R → ℂ)
    (hd : Disjoint U V) (ht : Disjoint (U.biUnion (touching sites)) V) :
    Z z Δ (U ∪ V) w = Z z Δ U w * Z z Δ V w := by
  have hs : supported (U.biUnion sites) (1 : Product.Physical R) :=
    fun _ _ _ _ => Commute.one_left _
  simpa only [one_mul,Z,evaluate] using factors z Δ w hs Subset.rfl (distant hd ht) hd ht

theorem tends (z Δ : ℝ) (U : Finset (Fin R)) : Tendsto (Z z Δ U) (𝓝 0) (𝓝 1) := by
  have ha : AnalyticAt ℂ (H Δ U) 0 := by
    unfold H
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin R => ℂ) i).analyticAt _).smul analyticAt_const
  have hb := (NormedSpace.exp_analytic _).comp ha
  have hc : AnalyticAt ℂ (Z z Δ U) 0 := by
    unfold Z evaluate expected
    refine Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_
    exact ((Matrix.entryLinearMap ℂ ℂ i i).toContinuousLinearMap.analyticAt _).comp hb
  have h0 : Z z Δ U 0 = 1 := by simp [Z,H,eval_zero]
  exact h0 ▸ hc.continuousAt.tendsto

theorem cancel_insert (z Δ : ℝ)
    (hs : supported S X) (hu : U.biUnion sites ⊆ S) (hv : V.biUnion sites ⊆ Sᶜ)
    (hd : Disjoint U V) (ht : Disjoint (U.biUnion (touching sites)) V) :
    mean z Δ X (U ∪ V) =ᶠ[𝓝 0] mean z Δ X U := by
  filter_upwards [(tends z Δ V).eventually_ne one_ne_zero] with w hw
  unfold mean
  rw [factors z Δ w hs hu hv hd ht,Z_factors z Δ w hd ht,mul_div_mul_right _ _ hw]

theorem cancel_log (z Δ : ℝ)
    (hd : Disjoint U V) (ht : Disjoint (U.biUnion (touching sites)) V) :
    (fun w => Complex.log (Z z Δ (U ∪ V) w)) =ᶠ[𝓝 0]
      fun w => Complex.log (Z z Δ U w) + Complex.log (Z z Δ V w) := by
  have h := Complex.continuousAt_arg (show (1:ℂ) ∈ Complex.slitPlane by simp)
  have hh := (h.tendsto.comp (tends z Δ U)).add (h.tendsto.comp (tends z Δ V))
  have hm := hh.eventually (Ioc_mem_nhds
    (show -Real.pi < Complex.arg 1 + Complex.arg 1 by simp [Real.pi_pos])
    (show Complex.arg 1 + Complex.arg 1 < Real.pi by simp [Real.pi_pos]))
  filter_upwards [hm,(tends z Δ U).eventually_ne one_ne_zero,
    (tends z Δ V).eventually_ne one_ne_zero] with w hw h₁ h₂
  rw [Z_factors z Δ w hd ht]
  exact (Complex.log_mul_eq_add_log_iff h₁ h₂).mpr hw

#print axioms cancel_insert
#print axioms cancel_log
end XXZ.StringsIX.FiniteDifference.Bonds
end
