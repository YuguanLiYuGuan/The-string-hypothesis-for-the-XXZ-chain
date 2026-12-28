import StringsIX.OppIXGeneralStrip

/-! The edge product h₀ h_D of the trigonometric chains at D = M+1.
The zeroth-length denominator is the length-independent coefficient.
Its logarithmic derivative gives the full O(1/L) correction. -/
noncomputable section
namespace XXZ.StringsIX.SplitIX
open Filter Set Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 360000


open AnnalsGibbs.Inversion.Reorder.Fusion
open Resonance.Opp.General

variable {per : Bool} {M L : ℕ} {t b c : ℝ} {v : ℂ} {U : Set ℂ}


/-- The bulk factor in the variable v. -/
def bulk (M : ℕ) (t : ℝ) (v : ℂ) :=
  sinh ((Twisted.grid t).u v (M+1)) * sinh v

theorem bulk_ne (hv : v.re ≠ 0) (M : ℕ) (t : ℝ) : bulk M t v ≠ 0 := by
  have h := (Twisted.grid t).bulk_ne hv 0
  rw [Ends.u_zero] at h
  exact mul_ne_zero ((Twisted.grid t).bulk_ne hv _) h

theorem bulk_analytic (M : ℕ) (t : ℝ) (v : ℂ) : AnalyticAt ℂ (bulk M t) v := by
  unfold bulk Ends.u
  fun_prop

theorem den_power (per : Bool) (M L : ℕ) (t b c : ℝ) :
    den per M L t b c = fun v => den per M 0 t b c v *
      bulk M t v ^ (if per then L else 2*L) := by
  funext v
  cases per <;>
    simp [den,bulk,Twisted.edge,Ends.edge,mul_pow,Twisted.grid,Ends.u,Ends.η] <;>
    ring

theorem den_identity (hv : v.re ≠ 0) (hL : 0 < L) (per : Bool) (M : ℕ) (t b c : ℝ) :
    scaled (2*scale per L) (den per M L t b c) v =
      logDeriv (bulk M t) v / 2 + scaled (2*scale per L) (den per M 0 t b c) v := by
  let k := if per then L else 2*L
  have he : (k:ℂ) = (scale per L:ℂ) := by cases per <;> simp [k,scale]
  have hd := (den_analytic hv per M 0 t b c).differentiableAt
  have hg := (bulk_analytic M t v).differentiableAt
  have hn : (scale per L:ℂ) ≠ 0 := ofReal_ne_zero.mpr
    (zero_lt_one.trans_le (scale_one_le per hL)).ne'
  rw [scaled,scaled,den_power per M L,
    logDeriv_fun_mul (f := den per M 0 t b c) (g := fun z => bulk M t z ^ k)
      v (den_ne hv per M 0 t b c) (pow_ne_zero k (bulk_ne hv M t)) hd (hg.fun_pow k),
    logDeriv_fun_pow hg,he]
  push_cast
  field_simp
  ring

theorem log_continuous {f : ℂ → ℂ} (ha : ∀ v ∈ U, AnalyticAt ℂ f v)
    (hn : ∀ v ∈ U, f v ≠ 0) : ContinuousOn (logDeriv f) U := by
  intro v hv
  exact ((ha v hv).deriv.continuousAt.div (ha v hv).continuousAt (hn v hv)).continuousWithinAt

theorem bulk_continuous (hv : ∀ v ∈ U, v.re ≠ 0) (M : ℕ) (t : ℝ) :
    ContinuousOn (fun v => logDeriv (bulk M t) v / 2) U :=
  (log_continuous (fun v _ => bulk_analytic M t v)
    (fun v h => bulk_ne (hv v h) M t)).div_const _

theorem den_bound (hv : ∀ v ∈ U, v.re ≠ 0) {K : Set ℂ} (hku : K ⊆ U) (hk : IsCompact K)
    (per : Bool) (M : ℕ) (t b c : ℝ) :
    ∃ C : ℝ, ∀ L : ℕ, 0 < L → ∀ v ∈ K,
      ‖scaled (2*scale per L) (den per M L t b c) v - logDeriv (bulk M t) v / 2‖ ≤ C / L := by
  have hc := log_continuous (fun v h => den_analytic (hv v h) per M 0 t b c)
    (fun v h => den_ne (hv v h) per M 0 t b c)
  obtain ⟨C,hC⟩ := hk.exists_bound_of_continuousOn (hc.mono hku)
  refine ⟨C,fun L hL v h => ?_⟩
  have hpos : 0 < (L:ℝ) := by exact_mod_cast hL
  have he : (L:ℝ) ≤ 2 * scale per L := by cases per <;> simp [scale] <;> linarith
  rw [den_identity (hv v (hku h)) hL,add_sub_cancel_left,scaled,norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hpos.trans_le he)]
  exact div_le_div₀ ((norm_nonneg _).trans (hC v h)) (hC v h) hpos he

theorem den_limit (hu : IsOpen U) (hv : ∀ v ∈ U, v.re ≠ 0)
    (per : Bool) (M : ℕ) (t b c : ℝ) :
    TendstoLocallyUniformlyOn (fun L => scaled (2*scale per L) (den per M L t b c))
      (fun v => logDeriv (bulk M t) v / 2) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  intro K hku hk
  obtain ⟨C,hC⟩ := den_bound hv hku hk per M t b c
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,(tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds hε)] with L hL h v hz
  rw [dist_comm,dist_eq_norm]
  exact (hC L hL v hz).trans_lt h


/-- In the variable ζ the upper index of the earlier strip convention
is M+2. This is the function G_D in the manuscript. -/
def stripBulk (M : ℕ) (t : ℝ) := bulk (M+1) t ∘ Twisted.start M t

theorem strip_bulk_log (M : ℕ) (t : ℝ) (ζ : ℂ) :
    logDeriv (stripBulk M t) ζ =
      logDeriv (bulk (M+1) t) (Twisted.start M t ζ) / 2 := by
  have h := ((bulk_analytic (M+1) t _).differentiableAt.hasDerivAt.comp ζ
    (start_derivative M t ζ)).deriv
  rw [stripBulk,logDeriv_apply,logDeriv_apply,h,Function.comp_apply]
  ring

theorem strip_den_log {ζ : ℂ} (hz : ζ.re ≠ 0) (per : Bool) (M L : ℕ) (t b c : ℝ) :
    scaled (scale per L) (stripDen per M L t b c) ζ =
      scaled (2*scale per L) (den per (M+1) L t b c) (Twisted.start M t ζ) := by
  have h : deriv (stripDen per M L t b c) ζ =
      deriv (den per (M+1) L t b c) (Twisted.start M t ζ) * (1/2) :=
    ((den_analytic (strip_off hz M t) per (M+1) L t b c).differentiableAt.hasDerivAt.comp ζ
      (start_derivative M t ζ)).deriv
  rw [scaled,scaled,logDeriv_apply,logDeriv_apply,h,stripDen]
  push_cast
  ring

theorem strip_bulk_continuous (hv : ∀ ζ ∈ U, ζ.re ≠ 0) (M : ℕ) (t : ℝ) :
    ContinuousOn (logDeriv (stripBulk M t)) U := by
  have hh := bulk_continuous (U := {v : ℂ | v.re ≠ 0}) (fun _ h => h) (M+1) t
  exact (hh.comp (Twisted.start_continuous M t).continuousOn
    (fun z hz => strip_off (hv z hz) M t)).congr (fun z _ => strip_bulk_log M t z)

theorem strip_den_limit (hu : IsOpen U) (hv : ∀ ζ ∈ U, ζ.re ≠ 0)
    (per : Bool) (M : ℕ) (t b c : ℝ) :
    TendstoLocallyUniformlyOn (fun L => scaled (scale per L) (stripDen per M L t b c))
      (logDeriv (stripBulk M t)) atTop U := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hu]
  intro K hku hk
  have ho : ∀ v ∈ Twisted.start M t '' K, v.re ≠ 0 := by
    rintro _ ⟨z,hz,rfl⟩
    exact strip_off (hv z (hku hz)) M t
  obtain ⟨C,hC⟩ := den_bound ho (Subset.refl _) (hk.image (Twisted.start_continuous M t))
    per (M+1) t b c
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [eventually_gt_atTop 0,(tendsto_const_div_atTop_nhds_zero_nat C).eventually
    (gt_mem_nhds hε)] with L hL h z hz
  rw [dist_comm,dist_eq_norm,strip_bulk_log,strip_den_log (hv z (hku hz))]
  exact (hC L hL _ (mem_image_of_mem _ hz)).trans_lt h

#print axioms XXZ.StringsIX.SplitIX.bulk_ne
#print axioms XXZ.StringsIX.SplitIX.bulk_analytic
#print axioms XXZ.StringsIX.SplitIX.den_power
#print axioms XXZ.StringsIX.SplitIX.den_identity
#print axioms XXZ.StringsIX.SplitIX.log_continuous
#print axioms XXZ.StringsIX.SplitIX.bulk_continuous
#print axioms XXZ.StringsIX.SplitIX.den_bound
#print axioms XXZ.StringsIX.SplitIX.den_limit

#print axioms XXZ.StringsIX.SplitIX.strip_bulk_log
#print axioms XXZ.StringsIX.SplitIX.strip_den_log
#print axioms XXZ.StringsIX.SplitIX.strip_bulk_continuous
#print axioms XXZ.StringsIX.SplitIX.strip_den_limit
end XXZ.StringsIX.SplitIX
end
