import StringsIX.SpinImpAnalytic
import StringsIX.SpinImpPositive
import StringsIX.SpinImpLocalLimit

/-! An alternative set of analytic inputs for §6.3.
Local uniform limits in y yield the two holomorphic functions in
the density formula. A nonzero limit along any sequence of regular
spectral parameters suffices for nontriviality. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
variable {n R d : ℕ}
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
variable {W : Q.Weights} {m : ℕ}
variable {t z : ℝ} {y : ℂ}

theorem finite_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W (m+1) y)
    (R : ℕ) (z t : ℝ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => ratioC W z (R+2) m p.2 p.1) (t,y) := by
  have hn := denominator_ne hW hw R z t
  rw [physical_partition _ _ (commute_basic W z (R+2))] at hn
  exact (numerator_analytic (R+2) W hy z t).div
    ((partition_entire (ordinaryJ W) (gibbs (field (R+2) z)) t).comp
      (f:=Prod.fst) (x:=((t:ℂ),y)) (fstA _)) hn

theorem finite_value (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W (m+1) y)
    (R : ℕ) (z t : ℝ) :
    AnalyticAt ℂ (fun a => Chain.ratio (model W) z (R+2) (m+1) a t) y := by
  simp only [ratio_real]
  exact (finite_joint hW hw hy R z t).comp (f:=fun a => ((t:ℂ),a)) (x:=y) (by fun_prop)

theorem finite_slope (hW : Physical W) (hw : W.s W.η ≠ 0) (hy : Good W (m+1) y)
    (R : ℕ) (z t : ℝ) :
    AnalyticAt ℂ (fun a => deriv (Chain.ratio (model W) z (R+2) (m+1) a) t) y := by
  have h := finite_joint hW hw hy R z t
  apply (analytic_partial h).congr
  have ht : Tendsto (fun a => ((t:ℂ),a)) (𝓝 y) (𝓝 ((t:ℂ),y)) :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [ht.eventually h.eventually_analyticAt] with a ha
  have hr : AnalyticAt ℂ (ratioC W z (R+2) m a) (t:ℂ) :=
    ha.comp (f:=fun b => (b,a)) (x:=(t:ℂ)) (by fun_prop)
  rw [show Chain.ratio (model W) z (R+2) (m+1) a = _ from
    funext (ratio_real W z (R+2) m a)]
  exact hr.differentiableAt.hasDerivAt.comp_ofReal.deriv.symm

def SpectralLimit (W : Q.Weights) (t z : ℝ) (m : ℕ) (y : ℂ) (Z : ℝ → ℕ → ℂ → ℂ) : Prop :=
  ∃ U : Set ℂ, IsOpen U ∧ y ∈ U ∧ (∀ a ∈ U, Good W (m+1) a) ∧
    TendstoLocallyUniformlyOn (fun R a => Chain.ratio (model W) z R (m+1) a t)
      (Z t (m+1)) atTop U ∧
    TendstoLocallyUniformlyOn (fun R a => deriv (Chain.ratio (model W) z R (m+1) a) t)
      (fun a => deriv (fun u => Z u (m+1) a) t) atTop U

theorem SpectralLimit.analytic {Z : ℝ → ℕ → ℂ → ℂ} (H : SpectralLimit W t z m y Z)
    (hW : Physical W) (hw : W.s W.η ≠ 0) :
    AnalyticAt ℂ (Z t (m+1)) y ∧
      AnalyticAt ℂ (fun a => deriv (fun u => Z u (m+1) a) t) y := by
  obtain ⟨U,ho,hy,hg,hv,hs⟩ := H
  constructor
  · refine (hv.differentiableOn ?_ ho).analyticAt (ho.mem_nhds hy)
    filter_upwards [eventually_ge_atTop (2:ℕ)] with R hr
    obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hr
    exact fun a ha => (finite_value hW hw (hg a ha) L z t).differentiableAt.differentiableWithinAt
  refine (hs.differentiableOn ?_ ho).analyticAt (ho.mem_nhds hy)
  filter_upwards [eventually_ge_atTop (2:ℕ)] with R hr
  obtain ⟨L,rfl⟩ := Nat.exists_eq_add_of_le' hr
  exact fun a ha => (finite_slope hW hw (hg a ha) L z t).differentiableAt.differentiableWithinAt

structure Thermodynamic (W : Q.Weights) (t z : ℝ) where
  Z : ℝ → ℕ → ℂ → ℂ
  convention : ∀ u y, Z u 0 y = 0
  realAnalytic : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun u => Z u d y) Set.univ
  atZero : ∀ m y, Good W (m+1) y → UniformAtZero W z m y (fun u => Z u (m+1) y)
  spectral : ∀ m y, Good W (m+1) y → SpectralLimit W t z m y Z
  asymptotic : ∀ m, ∃ a : ℕ → ℂ, (∀ᶠ i in atTop, Good W (m+1) (a i)) ∧
    Tendsto (fun i => Z t (m+1) (a i)) atTop (𝓝 (trace z (m+1) : ℂ))

namespace Thermodynamic
variable (H : Thermodynamic W t z) (hW : Physical W) (hw : W.s W.η ≠ 0)

include H in
theorem nonzero (m : ℕ) : ∃ y, Good W (m+1) y ∧ H.Z t (m+1) y ≠ 0 := by
  obtain ⟨a,ha,hh⟩ := H.asymptotic m
  have hn : (trace z (m+1) : ℂ) ≠ 0 := by
    apply ofReal_ne_zero.mpr
    have hp : 0 < trace z (m+1) := Finset.sum_pos (fun _ _ => Real.exp_pos _)
      ⟨0,Finset.mem_range.mpr (Nat.succ_pos m)⟩
    exact hp.ne'
  obtain ⟨i,hi,he⟩ := (ha.and (hh.eventually_ne hn)).exists
  exact ⟨a i,hi,he⟩

def source (H : Thermodynamic W t z) (hW : Physical W) (hw : W.s W.η ≠ 0) :
    Source W t where
  Z := H.Z
  Zb d a := deriv (fun b => H.Z b d a) t
  analytic := by
    intro d a ha
    cases d with
    | zero =>
      have e : H.Z t 0 = fun _ => 0 := funext (H.convention t)
      simp [e,H.convention,analyticAt_const]
    | succ m => exact (H.spectral m a ha).analytic hW hw
  nontrivial := by
    intro d hd
    cases d with
    | zero => omega
    | succ m => exact H.nonzero m
  deriv d a h := (H.realAnalytic d a h t (Set.mem_univ _)).differentiableAt.hasDerivAt

theorem limits : Limits (H.source hW hw) z :=
  (bulk_of_uniform (P:=H.source hW hw) H.realAnalytic H.convention H.atZero).limits hW hw

theorem different {T : ℕ → ℝ → ℝ} (B : Table (H.source hW hw) T) (hp : B.Phases)
    {i j : ℕ} (hij : i ≠ j) {U : Set ℝ} (ho : IsOpen U) (hu : U.Nonempty)
    (k : ℝ) : ¬ ∀ x ∈ U, T i x = k * T j x :=
  (H.limits hW hw).different hW B hp hij ho hu k

end Thermodynamic

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.finite_joint
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.finite_value
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.finite_slope
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.SpectralLimit.analytic
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Thermodynamic.nonzero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Thermodynamic.source
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Thermodynamic.limits
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Thermodynamic.different
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
end
