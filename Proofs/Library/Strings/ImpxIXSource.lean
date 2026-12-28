import StringsIX.ImpxIXSlope
import Mathlib.Topology.Compactness.Lindelof

/-! At b=0 the impurity is nontrivial for every positive dimension.
On the common thermal interval a fixed regular witness for each
dimension can fail only at isolated values of the thermal parameter.
Their union over the dimensions is countable. -/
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

open Metric
variable {m : ℕ} {W : Q.Weights} {z b ρ : ℝ}

theorem good_exists (hw : W.s W.η ≠ 0) (d : ℕ) : ∃ y, Good W d y := by
  have h : ∀ᶠ y in 𝓝[≠] (0:ℂ), Good W d y := by
    filter_upwards [(endpoint_away hw (d*W.η)).filter_mono (nhdsNE_le_codiscrete 0),
      (endpoint_away hw (-(d*W.η))).filter_mono (nhdsNE_le_codiscrete 0)] with y h₁ h₂
    exact ⟨h₁,by rwa [sub_eq_add_neg]⟩
  exact h.exists

theorem Z_atZero (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) :
    Z W z 0 (m+1) y = (XXZ.AnnalsGibbs.Distinct.trace z (m+1) : ℂ) := by
  rw [Z,ite_eq_right (Nat.succ_ne_zero _)]
  simp only [Chain.zero]
  exact tendsto_const_nhds.limUnder_eq

theorem Z_ne_zero (W : Q.Weights) (z : ℝ) (m : ℕ) (y : ℂ) : Z W z 0 (m+1) y ≠ 0 := by
  rw [Z_atZero]
  apply ofReal_ne_zero.mpr
  exact (Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos m)⟩).ne'

def Nonvanishing (W : Q.Weights) (z b : ℝ) :=
  ∀ m, ∃ y, Good W (m+1) y ∧ Z W z b (m+1) y ≠ 0

theorem in_disk (hb : b ∈ Set.Ioo (-ρ) ρ) : (b:ℂ) ∈ ball 0 ρ := by
  rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_eq_abs,abs_lt]
  exact hb

theorem Window.except_countable (h : Window W z ρ) (hr : 0 < ρ)
    (hw : W.s W.η ≠ 0) :
    ∃ E : Set ℝ, E.Countable ∧ 0 ∉ E ∧ ∀ b ∈ Set.Ioo (-ρ) ρ, b ∉ E → Nonvanishing W z b := by
  let I := Set.Ioo (-ρ) ρ
  have h0 : (0:ℝ) ∈ I := ⟨neg_neg_of_pos hr,hr⟩
  choose a ha using fun m : ℕ => good_exists hw (m+1)
  let S := fun m => {t : ℝ | Z W z t (m+1) (a m) = 0}
  have hs (m : ℕ) : (S m ∩ I).Countable := by
    have hf : AnalyticOnNhd ℝ (fun t => Z W z t (m+1) (a m)) I :=
      fun _ ht => (h.point (ha m) (in_disk ht)).1
    have hc : (S m)ᶜ ∈ codiscreteWithin I := by
      rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_Ioo with he | he
      · exact False.elim (Z_ne_zero W z m (a m) (he h0))
      exact he
    exact (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete (isDiscrete_of_codiscreteWithin hc)
  refine ⟨⋃ m, S m ∩ I,Set.countable_iUnion hs,?_,fun b hb hE m => ?_⟩
  · intro he
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp he
    exact Z_ne_zero W z n _ hn.1
  exact ⟨a m,ha m,fun he => hE (Set.mem_iUnion.mpr ⟨m,he,hb⟩)⟩

def Window.source (h : Window W z ρ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hb : (b:ℂ) ∈ ball 0 ρ) (hn : Nonvanishing W z b) : Source W b where
  Z := Z W z
  Zb d y := deriv (fun u => Z W z u d y) b
  analytic := by
    intro d y hy
    cases d with
    | zero =>
      have e : Z W z b 0 = fun _ => 0 := funext (Z_zero W z b)
      simp [e,Z_zero,analyticAt_const]
    | succ m => exact (h.spectral hy hb).analytic hW hw
  nontrivial := by
    intro d hd
    cases d with
    | zero => omega
    | succ m => exact hn m
  deriv := by
    intro d y hy
    cases d with
    | zero => simp [Z_zero,hasDerivAt_const]
    | succ m => exact (h.point hy hb).1.differentiableAt.hasDerivAt

theorem source_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ P : Source W 0, P.Z = Z W z := by
  obtain ⟨ρ,hρ,h⟩ := exists_window hW hw z
  refine ⟨h.source (b:=0) hW hw (by rw [Complex.ofReal_zero]; exact mem_ball_self hρ) ?_,rfl⟩
  intro m
  obtain ⟨y,hy⟩ := good_exists hw (m+1)
  exact ⟨y,hy,Z_ne_zero W z m y⟩

theorem source_except_countable (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ E : Set ℝ, E.Countable ∧ 0 ∉ E ∧
      ∀ b ∈ Set.Ioo (-ρ) ρ, b ∉ E → ∃ P : Source W b, P.Z = Z W z := by
  obtain ⟨ρ,hρ,h⟩ := exists_window hW hw z
  obtain ⟨E,hE,he,hn⟩ := h.except_countable hρ hw
  exact ⟨ρ,hρ,E,hE,he,fun b hb ht => ⟨h.source hW hw (in_disk hb) (hn b hb ht),rfl⟩⟩

/-- Supply the project-wide Limits structure when the remaining
real-analytic continuation is known. This does not assume the
finite-volume comparison or the matching of thermal derivatives. -/
theorem Window.limits (h : Window W z ρ) (hW : Physical W) (hw : W.s W.η ≠ 0)
    (ha : ∀ m y, Good W (m+1) y → ∀ u : ℝ, (u:ℂ) ∉ ball 0 ρ →
      AnalyticAt ℝ (fun t => Z W z t (m+1) y) u)
    (P : Source W b) (hp : P.Z = Z W z) : Limits P z := by
  have he : ∀ d y, Good W d y → AnalyticOnNhd ℝ (fun t => P.Z t d y) Set.univ := by
    intro d y hy u _
    rw [hp]
    cases d with
    | zero =>
      simp only [Z_zero]
      exact analyticAt_const
    | succ m =>
      by_cases hu : (u:ℂ) ∈ ball 0 ρ
      · exact (h.point hy hu).1
      exact ha m y hy u hu
  have hz : ∀ u y, P.Z u 0 y = 0 := by rw [hp]; exact Z_zero W z
  refine (bulk_of_uniform (P:=P) he hz ?_).limits hW hw
  rw [hp]
  exact fun _ _ hy => uniform_zero hW hw z hy

/-- At an arbitrary real temperature, the reference-state estimates
suffice for the value. Only analyticity of its thermal derivative in
the rapidity, nontriviality and real continuation are used below. -/
def source_of_continuation (hW : Physical W) (hw : W.s W.η ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (W.c W.η).re))
    (ha : ∀ m y, Good W (m+1) y → DifferentiableAt ℝ (fun t => Z W z t (m+1) y) b)
    (hd : ∀ m y, Good W (m+1) y →
      AnalyticAt ℂ (fun a => deriv (fun t => Z W z t (m+1) a) b) y)
    (hn : Nonvanishing W z b) : Source W b where
  Z := Z W z
  Zb d y := deriv (fun u => Z W z u d y) b
  analytic := by
    intro d y hy
    cases d with
    | zero =>
      have e : Z W z b 0 = fun _ => 0 := funext (Z_zero W z b)
      simp [e,Z_zero,analyticAt_const]
    | succ m => exact ⟨(spectral hW hw hc m).2 y hy,hd m y hy⟩
  nontrivial := by
    intro d hd
    cases d with
    | zero => omega
    | succ m => exact hn m
  deriv := by
    intro d y hy
    cases d with
    | zero => simp [Z_zero,hasDerivAt_const]
    | succ m => exact (ha m y hy).hasDerivAt

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.limits
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.source_of_continuation
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Z_atZero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.Window.except_countable
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.source_zero
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.source_except_countable
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
end
