import XXZ.PhaseFourUniform
import XXZ.PhaseFourGAnglePositive

/-! Bound all real translates at once. This is important because the
fractional linear parametrization of the line is unbounded. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology
namespace XXZ.Step70.Poisson
open Arithmetic Angles

theorem finite_near (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ, |u| < δ →
      V n (x+u)-V n x ≤ ε + K*|u| := by
  have hx' := angleOf_mem hx
  obtain ⟨R,hR,hl',hr'⟩ := compact_interval hx'
  obtain ⟨K,hK⟩ := G_lipschitz hR
  have hd : DifferentiableAt ℝ angleOf x :=
    (Real.differentiableAt_arccos.mpr ⟨hx.1.ne',hx.2.ne⟩).div_const _
  obtain ⟨C,hC,he⟩ := hd.isBigO_sub.exists_pos
  have hm : ∀ᶠ t in 𝓝 x, t ∈ Ioo (-1:ℝ) 1 ∧ angleOf t ∈ Icc (1-R) R ∧
      ‖angleOf t-angleOf x‖ ≤ C*‖t-x‖ :=
    (isOpen_Ioo.eventually_mem hx).and ((hd.continuousAt.eventually
      (Icc_mem_nhds hl' hr')).and he.bound)
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨min δ 1,8*(K:ℝ)*C,lt_min hδ one_pos,min_le_right ..,by positivity,?_⟩
  intro ε hε
  have hs : Icc (1-R) R ⊆ Ioo (0:ℝ) 1 :=
    fun _ ha => ⟨by linarith [ha.1],ha.2.trans_lt hR⟩
  filter_upwards [eventually_ge_atTop 2,
    compact_upper hl isCompact_Icc hs (show 0 < ε/16 by positivity),
    (hl _ hx').eventually (lt_mem_nhds (show G (angleOf x)-ε/16 < G (angleOf x) by linarith))]
    with n hn hn' hn''
  intro u hu
  obtain ⟨ha,hb,hc⟩ := ht (y:=x+u) (by rw [Real.dist_eq,add_sub_cancel_left]; exact (lt_min_iff.mp hu).1)
  have hv := hK.dist_le_mul _ hb _ (show angleOf x ∈ Icc (1-R) R from ⟨hl'.le,hr'.le⟩)
  simp only [←dist_eq_norm,Real.dist_eq,add_sub_cancel_left] at hc hv
  rw [Real.norm_eq_abs] at hc
  have hw := hn' _ hb
  change G (angleOf x)-ε/16 < Gfinite n (angleOf x) at hn''
  rw [Gfinite,point_angleOf (Ioo_subset_Icc_self hx),traceValue_eq hn] at hn''
  rw [Gfinite,point_angleOf (Ioo_subset_Icc_self ha),traceValue_eq hn] at hw
  have hbd : density n * (V n (x+u)-V n x) ≤ ε/8+(K:ℝ)*(C*|u|) := by
    linarith only [hw, hn'',le_abs_self (G (angleOf (x+u))-G (angleOf x)),hv,
      mul_le_mul_of_nonneg_left hc (NNReal.coe_nonneg K)]
  rcases le_total (V n (x+u)-V n x) 0 with hv'|hv'
  · exact hv'.trans (by positivity)
  linarith only [hbd,mul_le_mul_of_nonneg_right (density_mem hn).1 hv']

theorem finite_far {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1)
    {n : ℕ} (hn : 2 ≤ n) (u : ℝ) :
    V n (x+u) ≤ log (2*(1+coarseRadius)) + log (1+|u|) := by
  have h := xxzPoly_pos hn
  have hpos : 0 < ((xxzPoly n).natDegree:ℝ) := by exact_mod_cast h
  have hne : xxzPoly n ≠ 0 := fun e => by simp [e] at h
  rw [V,potential_eq hne (xxzPoly_noReal n),rootAvg,div_le_iff₀ hpos,mul_comm _ ((xxzPoly n).natDegree:ℝ),
    ←nsmul_eq_mul,←card_roots_polyC,←Multiset.sum_replicate,←Multiset.map_const']
  apply Multiset.sum_map_le_sum_map
  intro z hz
  have ht := radiusBound n hn z hz
  have hR : 0 ≤ coarseRadius := (norm_nonneg _).trans ht
  rw [←log_mul (by positivity) (by positivity)]
  apply log_le_log (rootPositive (xxzPoly_noReal n) _ z hz)
  rw [←mul_sub,norm_mul,Complex.norm_ofNat]
  have he := norm_sub_le ((↑(x+u)):ℂ) (z/2)
  rw [Complex.norm_real,Real.norm_eq_abs] at he
  have hx' : |x| ≤ 1 := abs_le.mpr ⟨hx.1.le,hx.2.le⟩
  nlinarith [abs_add_le x u,mul_nonneg hR (abs_nonneg u)]

theorem finite_lower (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∀ᶠ n in atTop, -2 ≤ V n x := by
  have hg : 0 ≤ G (angleOf x) := by
    rcases eq_or_ne (angleOf x) (1/2) with h|h
    · rw [h,G_half]
    exact (G_pos (angleOf_mem hx) h).le
  filter_upwards [eventually_ge_atTop 2,at_origin.eventually (lt_mem_nhds
    (show (-1:ℝ) < 0 by norm_num)),(hl _ (angleOf_mem hx)).eventually
      (lt_mem_nhds (show (-1:ℝ)/8 < G (angleOf x) by linarith))] with n hn ho h
  change -1 < V n 0 at ho
  change -1/8 < Gfinite n (angleOf x) at h
  rw [Gfinite,point_angleOf (Ioo_subset_Icc_self hx),traceValue_eq hn] at h
  by_contra! he
  nlinarith [(density_mem hn).1]

theorem finite_majorant (hl : ThermalLimit G) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ,
      V n (x+u)-V n x ≤ ε + C*log (1+|u|) := by
  obtain ⟨δ,K,hδ,h1,hK,ht⟩ := finite_near hl hx
  let a := log (2*(1+coarseRadius))+2
  have ha : 0 < a := by
    have h0 : 0 ≤ coarseRadius := by unfold coarseRadius; positivity
    have := log_nonneg (show 1 ≤ 2*(1+coarseRadius) by linarith)
    unfold a;linarith
  have hm := log_pos (show 1 < 1+δ by linarith)
  refine ⟨2*K+(1+a/log (1+δ)),by positivity,?_⟩
  intro ε hε
  filter_upwards [ht ε hε,finite_lower hl hx,eventually_ge_atTop 2] with n hn hv hn'
  intro u
  have hg := log_nonneg (show 1 ≤ 1+|u| by simp)
  rcases lt_or_ge |u| δ with hu|hu
  · have h : |u| ≤ 2*log (1+|u|) := by
      have hz := one_sub_inv_le_log_of_pos (show 0 < 1+|u| by positivity)
      have hu' : |u|/2 ≤ 1-(1+|u|)⁻¹ := by
        rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg u]
      linarith
    have hh : 0 ≤ (1+a/log (1+δ))*log (1+|u|) := by positivity
    linarith only [hn u hu, mul_le_mul_of_nonneg_left h hK,hh]
  · have hm' := log_le_log (show 0 < 1+δ by positivity) (add_le_add_right hu 1)
    have hh := mul_le_mul_of_nonneg_left hm' (show 0 ≤ a/log (1+δ) by positivity)
    rw [div_mul_cancel₀ a hm.ne'] at hh
    unfold a at hh ⊢
    nlinarith only [hh,finite_far hx hn' u,hv,hε,mul_nonneg hK hg]

end XXZ.Step70.Poisson

