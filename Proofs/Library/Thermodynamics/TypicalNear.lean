import XXZ.PhaseFourTypicalLimit
import XXZ.PhaseFourPoissonMass

/-! A common Poisson estimate in a neighbourhood of any real interior
point. Centres are chosen in the full-measure set, not at a singular
angle. The two positive parameters are uniform over those centres. -/
noncomputable section
open MeasureTheory Filter Real Set Metric
open scoped Topology ENNReal
namespace XXZ.Step70.Typical
open Arithmetic Angles Relative Poisson

theorem near (hl : TypicalJ) {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧
    ∀ᶠ x in 𝓝 y, Good x → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ, |u| < δ →
      V n (x+u)-V n x ≤ ε + K*|u| := by
  obtain ⟨R,hR,hl',hr'⟩ := compact_interval (angleOf_mem hy)
  obtain ⟨K,hK⟩ := G_lipschitz hR
  have hd : ContDiffAt ℝ 1 angleOf y := (contDiffAt_arccos hy.1.ne' hy.2.ne).div_const _
  obtain ⟨C,S,hS,hC⟩ := hd.exists_lipschitzOnWith
  have hm : ∀ᶠ t in 𝓝 y, t ∈ Ioo (-1:ℝ) 1 ∧ angleOf t ∈ Icc (1-R) R ∧ t ∈ S :=
    (isOpen_Ioo.eventually_mem hy).and ((hd.continuousAt.eventually
      (Icc_mem_nhds hl' hr')).and hS)
  obtain ⟨δ,hδ,ht⟩ := Metric.eventually_nhds_iff.mp hm
  refine ⟨min (δ/2) 1,8*(K:ℝ)*(C:ℝ),by positivity,min_le_right ..,by positivity,?_⟩
  filter_upwards [Metric.ball_mem_nhds y (half_pos hδ)] with x hx hg ε hε
  change dist x y < δ/2 at hx
  obtain ⟨h,ha',hb'⟩ := ht (y:=x) (by linarith)
  have hs : Icc (1-R) R ⊆ Ioo (0:ℝ) 1 :=
    fun _ ha => ⟨by linarith [ha.1],ha.2.trans_lt hR⟩
  filter_upwards [eventually_ge_atTop 2,
    compact_upper hl isCompact_Icc hs (show 0 < ε/16 by positivity),
    (actual hl h hg).eventually (lt_mem_nhds (show G (angleOf x)-ε/16 < G (angleOf x) by linarith))]
    with n hn hn' hn''
  intro u hu
  have hh : dist (x+u) x < δ/2 := by rw [Real.dist_eq,add_sub_cancel_left];exact (lt_min_iff.mp hu).1
  obtain ⟨ha,hb,hc⟩ := ht (y:=x+u) (by linarith [dist_triangle (x+u) x y])
  have hv := hK.dist_le_mul _ hb _ ha'
  have he := hC.dist_le_mul _ hc _ hb'
  simp only [Real.dist_eq,add_sub_cancel_left] at he hv
  have hw := hn' _ hb
  rw [traceValue_eq hn] at hn''
  rw [Gfinite,point_angleOf (Ioo_subset_Icc_self ha),traceValue_eq hn] at hw
  have hbd : density n * (V n (x+u)-V n x) ≤ ε/8+(K:ℝ)*((C:ℝ)*|u|) := by
    linarith only [hw, hn'',le_abs_self (G (angleOf (x+u))-G (angleOf x)),hv,
      mul_le_mul_of_nonneg_left he (NNReal.coe_nonneg K)]
  rcases le_total (V n (x+u)-V n x) 0 with hv'|hv'
  · exact hv'.trans (by positivity)
  linarith only [hbd,mul_le_mul_of_nonneg_right (density_mem hn).1 hv']

theorem finite_lower (hl : TypicalJ) {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) (ht : Good x) :
    ∀ᶠ n in atTop, -2 ≤ V n x := by
  have hg : 0 ≤ G (angleOf x) := by
    rcases eq_or_ne (angleOf x) (1/2) with h|h
    · rw [h,G_half]
    exact (G_pos (angleOf_mem hx) h).le
  filter_upwards [eventually_ge_atTop 2,at_origin.eventually (lt_mem_nhds
    (show (-1:ℝ) < 0 by norm_num)),(actual hl hx ht).eventually
      (lt_mem_nhds (show (-1:ℝ)/8 < G (angleOf x) by linarith))] with n hn ho h
  change -1 < V n 0 at ho
  rw [traceValue_eq hn] at h
  by_contra! he
  nlinarith [(density_mem hn).1]

theorem majorant (hl : TypicalJ) {y : ℝ} (hy : y ∈ Ioo (-1:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x in 𝓝 y, Good x →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ u : ℝ,
      V n (x+u)-V n x ≤ ε + C*log (1+|u|) := by
  obtain ⟨δ,K,hδ,h1,hK,ht⟩ := near hl hy
  let a := log (2*(1+coarseRadius))+2
  have ha : 0 < a := by
    have h0 : 0 ≤ coarseRadius := by unfold coarseRadius; positivity
    have := log_nonneg (show 1 ≤ 2*(1+coarseRadius) by linarith)
    unfold a;linarith
  have hm := log_pos (show 1 < 1+δ by linarith)
  refine ⟨2*K+(1+a/log (1+δ)),by positivity,?_⟩
  filter_upwards [ht,isOpen_Ioo.eventually_mem hy] with x h hx hg ε hε
  filter_upwards [h hg ε hε,finite_lower hl hx hg,eventually_ge_atTop 2] with n hn hv hn'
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


end XXZ.Step70.Typical
end
