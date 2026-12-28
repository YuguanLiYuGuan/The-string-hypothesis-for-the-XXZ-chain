import XXZ.PhaseFourLoss
import XXZ.PhaseFourThermal

/-! Step 70, potential §3. Integrate only the nonnegative truncation
losses on a fixed interval. No integrability premise on the limiting law. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70
open Arithmetic
def cutAvg (p : ℤ[X]) (r x : ℝ) :=
  rootAvg p (fun z => log (max r (gap x z)))
def lossAvg (p : ℤ[X]) (r x : ℝ) := rootAvg p (loss r x)

theorem cut_sub {p : ℤ[X]} (hp : 0 < p.natDegree) (hr : NoRealRoots p)
    (r x : ℝ) : cutAvg p r x - potential p x = lossAvg p r x := by
  rw [potential_eq (fun e => by simp [e] at hp) hr,cutAvg,lossAvg,rootAvg,
    rootAvg,rootAvg,←sub_div,← Multiset.sum_map_sub]
  rfl

private theorem add_loss {r : ℝ} (hr : 0 < r) (s : Multiset ℂ)
    (h : ∀ z ∈ s, z.im ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    let F := fun x => (s.map (fun z => loss r x z)).sum
    Continuous F ∧ (∀ x, 0 ≤ F x) ∧
      (∫ x in Ioc a b, F x) ≤ (s.card:ℝ)*(2*r) := by
  induction s using Multiset.induction_on with
  | empty => simp; exact continuous_const
  | cons z s ih =>
    have hz := h z (Multiset.mem_cons_self _ _)
    obtain ⟨hc,hn,hi⟩ := ih (fun y hy => h _ (Multiset.mem_cons_of_mem hy))
    simp only [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨(loss_cont hz r).add hc,fun x => add_nonneg (loss_nonneg hz x r) (hn x),?_⟩
    rw [integral_add ((loss_cont hz r).intervalIntegrable a b).1
      (hc.intervalIntegrable a b).1]
    linarith only [loss_integral hz hr hab,hi]

theorem loss_control {p : ℤ[X]} (hp : 0 < p.natDegree) (he : NoRealRoots p)
    {r : ℝ} (hr : 0 < r) {a b : ℝ} (hab : a ≤ b) :
    Continuous (lossAvg p r) ∧ (∀ x, 0 ≤ lossAvg p r x) ∧
      (∫ x in Ioc a b, lossAvg p r x) ≤ 2*r := by
  have hne (z : ℂ) (hz : z ∈ (polyC p).roots.map (·/2)) : z.im ≠ 0 := by
    obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
    simpa using div_ne_zero (he _ hw) (by norm_num : (2:ℝ) ≠ 0)
  obtain ⟨hc,hn,hi⟩ := add_loss hr _ hne hab
  simp only [Multiset.map_map,Function.comp_def,Multiset.card_map,card_roots_polyC] at hc hn hi
  have hpos : 0 < (p.natDegree : ℝ) := by exact_mod_cast hp
  refine ⟨hc.div_const _,fun x => div_nonneg (hn x) hpos.le,?_⟩
  unfold lossAvg rootAvg
  rw [integral_div,div_le_iff₀ hpos,mul_comm (2*r)]
  exact hi

theorem min_bound {a b r c : ℝ} (hab : a ≤ b) (hr : 0 < r) (hc : 0 < c)
    {P : ℕ → ℤ[X]} (hp : ∀ n, 0 < (P n).natDegree) (he : ∀ n, NoRealRoots (P n))
    (hh : ∀ x ∈ Ioc a b, ∀ᶠ i in atTop, c ≤ lossAvg (P i) r x) :
    (b-a) * c ≤ 2*r := by
  have hd i := loss_control (hp i) (he i) hr hab
  let F := fun i x => min c (lossAvg (P i) r x)
  let m : Measure ℝ := volume.restrict (Ioc a b)
  have hm : IsFiniteMeasure m := by unfold m; infer_instance
  have ht : Tendsto (fun i => ∫ x, F i x ∂m) atTop (𝓝 (∫ _ : ℝ, c ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => c)
      (fun i => (continuous_const.min (hd i).1).aestronglyMeasurable) (integrable_const _)
    · intro i
      refine ae_of_all _ (fun x => ?_)
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min hc.le ((hd i).2.1 x))]
      exact min_le_left _ _
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hh x hx] with i hi
      exact (min_eq_left hi).symm
  have ha := le_of_tendsto' ht (b:=2*r) (fun i =>
    (integral_mono (μ:=m) (f:=F i) (g:=lossAvg (P i) r)
      ((continuous_const.min (hd i).1).intervalIntegrable a b).1
      ((hd i).1.intervalIntegrable a b).1 (fun _ => min_le_right ..)).trans (hd i).2.2)
  simpa [m,integral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    using ha

end XXZ.Step70

/-! Step 70, potential §3. If logarithmic averages converge pointwise
to a continuous function, the reverse comparison follows by integrating
bounded truncation errors on very short fixed intervals. -/
noncomputable section
open MeasureTheory Filter Set Real Polynomial
open scoped Topology
namespace XXZ.Step70
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}

theorem gap_shift {x y K r : ℝ} (h : |x-y| ≤ K*r) (z : ℂ) :
    gap x z - 2*K*r ≤ gap y z := by
  have ht := dist_triangle (2*(x:ℂ)) (2*(y:ℂ)) (2*z)
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm] at ht
  rw [←mul_sub (2:ℂ) (x:ℂ) (y:ℂ),norm_mul (2:ℂ) ((x:ℂ)-(y:ℂ)),Complex.norm_ofNat,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs] at ht
  unfold gap
  linarith

def barrier (x K r : ℝ) (z : ℂ) := log (max r (gap x z - 2*K*r))

theorem barrier_tendsto (x : ℝ) {K : ℝ} (hK : 0 < K)
    (hn : ∀ᵐ z ∂(μ : Measure ℂ), 0 < gap x z)
    (hi : Integrable (kernel x) (μ : Measure ℂ)) :
    Tendsto (fun n : ℕ => ∫ z, barrier x K (1/((n:ℝ)+1)) z ∂(μ : Measure ℂ))
      atTop (𝓝 (U μ x)) := by
  have hc : 1 < 1+2*K := by linarith
  have hpos : 0 < 1+2*K := by linarith
  refine tendsto_integral_of_dominated_convergence (fun z => ‖kernel x z‖ + log (1+2*K))
    (fun n => (show Measurable (barrier x K (1/((n:ℝ)+1))) by
      unfold barrier gap; fun_prop).aestronglyMeasurable)
    (hi.norm.add (integrable_const _)) ?_ ?_
  · intro n
    let r := 1/((n:ℝ)+1)
    have hr : 0 < r := by unfold r; positivity
    have he : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
    filter_upwards [hn] with z hz
    let w := max r (gap x z-2*K*r)
    have hw : 0 < w := lt_max_of_lt_left hr
    have hd : gap x z ≤ w*(1+2*K) := by
      have h₁ : r ≤ w := le_max_left .. 
      have h₂ : gap x z-2*K*r ≤ w := le_max_right ..
      nlinarith
    have hlog := log_le_log hz hd
    rw [log_mul hw.ne' hpos.ne'] at hlog
    change ‖log w‖ ≤ ‖log (gap x z)‖ + _
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_le]
    refine ⟨by linarith [neg_le_abs (log (gap x z))],?_⟩
    have ht : w ≤ max 1 (gap x z) :=
      max_le_max he (sub_le_self _ (by positivity))
    have hlog' := log_le_log hw ht
    have := log_nonneg hc.le
    rcases le_total 1 (gap x z) with ht'|ht'
    · rw [max_eq_right ht'] at hlog'
      linarith [le_abs_self (log (gap x z))]
    · rw [max_eq_left ht', log_one] at hlog'
      linarith [abs_nonneg (log (gap x z))]
  · filter_upwards [hn] with z hz
    have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hd := ht.max ((ht.const_mul (2*K)).const_sub (gap x z))
    rw [mul_zero,sub_zero,max_eq_right hz.le] at hd
    exact hd.log hz.ne'

theorem barrier_limit (d : RootLimit P μ) (x K : ℝ) {r : ℝ} (hr : 0 < r) (he : r ≤ 1) :
    Tendsto (fun n => rootAvg (P n) (barrier x K r)) atTop
      (𝓝 (∫ z, barrier x K r z ∂(μ : Measure ℂ))) := by
  let f := fun z => gap x z - 2*K*r
  have hf : Continuous f := by unfold f gap; fun_prop
  obtain ⟨C,hC,hb,ha⟩ := d.bounded f hf
  let F := cutLog f hf hr (he.trans hC)
  have h := d.integrals F
  have e : (∫ z, F z ∂(μ : Measure ℂ)) = ∫ z, barrier x K r z ∂(μ : Measure ℂ) :=
    integral_congr_ae (ha.mono fun _ hz => cutLog_eq hz)
  rw [e] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  unfold rootAvg
  congr 2
  exact Multiset.map_congr rfl fun z hz => cutLog_eq (hb n z hz)

theorem upper_integral (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {x : ℝ} {H : ℝ → ℝ} (hc : ContinuousAt H x)
    (ht : ∀ᶠ y in 𝓝 x, Tendsto (fun n => potential (P n) y) atTop (𝓝 (H y))) :
    U μ x ≤ H x := by
  obtain ⟨hn,hi,_⟩ := lower_integral d hr ht.self_of_nhds
  by_contra! hh
  let c := (U μ x-H x)/4
  have hc0 : 0 < c := by unfold c; linarith
  let K := 3/c
  have hk : 0 < K := by unfold K; positivity
  have hk' : K*c = 3 := div_mul_cancel₀ _ hc0.ne'
  obtain ⟨δ,hδ,hsmall⟩ := Metric.eventually_nhds_iff.mp
    (ht.and (hc.eventually (gt_mem_nhds (show H x < H x+c by linarith))))
  have hB := barrier_tendsto x hk hn hi
  have h1 : H x+3*c < U μ x := by unfold c; linarith
  have h2 := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K)
  rw [mul_zero] at h2
  obtain ⟨m,h₁,h₂⟩ := ((hB.eventually (lt_mem_nhds h1)).and (h2.eventually (gt_mem_nhds hδ))).exists
  let r := 1/((m:ℝ)+1)
  have hr0 : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := by unfold r; rw [one_div]; exact inv_le_one_of_one_le₀ (by simp)
  have hle := min_bound (a:=x) (b:=x+K*r) (le_add_of_nonneg_right (by positivity))
    hr0 hc0 d.positive hr
  have hle' : (x+K*r-x)*c ≤ 2*r := by
    apply hle
    intro y hy
    have hs : |x-y| ≤ K*r := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1,mul_pos hk hr0]⟩
    obtain ⟨h3,h4⟩ := hsmall (y:=y) (by rw [dist_comm,Real.dist_eq]; exact hs.trans_lt h₂)
    filter_upwards [(barrier_limit d x K hr0 hr1).eventually (lt_mem_nhds h₁),
      h3.eventually (gt_mem_nhds h4)] with i hu hv
    have hl : rootAvg (P i) (barrier x K r) ≤ cutAvg (P i) r y := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Multiset.sum_map_le_sum_map
      exact fun z _ => log_le_log (lt_max_of_lt_left hr0) (max_le_max le_rfl (gap_shift hs _))
    rw [←cut_sub (d.positive i) (hr i)]
    change H x+3*c < rootAvg (P i) (barrier x K r) at hu
    change potential (P i) y < H x+c at hv
    linarith
  nlinarith [congrArg (fun t => t*r) hk']

end XXZ.Step70

