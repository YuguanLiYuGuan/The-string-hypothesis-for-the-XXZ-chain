import XXZ.PhaseFourLaw
import XXZ.PhaseFourShiftMove
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import XXZ.PhaseFourApplied

/-! A real interval of length 1 contains a point at which the
truncation loss stays bounded along a subsequence. The point may be
required to belong to any fixed set of full Lebesgue measure. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}

theorem min_bound_ae {a b r c : ℝ} (hab : a ≤ b) (hr : 0 < r) (hc : 0 < c)
    {P : ℕ → ℤ[X]} (hp : ∀ n, 0 < (P n).natDegree) (he : ∀ n, NoRealRoots (P n))
    {Good : ℝ → Prop} (hg : ∀ᵐ x : ℝ, Good x)
    (hh : ∀ x ∈ Ioc a b, Good x → ∀ᶠ i in atTop, c ≤ lossAvg (P i) r x) :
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
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hg] with x hx hxg
      apply tendsto_const_nhds.congr'
      filter_upwards [hh x hx hxg] with i hi
      exact (min_eq_left hi).symm
  have ha := le_of_tendsto' ht (b:=2*r) (fun i =>
    (integral_mono (μ:=m) (f:=F i) (g:=lossAvg (P i) r)
      ((continuous_const.min (hd i).1).intervalIntegrable a b).1
      ((hd i).1.intervalIntegrable a b).1 (fun _ => min_le_right ..)).trans (hd i).2.2)
  simpa [m,integral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    using ha


theorem anchor (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {Good : ℝ → Prop} (hg : ∀ᵐ x : ℝ, Good x) :
    ∃ x ∈ Ioo (-1:ℝ) 1, Good x ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : ℝ, Tendsto (fun i => potential (P (φ i)) x) atTop (𝓝 v) := by
  have h : ∃ x ∈ Ioc (-1/2:ℝ) (1/2), Good x ∧
      ∃ᶠ i in atTop, lossAvg (P i) 1 x < 3 := by
    by_contra! hn
    have ht : ∀ x ∈ Ioc (-1/2:ℝ) (1/2), Good x → ∀ᶠ i in atTop, 3 ≤ lossAvg (P i) 1 x := by
      intro x hx hxg
      simpa [Filter.Frequently] using hn x hx hxg
    have := min_bound_ae (by norm_num) one_pos (by norm_num) d.positive hr hg ht
    norm_num at this
  obtain ⟨x,hx,hgx,ht⟩ := h
  obtain ⟨φ,hφ,hf⟩ := extraction_of_frequently_atTop ht
  have hle : ∀ i, lossAvg (P (φ i)) 1 x ∈ Icc (0:ℝ) 3 :=
    fun i => ⟨(loss_control (d.positive _) (hr _) one_pos (le_refl x)).2.1 x,(hf i).le⟩
  obtain ⟨l,_,ψ,hψ,hl⟩ := isCompact_Icc.tendsto_subseq hle
  have hb := barrier_limit d x 0 one_pos le_rfl
  refine ⟨x,⟨by linarith [hx.1],by linarith [hx.2]⟩,hgx,φ ∘ ψ,hφ.comp hψ,(∫ z, barrier x 0 1 z ∂(μ:Measure ℂ))-l,?_⟩
  apply ((hb.comp (hφ.comp hψ).tendsto_atTop).sub hl).congr
  intro i
  simp only [Function.comp_apply,←cut_sub (d.positive _) (hr _)]
  rw [show barrier x 0 1 = fun z => log (max 1 (gap x z)) by funext z; simp [barrier]]
  simp only [cutAvg,sub_sub_cancel]

end XXZ.Step70.Relative
end

/-! Extend the lower logarithmic integral estimate to every point
by approximation inside the full-measure set, *before* removing
the cutoff in the logarithm. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}

theorem lower (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {Good : ℝ → Prop} (hg : ∀ᵐ x : ℝ, Good x)
    {x : ℝ} {H : ℝ → ℝ} (hc : ContinuousAt H x)
    (ht : ∀ᶠ y in 𝓝 x, Good y → Tendsto (fun n => potential (P n) y) atTop (𝓝 (H y))) :
    (∀ᵐ z ∂(μ : Measure ℂ), 0 < ‖2*(x:ℂ)-2*z‖) ∧
      Integrable (kernel x) (μ : Measure ℂ) ∧ H x ≤ U μ x := by
  let a := H x
  let f := fun z : ℂ => Real.exp (-a) * ‖2*(x:ℂ)-2*z‖
  have hf : Continuous f := by unfold f; fun_prop
  obtain ⟨C,hC,hfin,hu⟩ := d.bounded f hf
  have hnon (z : ℂ) : 0 ≤ f z := by unfold f; positivity
  have hcut (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
      0 ≤ ∫ z, Real.log (max r (f z)) ∂(μ : Measure ℂ) := by
    let F := cutLog f hf h0 (h1.le.trans hC)
    have heq : (∫ z, F z ∂(μ : Measure ℂ)) =
        ∫ z, Real.log (max r (f z)) ∂(μ : Measure ℂ) :=
      integral_congr_ae (hu.mono fun z hz => cutLog_eq hz)
    rw [←heq]
    let g := fun y => 1 + 2*|y-x| * exp (-a)/r
    have hg1 (y : ℝ) : 0 < g y := by unfold g; positivity
    let b := fun y => a + Real.log (g y)
    have hb : ContinuousAt b x := continuousAt_const.add
      ((show ContinuousAt g x by unfold g;fun_prop).log (hg1 x).ne')
    have hx : H x - b x = 0 := by simp [b,g,a]
    by_contra! hn
    have hh := (hc.sub hb).eventually (lt_mem_nhds
      (show (∫ z, F z ∂(μ : Measure ℂ)) < H x - b x by rwa [hx]))
    obtain ⟨S,hS,hopen,hxS⟩ := mem_nhds_iff.mp (ht.and hh)
    obtain ⟨y,hg',hy⟩ := (Measure.dense_of_ae hg).exists_mem_open hopen ⟨x,hxS⟩
    have hty := (hS hy).1 hg'
    apply (not_le.mpr (hS hy).2)
    apply le_of_tendsto_of_tendsto (hty.sub_const (b y)) (d.integrals F)
    refine Eventually.of_forall fun n => ?_
    have hp : P n ≠ 0 := fun he => by simpa [he] using d.positive n
    have hd : 0 < ((P n).natDegree:ℝ) := by exact_mod_cast d.positive n
    dsimp only
    rw [potential_eq hp (hr n),rootAvg,div_sub' hd.ne']
    apply div_le_div_of_nonneg_right _ hd.le
    rw [← nsmul_eq_mul,← card_roots_polyC,←Multiset.sum_replicate,←Multiset.map_const',
      ←Multiset.sum_map_sub]
    apply Multiset.sum_map_le_sum_map
    intro z hz
    have hpz := rootPositive (hr n) y z hz
    unfold F
    rw [cutLog_eq (hfin n z hz)]
    let u := max r (f (z/2))
    have hr' : r ≤ u := le_max_left _ _
    have hi : exp (-a)*gap y (z/2) ≤ g y*u := by
      have he := gap_shift (x:=y) (y:=x) (K:=|y-x|) (r:=1) (by simp) (z/2)
      have hm := mul_le_mul_of_nonneg_left he (exp_pos (-a)).le
      have hl : exp (-a)*gap x (z/2) ≤ u := le_max_right _ _
      have ht' := mul_le_mul_of_nonneg_left hr'
        (show 0 ≤ 2*|y-x| * exp (-a)/r by positivity)
      unfold g
      rw [add_mul,one_mul]
      rw [div_mul_cancel₀ _ h0.ne'] at ht'
      linarith
    have he := Real.log_le_log (mul_pos (exp_pos (-a)) hpz) hi
    rw [Real.log_mul (exp_pos _).ne' hpz.ne',Real.log_exp,
      Real.log_mul (hg1 y).ne' (h0.trans_le hr').ne'] at he
    change _ - (a + log (g y)) ≤ log u
    linarith
  obtain ⟨hne,hi,hb⟩ := log_of_truncated _ f hf hnon C hC hu hcut
  have hpos : ∀ᵐ z ∂(μ : Measure ℂ), 0 < ‖2*(x:ℂ)-2*z‖ := by
    filter_upwards [hne] with z hz
    exact lt_of_le_of_ne (norm_nonneg _) (right_ne_zero_of_mul hz).symm
  have he : (fun z => Real.log (f z) + a) =ᵐ[(μ : Measure ℂ)] kernel x := by
    filter_upwards [hpos] with z hz
    unfold f kernel
    rw [Real.log_mul (Real.exp_pos _).ne' hz.ne',Real.log_exp]
    ring
  refine ⟨hpos,(hi.add (integrable_const a)).congr he,?_⟩
  rw [U,←integral_congr_ae he,integral_add hi (integrable_const _),integral_const,
    probReal_univ,one_smul]
  exact le_add_of_nonneg_left hb

end XXZ.Step70.Relative
end

/-! Recover the continuous potential from convergence almost
everywhere, including its values at the rational angles. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}
theorem upper (d : RootLimit P μ) (hr : ∀ n, NoRealRoots (P n))
    {Good : ℝ → Prop} (hg : ∀ᵐ x : ℝ, Good x)
    {x : ℝ} {H : ℝ → ℝ} (hc : ContinuousAt H x)
    (ht : ∀ᶠ y in 𝓝 x, Good y → Tendsto (fun n => potential (P n) y) atTop (𝓝 (H y))) :
    U μ x ≤ H x := by
  obtain ⟨hn,hi,_⟩ := lower d hr hg hc ht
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
  have hle := min_bound_ae (a:=x) (b:=x+K*r) (le_add_of_nonneg_right (by positivity))
    hr0 hc0 d.positive hr hg
  have hle' : (x+K*r-x)*c ≤ 2*r := by
    apply hle
    intro y hy hgy
    have hs : |x-y| ≤ K*r := abs_le.mpr ⟨by linarith [hy.2],by linarith [hy.1,mul_pos hk hr0]⟩
    obtain ⟨h3,h4⟩ := hsmall (y:=y) (by rw [dist_comm,Real.dist_eq]; exact hs.trans_lt h₂)
    filter_upwards [(barrier_limit d x K hr0 hr1).eventually (lt_mem_nhds h₁),
      (h3 hgy).eventually (gt_mem_nhds h4)] with i hu hv
    have hl : rootAvg (P i) (barrier x K r) ≤ cutAvg (P i) r y := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      apply Multiset.sum_map_le_sum_map
      exact fun z _ => log_le_log (lt_max_of_lt_left hr0) (max_le_max le_rfl (gap_shift hs _))
    rw [←cut_sub (d.positive i) (hr i)]
    change H x+3*c < rootAvg (P i) (barrier x K r) at hu
    change potential (P i) y < H x+c at hv
    linarith
  nlinarith [congrArg (fun t => t*r) hk']

end XXZ.Step70.Relative
end

/-! A real point sampled in the Δ coordinate automatically avoids
all sufficiently large angle grids at scale exp(-n). -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}
open Near Shift
open scoped ENNReal

def bad (n : ℕ) : Set ℝ := ⋃ z ∈ grid n,
  Ioo (z/2 - exp (-(n:ℝ))/2) (z/2 + exp (-(n:ℝ))/2)

theorem card_grid (n : ℕ) : (grid n).card ≤ (n+1)*n := by
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _ ∈ Finset.range (n+1), n := by
      refine Finset.sum_le_sum fun s hs => ?_
      apply Finset.card_image_le.trans
      apply (Finset.card_filter_le _ _).trans
      rw [Nat.card_Ico]
      have := Finset.mem_range.mp hs
      omega
    _ = _ := by simp

theorem small_bad (n : ℕ) :
    volume (bad n) ≤ ENNReal.ofReal (((n:ℝ)^2 + n) * exp (-(n:ℝ))) := by
  let v := exp (-(n:ℝ))
  refine (measure_biUnion_finset_le (grid n) (fun z => Ioo (z/2-v/2) (z/2+v/2))).trans ?_
  calc
    _ = ∑ _ ∈ grid n, ENNReal.ofReal v := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Real.volume_Ioo,show z/2+v/2-(z/2-v/2)=v by ring]
    _ = ENNReal.ofReal ((grid n).card*v) := by
      rw [Finset.sum_const,nsmul_eq_mul,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
      rw [show (n:ℝ)^2+n = (n+1:ℝ)*n by ring]
      exact_mod_cast card_grid n

def Good (x : ℝ) : Prop := x ∈ Ioo (-1:ℝ) 1 →
  Irrational (angleOf x) ∧ ∀ᶠ n : ℕ in atTop, Avoids n (exp (-(n:ℝ))) (2*x)

theorem good_ae : ∀ᵐ x : ℝ, Good x := by
  have hs : Summable (fun n : ℕ => ((n:ℝ)^2+n) * exp (-(n:ℝ))) := by
    simpa [add_mul] using
      (Real.summable_pow_mul_exp_neg_nat_mul 2 one_pos).add
      (Real.summable_pow_mul_exp_neg_nat_mul 1 one_pos)
  have he := ae_eventually_notMem (s:=bad) (μ:=volume)
    (ne_top_of_le_ne_top hs.tsum_ofReal_ne_top (tsum_le_tsum small_bad))
  filter_upwards [he,(Set.countable_range fun q : ℚ => point (q:ℝ)).ae_notMem volume]
    with x h1 h2
  intro hx
  constructor
  · rintro ⟨q,hq⟩
    exact h2 ⟨q,by dsimp only;rw [hq,point_angleOf (Ioo_subset_Icc_self hx)]⟩
  have hz := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [h1,hz.eventually (gt_mem_nhds (show 0 < 2*x+2 by linarith [hx.1])),
    hz.eventually (gt_mem_nhds (show 0 < 2-2*x by linarith [hx.2]))] with n hn h3 h4
  change exp (-(n:ℝ)) < _ at h3 h4
  refine ⟨by linarith,by linarith,?_⟩
  intro z h
  by_contra! hh
  obtain ⟨hl,hr⟩ := abs_lt.mp hh
  exact hn (mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨h,by constructor <;> linarith⟩⟩)

end XXZ.Step70.Relative
end

/-! Only differences of normalized logarithms at generic fixed
points are required for full real support. No calibration at a
root of unity or separation estimate near the real line is used. -/
noncomputable section
open Set MeasureTheory Filter Real Polynomial
open scoped Topology
namespace XXZ.Step70.Relative
open Arithmetic

variable {μ : ProbabilityMeasure ℂ} {P : ℕ → ℤ[X]}
open Angles

def PairLimit : Prop := ∀ x ∈ Ioo (-1:ℝ) 1, Good x → ∀ y ∈ Ioo (-1:ℝ) 1, Good y →
  Tendsto (fun n => traceValue n x - traceValue n y) atTop
    (𝓝 (G (angleOf x) - G (angleOf y)))

theorem transfer (h : PairLimit) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {q v x : ℝ} (hq : Tendsto (density ∘ j) atTop (𝓝 q))
    (hx : x ∈ Ioo (-1:ℝ) 1) (hg : Good x)
    (hv : Tendsto (fun n => V (j n) x) atTop (𝓝 v)) :
    ∀ y ∈ Ioo (-1:ℝ) 1, Good y → Tendsto (fun n => V (j n) y) atTop
      (𝓝 ((G (angleOf y) + (q*v-G (angleOf x)))/q)) := by
  intro y hy hgy
  apply scaled_limit hj hq
  have ht : Tendsto (fun n => traceValue (j n) x) atTop (𝓝 (q*v)) := by
    have hh := hq.mul (hv.sub (at_origin.comp hj))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards [hj.eventually (eventually_ge_atTop 2)] with i hi
    exact (traceValue_eq hi _).symm
  have he := ((h y hy hgy x hx hg).comp hj).add ht
  rw [show G (angleOf y) - G (angleOf x) + q*v =
    G (angleOf y) + (q*v-G (angleOf x)) by ring] at he
  simpa only [Function.comp_def,sub_add_cancel] using he

theorem identity (h : PairLimit) {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    {q : ℝ} (ht : Tendsto (fun k => density (j k+2)) atTop (𝓝 q)) :
    ∃ b : ℝ, PotentialIdentity μ q (fun a => G a + b) := by
  have hneq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8)
    (isClosed_Icc.mem_of_tendsto ht (Eventually.of_forall fun k => density_mem (by omega))).1
  have hnr := fun k : ℕ => xxzPoly_noReal (j k+2)
  obtain ⟨x,hx,hg,φ,hφ,v,hv⟩ := anchor (all_limits hj hw).rootLimit hnr good_ae
  let b := q*v - G (angleOf x)
  let H := fun y => (G (angleOf y) + b)/q
  have hj' : Tendsto (fun k => j k+2) atTop atTop := tendsto_atTop_mono (fun _ => by omega) hj
  have he := transfer h (hj'.comp hφ.tendsto_atTop) (ht.comp hφ.tendsto_atTop) hx hg hv
  have hd := (all_limits (j:=j ∘ φ) (hj.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop)).rootLimit
  have hr := fun k : ℕ => xxzPoly_noReal (j (φ k)+2)
  refine ⟨b,?_⟩
  intro a ha
  have hp := point_mem ha
  have hc : ContinuousAt H (point a) :=
    (((continuousOn_G.continuousAt (isOpen_Ioo.mem_nhds (angleOf_mem hp))).comp
      (show ContinuousAt angleOf (point a) from (continuous_arccos.div_const _).continuousAt)).add
        continuousAt_const).div_const _
  obtain ⟨_,hi,hlo⟩ := lower hd hr good_ae hc ((isOpen_Ioo.eventually_mem hp).mono he)
  have hup := upper hd hr good_ae hc ((isOpen_Ioo.eventually_mem hp).mono he)
  have hh : H (point a) = (G a + b) / q := by
    unfold H
    rw [angleOf_point (Ioo_subset_Icc_self ha)]
  exact ⟨hi,by rw [le_antisymm hup hlo,hh,mul_div_cancel₀ _ hneq.ne']⟩

theorem segment (h : PairLimit) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
    (μ : ProbabilityMeasure ℂ) (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ)) :
    Segment μ := by
  have he (k : ℕ) : density (j k+2) ∈ Icc (1/8:ℝ) 8 := density_mem (by omega)
  obtain ⟨q,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq he
  obtain ⟨b,hb⟩ := identity h (j:=j ∘ φ) (hj.comp hφ.tendsto_atTop) (hw.comp hφ.tendsto_atTop) ht
  apply support_of_identity hb
  intro a ha hd
  apply corners_G a ha
  have hfn : (fun y => (G y+b)-b) = G := funext fun _ => add_sub_cancel_right _ _
  have hd' : DifferentiableAt ℝ (fun y => (G y+b)-b) (a:ℝ) := hd.sub_const b
  rwa [hfn] at hd'

theorem orders (h : PairLimit) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc (-1:ℝ) 1,
      c * (Step33.dimR n * (n:ℝ)^2) ≤ localOrder n x r :=
  uniform_orders (segment h) hr

end XXZ.Step70.Relative
end
