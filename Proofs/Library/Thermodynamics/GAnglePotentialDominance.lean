import XXZ.PhaseFourGAnglePotentialTruncate
import XXZ.PhaseFourLineCut
import XXZ.PhaseFourGAngleGapOmitted
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import XXZ.PhaseFourGAngleRoucheRows

/-! Step 70, step70_fusion.md §6. The first-coordinate marginal
is bounded by a constant times Lebesgue measure. This gives a
uniform truncation estimate for the limiting potential. -/
noncomputable section
open Set Metric Real Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Angles.Potential
open Assignment Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

variable {μ : Measure Cylinder} {C : ℝ≥0} {R : ℝ}

theorem remainder_sub (p z : Cylinder) :
    remainder (p-z) = Angular.remainder (p.1-z.1) (p.2-z.2) :=
  remainder_pi _ _

theorem U_eq_angular (μ : Measure Cylinder) (x : ℝ) (θ : CircleAngle) :
    U μ x θ = Angular.U μ x θ := by
  unfold U Angular.U
  simp only [remainder_sub]

theorem error_majorant {c : ℝ≥0} (hμ : Angular.shadow μ c)
    (hr : 0 < R) (x : ℝ) :
    Integrable (fun z => logMinus ((x-z.1)/R)) μ ∧
      (∫ z, logMinus ((x-z.1)/R) ∂μ) ≤ (c:ℝ)*(R*singularityIntegral) := by
  have hi := logMinus_integrable.comp_div hr.ne'
  refine ⟨hμ.shift hi x,?_⟩
  have hb := hμ.bound hi (Eventually.of_forall fun y => logMinus_nonneg (y/R)) x
  rw [Measure.integral_comp_div,abs_of_pos hr,smul_eq_mul] at hb
  exact hb

theorem pointwise_cut (hr : 0 < R) (hR : R ≤ 1) {p z : Cylinder} (hne : p.1 ≠ z.1) :
    ‖remainder (p-z)-truncated R (p-z)‖ ≤ logMinus ((p.1-z.1)/R) := by
  have hu : p-z ≠ 0 := sub_ne_zero.mpr (fun h => hne (congrArg Prod.fst h))
  obtain ⟨h1,h2⟩ := truncated_error hr hR hu
  rw [Real.norm_eq_abs,abs_of_nonneg h1]
  apply h2.trans
  have hd : |p.1-z.1| ≤ ‖p-z‖ := by
    rw [Prod.norm_def]
    exact le_max_of_le_left (by rw [Prod.fst_sub,Real.norm_eq_abs])
  rw [logMinus,abs_div,abs_of_pos hr,← log_inv,inv_div,logCut]
  exact max_le_max (log_le_log (div_pos hr (norm_pos_iff.mpr hu))
    (div_le_div_of_nonneg_left hr.le (abs_pos.mpr (sub_ne_zero.mpr hne)) hd)) le_rfl

theorem limit_truncation [IsFiniteMeasure μ] (hμ : Angular.shadow μ C)
    (hr : 0 < R) (hR : R ≤ 1) (p : Cylinder) :
    |truncatedU R μ p - U μ p.1 p.2| ≤ (C:ℝ)*(R*singularityIntegral)/2 := by
  obtain ⟨hi,hb⟩ := error_majorant hμ hr p.1
  let g (z : Cylinder) := remainder (p-z)-truncated R (p-z)
  have he : ∀ᵐ z ∂μ, ‖g z‖ ≤ logMinus ((p.1-z.1)/R) := by
    filter_upwards [hμ.not_eq p.1] with z hz
    exact pointwise_cut hr hR hz
  have ht := truncated_integrable hr μ p
  have hu : Integrable (fun z => remainder (p-z)) μ := by
    simp only [remainder_sub]
    exact hμ.int p.1 p.2
  have hv := (norm_integral_le_of_norm_le hi he).trans hb
  unfold g at hv
  rw [integral_sub hu ht,Real.norm_eq_abs,abs_le] at hv
  rw [truncatedU,U,Prod.mk.eta,abs_le]
  constructor <;> linarith

theorem U_continuous [IsFiniteMeasure μ] (hμ : Angular.shadow μ C) :
    UniformContinuous (fun p : Cylinder => U μ p.1 p.2) := by
  refine Metric.uniformContinuous_iff.mpr fun ε hε => ?_
  have h0 : Tendsto (fun R : ℝ => (C:ℝ)*(R*singularityIntegral)/2) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero,zero_div] using
      ((ht.mul_const singularityIntegral).const_mul (C:ℝ)).div_const 2
  have h1 : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
  have h2 : ∀ᶠ R : ℝ in 𝓝[>] 0, R < 1 :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
  obtain ⟨R,hr,hR,h3⟩ := (h1.and (h2.and
    (h0.eventually_lt_const (show 0 < ε/4 by positivity)))).exists
  have hh (p : Cylinder) : dist (truncatedU R μ p) (U μ p.1 p.2) < ε/4 := by
    rw [Real.dist_eq]
    exact (limit_truncation hμ hr hR.le p).trans_lt h3
  have hm : 0 < μ.real univ+1 := by positivity
  obtain ⟨δ,hδ,hd⟩ := truncated_equicontinuous hr hm (show 0 < ε/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro p q hpq
  have h4 := hd p q hpq μ inferInstance (by linarith)
  refine (dist_triangle _ (truncatedU R μ p) _).trans_lt ?_
  rw [dist_comm (U μ p.1 p.2)]
  linarith [hh p,hh q,dist_triangle (truncatedU R μ p) (truncatedU R μ q) (U μ q.1 q.2)]

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Set Metric Real Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Angles.Potential
open Assignment Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

/-- The test point is outside the enlarged discs and stays at least
the minimum radius away from all atoms. -/
def Uncovered (s : Multiset Cylinder) (n : ℕ) (R : ℝ) (p : Cylinder) : Prop :=
  (∀ i, minRadius n ≤ dist (atom s i) p) ∧
  ∃ B : Finset (Cylinder × ℝ),
    (∀ d ∈ exceptionalDiscs Finset.univ (atom s) n R, ∃ b ∈ B,
      closedBall d.1 d.2 ⊆ closedBall b.1 (5*b.2)) ∧
    ∀ b ∈ B, p ∉ closedBall b.1 (5*b.2)

theorem uncovered_uniform {s : ℕ → Multiset Cylinder} {ν : FiniteMeasure Cylinder}
    (hw : Tendsto (fun n => empirical n (s n)) atTop (𝓝 ν))
    {C : ℝ≥0} (hν : Angular.shadow ν C)
    {K : Set Cylinder} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ p ∈ K, Uncovered (s n) n R p →
      |U (empirical n (s n)) p.1 p.2-U ν p.1 p.2| < ε := by
  let M := (ν:Measure Cylinder).real univ+1
  have hm : Tendsto (fun n => (empirical n (s n):Measure Cylinder).real univ) atTop
      (𝓝 ((ν:Measure Cylinder).real univ)) :=
    (NNReal.continuous_coe.tendsto ν.mass).comp ((FiniteMeasure.continuous_mass.tendsto ν).comp hw)
  have hM : (ν:Measure Cylinder).real univ < M := lt_add_one _
  have hp := lt_of_le_of_lt (measureReal_nonneg (μ:=(ν:Measure Cylinder)) (s:=univ)) hM
  have ht : Tendsto (fun R : ℝ => (C:ℝ)*(R*singularityIntegral)) (𝓝[>] 0) (𝓝 0) := by
    have ht' : Tendsto (fun R : ℝ => R) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [zero_mul,mul_zero] using (ht'.mul_const singularityIntegral).const_mul (C:ℝ)
  have he : 0 < ε/2 := half_pos hε
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (exp_pos (-2))),
    ht.eventually_lt_const he,
    (tendsto_log_nhdsGT_zero.const_div_atBot (-1)).eventually_lt_const he]
    with R hR h1 h2 h3
  have hr : 0 < R := hR
  have hr' : R ≤ exp (-2) := (show R < exp (-2) from h1).le
  have h4 := truncated_weak_uniform hw hr hp (hm.eventually_le_const hM) hM.le hK
  have h5 : Tendsto (fun n : ℕ => minRadius n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using minRadius_power_limit 0
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h4 _ he,h5.eventually_le_const hr,
    eventually_gt_atTop 0] with n hn hmin hn' p hpk hu
  obtain ⟨hd,B,hb,hp'⟩ := hu
  have hv := finite_truncation hn' hmin hr' hb hp' hd
  have hs := limit_truncation hν hr (hr'.trans (exp_le_one_iff.mpr (by norm_num))) p
  have hh := hn p hpk
  rw [Real.dist_eq,abs_lt] at hh
  rw [abs_le] at hv hs
  rw [abs_lt]
  constructor <;> linarith

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_fusion.md (15) and step70_assignment.md §3.
Transfer a strict order of limiting potentials on the relevant
finite subsegments to an exponential estimate for the actual terms
on the part of the strip outside the enlarged discs. -/
noncomputable section
open Real Set MeasureTheory Filter Metric Polynomial
open scoped Topology ENNReal NNReal
namespace XXZ.Step70.Angles.Potential
open Fusion Harmonic Contour
attribute [local instance] XXZ.Step70.Harmonic.period

variable {μ : Measure Cylinder} {ν : FiniteMeasure Cylinder} {P : ℕ → ℂ[X]}
  {l M α ε : ℝ} {C : ℝ≥0}

def Usable (s : Multiset Cylinder) (n : ℕ) (R x a : ℝ) (θ : CircleAngle) : Prop :=
  Uncovered s n R (x,θ-((π*a:ℝ):CircleAngle)) ∧
    Uncovered s n R (x,θ+((π*a:ℝ):CircleAngle))

theorem value_uniform (hl : 0 < l) (M : ℝ) (hε : 0 < ε)
    (hw : Tendsto (fun n => empirical n (lifts (P n))) atTop (𝓝 ν))
    (hν : Angular.shadow ν C) :
    ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop, ∀ x ∈ Icc l M,
      ∀ (a : ℝ) (θ : CircleAngle), Usable (lifts (P n)) n R x a θ →
        |value n (empirical n (lifts (P n))) x a θ - level ν x a θ| < ε := by
  have hK : IsCompact (Icc l M ×ˢ (univ:Set CircleAngle)) := isCompact_Icc.prod isCompact_univ
  have he : 0 < ε/3 := by positivity
  filter_upwards [uncovered_uniform hw hν hK he] with R hR
  filter_upwards [hR,source_uniform hl he] with n hn hu x hx a θ ht
  have h1 := hn _ ⟨hx,mem_univ _⟩ ht.1
  have h2 := hn _ ⟨hx,mem_univ _⟩ ht.2
  have h3 := hu x hx θ
  simp only [abs_lt] at h1 h2 h3
  unfold value level
  exact abs_lt.mpr ⟨by linarith,by linarith⟩


theorem level_continuous [IsFiniteMeasure μ] (hl : 0 < l) (M : ℝ)
    (hμ : Angular.shadow μ C) :
    ContinuousOn (fun p : ℝ × Cylinder => level μ p.2.1 p.1 p.2.2)
      (univ ×ˢ (Icc l M ×ˢ univ)) := by
  have hu := (U_continuous hμ).continuous
  have h₁ : Continuous (fun p : ℝ × Cylinder => (p.2.1,p.2.2-((π*p.1:ℝ):CircleAngle))) := by
    fun_prop
  have h₂ : Continuous (fun p : ℝ × Cylinder => (p.2.1,p.2.2+((π*p.1:ℝ):CircleAngle))) := by
    fun_prop
  refine ContinuousOn.sub (ContinuousOn.sub ?_ (hu.comp h₁).continuousOn) (hu.comp h₂).continuousOn
  refine ContinuousOn.log (by fun_prop) ?_
  intro p hp
  exact (half_pos (sub_pos.mpr ((cos_le_one _).trans_lt
    (one_lt_cosh.mpr (hl.trans_le hp.2.1.1).ne')))).ne'

variable {t : Contour.Extension α}

def heights (t : Contour.Extension α) (μ : Measure Cylinder) (i : ℕ) (x : ℝ) :=
  level μ x α ((Phase.evalAngle t α i:ℝ):CircleAngle)

theorem heights_continuous [IsFiniteMeasure μ] (hl : 0 < l) (M : ℝ)
    (hμ : Angular.shadow μ C)
    (t : Contour.Extension α) (i : ℕ) : ContinuousOn (heights t μ i) (Icc l M) := by
  let f := fun x : ℝ => (α,x,((Phase.evalAngle t α i:ℝ):CircleAngle))
  exact (level_continuous hl M hμ).comp (f:=f) (by unfold f; fun_prop)
    (fun _ hx => ⟨mem_univ _,hx,mem_univ _⟩)

theorem finite_gap {H : ℕ → ℝ} {V : ℕ → ℝ → ℝ} {R : ℕ} (hl : l ≤ M)
    (hc : ∀ i, ContinuousOn (V i) (Icc l M))
    (ho : ∀ i ≤ R, ∀ j ≤ R, Higher H i j → ∀ x ∈ Icc l M, V i x < V j x) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i ≤ R, ∀ j ≤ R, Higher H i j →
      ∀ x ∈ Icc l M, 5*ε < V j x - V i x := by
  let S := {i : ℕ | i ≤ R}
  have hs : S.Finite := finite_Iic R
  have hg : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i ∈ S, ∀ j ∈ S, Higher H i j →
      ∀ x ∈ Icc l M, 5*ε < V j x - V i x := by
    refine hs.eventually_all.mpr fun i hi => hs.eventually_all.mpr fun j hj => ?_
    by_cases h : Higher H i j
    · obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) ((hc j).sub (hc i))
      have hp : 0 < (V j x-V i x)/5 := div_pos (sub_pos.mpr (ho i hi j hj h x hx)) (by norm_num)
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hp)]
        with ε hε _ y hy
      change ε < (V j x-V i x)/5 at hε
      exact lt_of_lt_of_le (by linarith : 5*ε < V j x-V i x) (hm hy)
    exact Eventually.of_forall fun _ hh => (h hh).elim
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hp.and hg).exists


def base (t : Contour.Extension α) (a y : ℝ) : CircleAngle :=
  ((y + Phase.evalAngle t a 0:ℝ):CircleAngle)

theorem shifted (t : Contour.Extension α) (a y : ℝ) (i : ℕ) :
    base t a y + (i:ℤ) • turn a = ((y+Phase.evalAngle t a i:ℝ):CircleAngle) := by
  rw [base,turn,← AddCircle.coe_zsmul,← AddCircle.coe_add,zsmul_eq_mul]
  congr 1
  unfold Phase.evalAngle
  push_cast
  ring

theorem near_level [IsFiniteMeasure μ] (hl : 0 < l) (M : ℝ)
    (hμ : Angular.shadow μ C)
    (t : Contour.Extension α) (R : ℕ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i ≤ R, ∀ x ∈ Icc l M, ∀ a y : ℝ,
      dist a α < δ → |y| < δ →
        |level μ x a (base t a y + (i:ℤ) • turn a) - heights t μ i x| < ε := by
  let S := {i : ℕ | i ≤ R}
  have hs : S.Finite := finite_Iic R
  have hu : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ i ∈ S, ∀ x ∈ Icc l M, ∀ a y : ℝ,
      dist a α < δ → |y| < δ →
        |level μ x a (base t a y + (i:ℤ) • turn a) - heights t μ i x| < ε := by
    refine hs.eventually_all.mpr fun i _ => ?_
    let K := Icc l M ×ˢ (Icc (α-1) (α+1) ×ˢ Icc (-1:ℝ) 1)
    let f := fun p : ℝ × ℝ × ℝ =>
      (p.2.1,p.1,((p.2.2+Phase.evalAngle t p.2.1 i:ℝ):CircleAngle))
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hf : Continuous f := by
      refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) ?_)
      exact (AddCircle.continuous_mk' (2*π)).comp (by unfold Phase.evalAngle; fun_prop)
    have hc := (level_continuous hl M hμ).comp hf.continuousOn
      (show MapsTo f K (univ ×ˢ (Icc l M ×ˢ univ)) from fun _ h => ⟨mem_univ _,h.1,mem_univ _⟩)
    obtain ⟨d,hd,hclose⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hc) ε hε
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (lt_min hd zero_lt_one))] with δ hδ x hx a y ha hy
    obtain ⟨hd',hone⟩ := lt_min_iff.mp (show δ < min d 1 from hδ)
    have h1 : (x,a,y) ∈ K := by
      rw [Real.dist_eq,abs_lt] at ha
      rw [abs_lt] at hy
      exact ⟨hx,⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    have h2 : (x,α,(0:ℝ)) ∈ K := ⟨hx,⟨by linarith,by linarith⟩,by norm_num,by norm_num⟩
    have h3 : dist (x,a,y) (x,α,(0:ℝ)) < d := by
      simp only [Prod.dist_eq,dist_self,max_lt_iff,dist_zero_right,Real.norm_eq_abs]
      exact ⟨hd,ha.trans hd',hy.trans hd'⟩
    rw [shifted]
    simpa only [Function.comp_apply,f,zero_add,Real.dist_eq,heights] using hclose _ h1 _ h2 h3
  have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
  exact (hp.and hu).exists


theorem exponential_ratio {n : ℕ} {u v : ℂ}
    (hn : 0 < n) (hε : 0 < ε) (hu : u ≠ 0) (hv : v ≠ 0)
    (hd : rlog n u - rlog n v < -ε) : ‖u/v‖ ≤ exp (-ε*n) := by
  rw [rlog,rlog,← sub_div,div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ))] at hd
  rw [norm_div,← log_le_iff_le_exp (div_pos (norm_pos_iff.mpr hu) (norm_pos_iff.mpr hv)),
    log_div (norm_ne_zero_iff.mpr hu) (norm_ne_zero_iff.mpr hv)]
  linarith [mul_pos hε (Nat.cast_pos.mpr hn : 0 < (n:ℝ))]

/-- Actual data along the boundary, with edge zero at the left
end of the extended segment. -/
def Matches {K : Set ℂ} {R : ℕ} (D : Contour.Segment K 0 R) (t : Contour.Extension α)
    (n : ℕ) (P : ℂ[X]) (a : ℝ) : Prop :=
  ∀ z ∈ frontier K, ∀ i ≤ R,
    let d := physical n P z.re a (base t a z.im)
    D.Q i z = d.l i ∧ D.Q (i+1) z = d.r i ∧ D.h i z = d.h i

theorem matches_edge {K : Set ℂ} {R i n : ℕ} {D : Contour.Segment K 0 R} {a : ℝ} {z : ℂ}
    {Q : ℂ[X]} (hm : Matches D t n Q a) (hz : z ∈ frontier K) (hi : i ≤ R) :
    let d := physical n Q z.re a (base t a z.im)
    d.Regular i ∧ D.Y i z = d.Y i := by
  obtain ⟨h1,h2,h3⟩ := hm z hz i hi
  constructor
  · refine ⟨h1 ▸ D.vertex_ne i (by omega) (by omega) z hz,
      h2 ▸ D.vertex_ne (i+1) (by omega) (by omega) z hz,h3 ▸ D.h_ne (by omega) hi hz⟩
  · rw [Contour.Segment.Y,h1,h2,h3,Data.Y]

theorem dominance {β : ℕ → ℝ} (t : Contour.Extension α) (hl : 0 < l) (hM : l ≤ M)
    (hp : ∀ n, (P n).Monic) (hβ : Tendsto β atTop (𝓝 α))
    (hw : Tendsto (fun n => empirical n (lifts (P n))) atTop (𝓝 ν))
    (hν : Angular.shadow ν C)
    (ho : ∀ i ≤ t.u+2*t.v, ∀ j ≤ t.u+2*t.v, Higher t.H i j →
      ∀ x ∈ Icc l M, heights t ν i x < heights t ν j x) :
    ∃ κ b : ℝ, 0 < κ ∧ 0 < b ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ (K : Set ℂ) (D : Contour.Segment K 0 (t.u+2*t.v)), Matches D t n (P n) (β n) →
      (∀ z ∈ frontier K, z.re ∈ Icc l M ∧ |z.im| < b ∧ ∀ i ≤ t.u+2*t.v,
        Usable (lifts (P n)) n R z.re (β n) (base t (β n) z.im + (i:ℤ) • turn (β n))) →
        D.Dominates t.H (exp (-κ*n)) := by
  let N := t.u+2*t.v
  obtain ⟨κ,hκ,hgap⟩ := finite_gap hM (heights_continuous hl M hν t) ho
  obtain ⟨b,hb,hnear⟩ := near_level hl M hν t N hκ
  refine ⟨κ,b,hκ,hb,?_⟩
  filter_upwards [value_uniform hl M hκ hw hν] with R hR
  filter_upwards [hR,Metric.tendsto_nhds.mp hβ b hb,eventually_gt_atTop 0]
    with n hn ha hpos K D hm hloc i j _ hi _ hj hlt z hz
  obtain ⟨hx,hy,hgood⟩ := hloc z hz
  have hv (k : ℕ) (hk : k ≤ N) :
      |value n (empirical n (lifts (P n))) z.re (β n)
        (base t (β n) z.im + (k:ℤ) • turn (β n)) - heights t ν k z.re| < 2*κ := by
    have h1 := hn z.re hx _ _ (hgood k hk)
    have h2 := hnear k hk _ hx _ _ ha hy
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> linarith
  obtain ⟨h1,hi'⟩ := matches_edge hm hz hi
  obtain ⟨h2,hj'⟩ := matches_edge hm hz hj
  apply exponential_ratio hpos hκ (D.Y_ne (by omega) hi hz) (D.Y_ne (by omega) hj hz)
  rw [hi',hj',actual_difference n (hp n) _ _ _ h1 h2]
  have h3 := hv i hi
  have h4 := hv j hj
  rw [abs_lt] at h3 h4
  linarith [hgap i hi j hj hlt _ hx]

end XXZ.Step70.Angles.Potential
end
