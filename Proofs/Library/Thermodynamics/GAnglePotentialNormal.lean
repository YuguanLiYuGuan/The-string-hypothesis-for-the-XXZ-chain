import XXZ.PhaseFourGAnglePotentialBand
import XXZ.PhaseFourGAngleLightSecants

/-! Step 70, step70_fusion.md §7.1. The finite center shift of
a transfer eigenvalue is canceled before using (5) at a fixed
generic angle. With the uniform upper and lower bounds near the
interval, this yields the derivative of the left transfer factor.
Reflection gives the right transfer factor. -/
noncomputable section
open Set Real MeasureTheory Filter Metric Polynomial
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian
open Harmonic Fusion Contour Phase
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α x a l M : ℝ} {t : Contour.Extension α} {b e : ℕ} {β : ℕ → ℝ}

theorem field_shift (t : Contour.Extension α) (x y : ℝ) (i : ℕ) :
    field x α ((evalAngle t α 0+y:ℝ):CircleAngle) i =
      logDistance x (y+evalAngle t α i) := by
  have he : (((evalAngle t α 0+y:ℝ):CircleAngle)-(π:CircleAngle))+(i:ℤ) • turn α =
      ((y+evalAngle t α i-π:ℝ):CircleAngle) := by
    rw [sub_add_eq_add_sub,add_comm (evalAngle t α 0)]
    change base t α y + (i:ℤ) • turn α - (π:CircleAngle) = _
    rw [shifted,←AddCircle.coe_sub]
  rw [field,score,he,cos_norm,cos_sub_pi,←sub_eq_add_neg,logDistance]

def leftDerivative (t : Contour.Extension α) (b e : ℕ) (x : ℝ) :=
  mainA (fun i => siteKernel (evalAngle t α i) x) b e

theorem leftDerivative_continuous (t : Contour.Extension α) (b e : ℕ) (hx : 0 < x) :
    ContinuousAt (leftDerivative t b e) x := by
  have hc (i : ℤ) : ContinuousAt (siteKernel (evalAngle t α i)) x :=
    (siteKernel_continuousAt hx _).comp_of_eq
      (f:=fun y : ℝ => (evalAngle t α i,y)) (by fun_prop) rfl
  exact ((hc b).const_mul _).add ((hc e).const_mul _)

theorem leftDerivative_main (t : Contour.Extension α) (b e : ℕ) (hx : 0 < x) :
    HasDerivAt (fun y : ℝ => mainA (field x α ((evalAngle t α 0+y:ℝ):CircleAngle)) b e)
      (leftDerivative t b e x) 0 := by
  simp only [mainA,field_shift,leftDerivative]
  exact ((logDistance_deriv hx _).const_mul _).add ((logDistance_deriv hx _).const_mul _)

theorem endpoints_near (h : Endpoints t.H b e) :
    ∀ᶠ z : ℝ in 𝓝 (evalAngle t α 0), Allowed (score α z) b e := by
  have hc₀ : Continuous (fun z : ℝ => (z:CircleAngle)) := AddCircle.continuous_mk' _
  have hc (i : ℤ) : Continuous (fun z : ℝ => score α z i) :=
    ((hc₀.sub continuous_const).add continuous_const).norm
  have hu : Allowed (score α (evalAngle t α 0)) b e := by
    simpa [base] using allowed_of_endpoints h
  exact (endpoint_neighborhood (Q:=fun y => score α y) hc hu.2).mono
    fun _ h' => ⟨hu.1,h'⟩

variable (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem line_limit (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi : ∀ n, Irrational (β n)) (hx : 0 < x) (ho : AdjacentOrders d w x α)
    (a : ℝ) (hg : Fusion.Geometry (score α a)) (ha : Allowed (score α a) b e) :
    Tendsto (fun n => rlog n (Fusion.line d w x a b (e-b-1) n)) atTop (𝓝 (mainA (field x α a) b e)) := by
  have hb : b < e := by exact_mod_cast ha.1
  by_cases he : e = b+1
  · subst e
    have hv : mainA (field x α a) b ((b+1:ℕ):ℤ) = field x α a b := by
      unfold mainA bias
      push_cast
      rw [show (b:ℝ)+1-b = 1 by ring]
      ring
    rw [hv]
    have hh (n : ℕ) : Fusion.line d w x a b (b+1-b-1) n =
        (physical n (polynomials d w n) x (β n) a).h b := by
      rw [Fusion.line,show b+1-b-1=0 by omega,probe_zero _ (hm n) (hi n) _ (initial_off hx.ne' _ _ _),
        physical_h_coe]
    simp_rw [hh]
    exact (source_rate hx.ne' hβ (polynomials d w) a b).2
  obtain ⟨m,rfl⟩ : ∃ m, e = b+m+2 := ⟨e-b-2,by omega⟩
  rw [show b+m+2-b-1=m+1 by omega]
  rw [Nat.cast_add,Nat.cast_ofNat,Nat.cast_add] at ha ⊢
  exact (ho a hg b m ha).2

theorem line_section (t : Contour.Extension α) (b e n : ℕ) (x y : ℝ) :
    sectionLog (transferSum t (d n) (w n) b e) n x y =
      rlog n (Fusion.line d w x (y+evalAngle t (β n) 0) b (e-b-1) n) := by
  simp [sectionLog,transferSum,Fusion.line,edgeArg,rlog]

theorem transfer_vertical (hi : Irrational α) (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (β n))
    (hf : LocalError d w α) (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l) (hM : l ≤ M) (h : Endpoints t.H b e) :
    (∀ᶠ n in atTop, ∀ x ∈ Icc l M, Phase.Regular (transferSum t (d n) (w n) b e) x) ∧
      TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (transferSum t (d n) (w n) b e))
        (leftDerivative t b e) atTop (Icc l M) := by
  obtain ⟨r,K,hr,_,hb⟩ := pair_estimate d w hβ hm hi' hf hl hM h
  let F := fun n => transferSum t (d n) (w n) b e
  have hs : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, ∀ z ∈ ball (x:ℂ) r, LogBound n K (F n) z := by
    filter_upwards [hb] with n hn x hx z hz using (hn x hx z hz).left
  have hr' : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, Phase.Regular (F n) x := by
    filter_upwards [hs] with n hn x hx
    have he := hn x hx x (mem_ball_self hr)
    exact ⟨he.ne,he.analytic.differentiableAt⟩
  have hc : Continuous (fun a => evalAngle t a 0) := by unfold evalAngle;fun_prop
  have ht : TendstoUniformlyOn (fun n (x:ℝ) => verticalRate n (F n) x)
      (leftDerivative t b e) atTop (Icc l M) := by
    refine fixed_argument (fun n x a => rlog n (Fusion.line d w x a b (e-b-1) n))
      (fun n => evalAngle t (β n) 0) ((hc.tendsto α).comp hβ) isCompact_Icc
      (fun _ hx => hl.trans_le hx.1) hr hs (score_generic hi) (endpoints_near h)
      (fun _ hx => leftDerivative_continuous t b e (hl.trans_le hx.1))
      (fun _ hx => leftDerivative_main t b e hx) (line_section d w t b e) ?_
    filter_upwards [ho] with x hox hx y hg ha
    exact line_limit d w hβ hm hi' hx hox _ hg ha
  refine ⟨hr',Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε,hr'] with n hn hreg x hx
  rw [(hreg x hx).vertical_eq]
  exact hn x hx

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_fusion.md (18). Substitute the four endpoint
angles of the extended segment and reverse the left extension.
Only the local product estimate and the individual limits (5)
at generic angles enter the three derivative limits. -/
noncomputable section
open Set Filter Real MeasureTheory Metric Polynomial
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian
open Fusion Contour Contour.Extension Assignment Phase Rouche Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α c l M : ℝ} {β : ℕ → ℝ} {j n : ℕ}

theorem siteKernel_period (θ x : ℝ) (m : ℤ) :
    siteKernel (θ+m*(2*π)) x = siteKernel θ x := by
  rw [siteKernel,siteKernel,sin_add_int_mul_two_pi,cos_add_int_mul_two_pi]

theorem kernel_reflect (t : Contour.Extension α) (x : ℝ) {i j : ℕ}
    (h : i+j=t.u+2*t.v) :
    siteKernel (evalAngle t α i) x = -siteKernel (evalAngle t α j) x := by
  have he : evalAngle t α i = -evalAngle t α j + t.m*(2*π) := by
    have h' : (i:ℝ)+j = t.u+2*(t.v:ℝ) := by exact_mod_cast h
    unfold evalAngle
    push_cast
    linear_combination 2*π*α*h'
  rw [he,siteKernel_period,siteKernel,siteKernel,sin_neg,cos_neg,neg_div]

theorem kernel_full (t : Contour.Extension α) (x : ℝ) :
    siteKernel (evalAngle t α (t.u+2*t.v:ℕ)) x = rightLimit t x := by
  rw [rightLimit,←gAngle_eq]
  have he : evalAngle t α (t.u+2*t.v:ℕ) = gAngle t α + ((1-t.n:ℤ):ℝ)*(2*π) := by
    unfold gAngle
    push_cast
    ring
  rw [he,siteKernel_period]

theorem kernel_inner (t : Contour.Extension α) (x : ℝ) :
    siteKernel (evalAngle t α (t.u+t.v:ℕ)) x = leftLimit t x := by
  rw [leftLimit,←tAngle_eq]
  rfl

theorem leftDerivative_inner (t : Contour.Extension α) :
    leftDerivative t t.v (t.u+t.v) = limitU t := by
  funext x
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  simp only [leftDerivative,mainA]
  rw [kernel_reflect t x (i:=t.v) (j:=t.u+t.v) (by omega),kernel_inner,limitU,bias]
  push_cast
  rw [show (t.u:ℝ)+t.v-t.v = t.u by ring]
  field_simp
  ring

theorem leftDerivative_whole (t : Contour.Extension α) :
    leftDerivative t 0 (t.u+2*t.v) = limitZ t := by
  funext x
  have hu : 0 < (t.u:ℝ) := Nat.cast_pos.mpr t.hu
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  simp only [leftDerivative,mainA]
  rw [kernel_reflect t x (i:=0) (j:=t.u+2*t.v) (by omega),kernel_full,limitZ,bias]
  push_cast
  rw [sub_zero]
  field_simp
  ring

theorem leftDerivative_left (t : Contour.Extension α) (x : ℝ) :
    leftDerivative t 0 t.v x = -limitW t x := by
  have hv : 0 < (t.v:ℝ) := Nat.cast_pos.mpr t.hv
  simp only [leftDerivative,mainA]
  rw [kernel_reflect t x (i:=0) (j:=t.u+2*t.v) (by omega),kernel_full,
    kernel_reflect t x (i:=t.v) (j:=t.u+t.v) (by omega),kernel_inner,limitW,bias]
  push_cast
  rw [sub_zero]
  field_simp
  ring

theorem vertical_reflected (t : Contour.Extension α) {a : ℝ} (s : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (w : Word n)
    {x : ℝ} (hx : x ≠ 0) (hr : Phase.Regular (actualFactors t s w).W x) :
    vertical n x (transferSum t s w 0 t.v) = -vertical n x (actualFactors t s w).W := by
  have he : flip (actualFactors t s w).W =ᶠ[𝓝 (x:ℂ)] transferSum t s w 0 t.v := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_ne
      (show (x:ℂ).re ≠ 0 from hx)] with z hz
    exact actualFactors_flip_W t s ha hi w hz
  rw [←vertical_eq_of_eventuallyEq he,hr.reflected.vertical_eq,hr.rate_flip,hr.vertical_eq]

variable (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

theorem limits_of_adjacent (t : Contour.Extension α) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hl : 0 < l) (hM : l ≤ M)
    (hf : LocalError d w α) (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α) :
    Limits t (sampleFactors d w t) (Icc l M) := by
  have hg := t.geometry hi
  obtain ⟨hU,hU'⟩ := transfer_vertical d w hi hβ hm hi' hf ho hl hM hg.inner
  obtain ⟨hZ,hZ'⟩ := transfer_vertical d w hi hβ hm hi' hf ho hl hM hg.whole
  obtain ⟨_,hW'⟩ := transfer_vertical d w hi hβ hm hi' hf ho hl hM hg.left
  obtain ⟨r,K,hr,_,hr'⟩ := pair_estimate d w hβ hm hi' hf hl hM hg.right
  have hW : ∀ᶠ n in atTop, ∀ x ∈ Icc l M, Phase.Regular (actualFactors t (d n) (w n)).W x := by
    filter_upwards [hr'] with n hn x hx
    have hw := (hn x hx x (mem_ball_self hr)).right
    exact ⟨hw.ne,hw.analytic.differentiableAt⟩
  rw [leftDerivative_inner] at hU'
  rw [leftDerivative_whole] at hZ'
  refine actualFactors_limits t d w hl hβ ?_ hU' hZ' ?_
  · filter_upwards [hU,hZ,hW] with n hu hz hw x hx using ⟨hu x hx,hz x hx,hw x hx⟩
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hW' ε hε,hW] with n hn hw x hx
  have h0 := hn x hx
  rw [leftDerivative_left,vertical_reflected t (d n) (hm n) (hi' n) (w n)
    (hl.trans_le hx.1).ne' (hw x hx),dist_neg_neg] at h0
  exact h0

theorem components_of_adjacent (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l) (hM : l ≤ M) {δ : ℝ} (hδ : 0 < δ) (A : ℝ)
    (hf : LocalError d w α) :
    let t := atRow hα hi j
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ K : Set ℂ, IsCompact K →
      (∀ z ∈ K, z.re ∈ Icc (l+δ) (M-δ) ∧ |z.im| < ρ) →
      (∀ z ∈ frontier K, ∀ i ≤ t.u+2*t.v,
        Usable (lifts (polynomials d w n)) n R z.re (β n)
          (base t (β n) z.im + (i:ℤ) • turn (β n))) →
      (∀ y ∈ frontier K, ∀ z : ℂ, 1+(sampleFactors d w t n).psi z = 0 → minRadius n ≤ dist z y) →
        ActualCounts d w t n K l M A :=
  components_of_local_error d w hα hi hβ hm hi' hc ht ho hl hM hδ A
    (limits_of_adjacent d w (atRow hα hi j) hi hβ hm hi' hl hM hf ho) hf

end XXZ.Step70.Angles.Potential
end
