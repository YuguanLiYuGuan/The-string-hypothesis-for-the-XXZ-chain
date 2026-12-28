import XXZ.PhaseFourGAnglePotentialLower
import XXZ.PhaseFourLineStrict

/-! Step 70, step70_assignment.md §§2–4.
For actual characters, the local error estimates for the three
pairs and their reflections imply the zero-free neighborhood, the
normalized logarithmic derivative bound and both real inversion
estimates required in the count comparison. -/
noncomputable section
open Set Filter Real MeasureTheory Polynomial Metric
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian
open Fusion Contour Contour.Extension Assignment Phase Rouche Harmonic
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a c l M A B C D : ℝ} {β : ℕ → ℝ} {j n b e : ℕ}
  {t : Contour.Extension α} {s : Step65.Physical.Data n a} {i : Word n} {z : ℂ}

theorem transferSum_one (t : Contour.Extension α) (s : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (i : Word n) (hz : z.re ≠ 0) (b : ℕ) :
    transferSum t s i b (b+1) z = sites t n (Q n (s.w i)) a b z := by
  rw [transferSum,show b+1-b-1 = 0 by omega,probe_zero s ha hi i (edgeArg_off hz _ _ _)]
  exact (physical_h_coe n (Q n (s.w i)) z.re a (z.im+Phase.evalAngle t a 0) b).symm

theorem reflected_inversion (t : Contour.Extension α) (s : Step65.Physical.Data n a)
    (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (i : Word n) {x : ℝ} (hx : x ≠ 0)
    (hb : b < e) (he : b+e = t.u+2*t.v) :
    inversion (transferSum t s i b e x) (sites t n (Q n (s.w i)) a e x) - 1 =
      productError t s i b e x := by
  have hz : (x:ℂ).re ≠ 0 := hx
  have h₁ := transferSum_reflection (t:=t) s ha hi i hb (by omega) hz
  have h₂ := transferSum_reflection (t:=t) s ha hi i (show e < e+1 by omega) (by omega) hz
  simp only [Phase.flip,Function.comp_apply,Complex.conj_ofReal] at h₁ h₂
  rw [show t.u+2*t.v+1-e = b+1 by omega,show t.u+2*t.v+1-b = e+1 by omega] at h₁
  rw [show t.u+2*t.v+1-(e+1) = b by omega,show t.u+2*t.v+1-e = b+1 by omega,
    transferSum_one t s ha hi i hz,transferSum_one t s ha hi i hz] at h₂
  rw [inversion,h₁,h₂,mul_comm (sites t _ _ _ e x),productError]

theorem psi_logBound (ha : a ∈ Ioo (0:ℝ) 1) (hi : Irrational a) (hz : z.re ≠ 0)
    (hU : PairEstimate t s i t.v (t.u+t.v) A z)
    (hZ : PairEstimate t s i 0 (t.u+2*t.v) B z)
    (hW : PairEstimate t s i (t.u+t.v) (t.u+2*t.v) C z)
    (hV : PairEstimate t s i 0 t.v D z) :
    LogBound n ((A+B+C)+(A+B+D)) (actualFactors t s i).psi z := by
  have he : transferSum t s i 0 t.v =ᶠ[𝓝 z] flip (actualFactors t s i).W := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually_ne hz] with w hw
    exact (actualFactors_flip_W t s ha hi i hw).symm
  have hf : LogBound n D (flip (actualFactors t s i).W) z := by
    refine ⟨hV.left.analytic.congr he,?_,?_⟩
    · exact he.eq_of_nhds ▸ hV.left.ne
    rw [←he.eq_of_nhds]
    exact hV.left.bound
  exact ((hU.left.mul hZ.left).mul hW.right).div ((hU.last.mul hZ.last).mul hf)

variable (d : ∀ n, Step65.Physical.Data n (β n)) (w : ∀ n, Word n)

/-- An exponential upper bound for a single transfer factor is
already enough once the product has been bounded away from zero. -/
theorem psi_bounds (t : Contour.Extension α) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hf : LocalError d w α) (hl : 0 < l) (hM : l ≤ M) :
    let F := sampleFactors d w t
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ x ∈ Icc l M,
      ‖inversion ((F n).U x) ((F n).T x)-1‖ ≤ fusionError n ∧
      ‖inversion ((F n).Z x) ((F n).G x)-1‖ ≤ fusionError n ∧
      ∀ z ∈ ball (x:ℂ) r, AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
        ‖Phase.scale t.σ n (logDeriv (F n).psi z)‖ ≤ C := by
  have hg := t.geometry hi
  obtain ⟨r,A,hr,_,hU⟩ := pair_estimate d w hβ hm hi' hf hl hM hg.inner
  obtain ⟨s,B,hs,_,hZ⟩ := pair_estimate d w hβ hm hi' hf hl hM hg.whole
  obtain ⟨u,C,hu,_,hW⟩ := pair_estimate d w hβ hm hi' hf hl hM hg.right
  obtain ⟨v,D,hv,_,hV⟩ := pair_estimate d w hβ hm hi' hf hl hM hg.left
  let R := min (l/2) (min r (min s (min u v)))
  have hR : 0 < R := lt_min (half_pos hl) (lt_min hr (lt_min hs (lt_min hu hv)))
  let K := (A+B+C)+(A+B+D)
  refine ⟨R/2,((exp (2*K)+1)/(R/2))/(2*π),half_pos hR,by positivity,?_⟩
  filter_upwards [hU,hZ,hW,hV,eventually_gt_atTop 0] with n h1 h2 h3 h4 hn x hx
  have hx' := (hl.trans_le hx.1).ne'
  refine ⟨?_,?_,?_⟩
  · have he := reflected_inversion t (d n) (hm n) (hi' n) (w n) hx'
      hg.inner.ordered (by omega)
    exact he.symm ▸ (h1 x hx x (mem_ball_self hr)).error
  · have he := reflected_inversion t (d n) (hm n) (hi' n) (w n) hx'
      hg.whole.ordered (by omega)
    exact he.symm ▸ (h2 x hx x (mem_ball_self hs)).error
  intro z hz
  have hh (y : ℂ) (hy : y ∈ ball z (R/2)) : LogBound n K (sampleFactors d w t n).psi y := by
    have hd : dist y (x:ℂ) < R := by
      linarith [mem_ball.mp hz,mem_ball.mp hy,dist_triangle y z (x:ℂ)]
    simp only [R,lt_min_iff] at hd
    obtain ⟨hl',hr',hs',hu',hv'⟩ := hd
    have hy' := ((half_pos hl).trans_le (tube_mem hl hx (mem_ball.mpr hl')).1).ne'
    exact psi_logBound (hm n) (hi' n) hy' (h1 x hx y (mem_ball.mpr hr'))
      (h2 x hx y (mem_ball.mpr hs')) (h3 x hx y (mem_ball.mpr hu')) (h4 x hx y (mem_ball.mpr hv'))
  have hv' := hh z (mem_ball_self (half_pos hR))
  obtain ⟨L,_,hL⟩ := Phase.log_on_ball (half_pos hR)
    (fun y hy => ⟨(hh y hy).analytic,(hh y hy).ne⟩) (Complex.exp_log hv'.ne)
  exact ⟨hv'.analytic,hv'.ne,scale_bound_of_log hL t.sign hn (half_pos hR) hh⟩

theorem components_of_local_error (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hβ : Tendsto β atTop (𝓝 α)) (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1)
    (hi' : ∀ n, Irrational (β n)) (hc : 0 < c) (ht : ∀ᶠ n in atTop, Termwise.admissible c n (β n))
    (ho : ∀ᵐ x : ℝ, AdjacentOrders d w x α)
    (hl : 0 < l) (hM : l ≤ M) {δ : ℝ} (hδ : 0 < δ) (A : ℝ)
    (h : Limits (atRow hα hi j) (sampleFactors d w (atRow hα hi j)) (Icc l M))
    (hf : LocalError d w α) :
    let t := atRow hα hi j
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ R : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      ∀ K : Set ℂ, IsCompact K →
      (∀ z ∈ K, z.re ∈ Icc (l+δ) (M-δ) ∧ |z.im| < ρ) →
      (∀ z ∈ frontier K, ∀ i ≤ t.u+2*t.v,
        Usable (lifts (polynomials d w n)) n R z.re (β n)
          (base t (β n) z.im + (i:ℤ) • turn (β n))) →
      (∀ y ∈ frontier K, ∀ z : ℂ, 1+(sampleFactors d w t n).psi z = 0 → minRadius n ≤ dist z y) →
        ActualCounts d w t n K l M A := by
  obtain ⟨r,C,hr,hC,hb⟩ := psi_bounds d w (atRow hα hi j) hi hβ hm hi' hf hl hM
  have horder := Step65.Station.strict_of_orders d w hα hi hβ hm hi' hc ht ho
  refine sample_components d w hα hi hβ hm hi' hc ht ho horder hl hM hr hC hδ A
    (show (0:ℝ) ≤ 1 from zero_le_one) h ?_ ?_
  · filter_upwards [hb] with n hn a ha
    exact (hn a ha).2.2
  filter_upwards [hb] with n hn a ha
  rw [one_mul]
  exact ⟨(hn a ha).1,(hn a ha).2.1⟩

end XXZ.Step70.Angles.Potential
end
