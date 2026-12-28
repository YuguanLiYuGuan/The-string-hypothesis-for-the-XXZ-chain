import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Step 70, step70_fusion.md §7.1. Pointwise convergence of the
logarithms at nearby regular angles suffices. Compare the secant
at two such angles with its derivative using a uniform modulus
of continuity, allowing the reference angle to move with n. -/
noncomputable section
open Set Metric Filter
open scoped Topology
namespace XXZ.Step70.Angles.Potential

theorem symmetric_slope {A : ℝ → ℝ} {D : ℝ} (hd : HasDerivAt A D 0) :
    Tendsto (fun y => (A y-A (-y))/(2*y)) (𝓝[≠] 0) (𝓝 D) := by
  have h' : HasDerivAt A D (-(0:ℝ)) := by simpa using hd
  have hh : HasDerivAt (fun y => (A y-A (-y))/2) D 0 := by
    simpa only [Function.comp_def,Pi.sub_apply,mul_neg,mul_one,sub_neg_eq_add,add_self_div_two]
      using! (hd.sub (h'.comp _ (hasDerivAt_id' (0:ℝ)).neg)).div_const 2
  refine (hasDerivAt_iff_tendsto_slope.mp hh).congr' (Eventually.of_forall fun y => ?_)
  rw [slope_def_field,neg_zero,sub_self,zero_div,sub_zero,sub_zero,div_div]

theorem moving_slope {F : ℕ → ℝ → ℝ} {G u : ℕ → ℝ} {A : ℝ → ℝ} {D : ℝ}
    (hd : HasDerivAt A D 0) (hu : Tendsto u atTop (𝓝 0))
    (hc : ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ y : ℝ, |y| < r →
      DifferentiableAt ℝ (F n) y ∧ |deriv (F n) y-G n| < ε)
    (hp : ∀ δ : ℝ, 0 < δ → ∃ y : ℝ, 0 < y ∧ y < δ ∧
      Tendsto (fun n => F n (u n+y)) atTop (𝓝 (A y)) ∧
      Tendsto (fun n => F n (u n-y)) atTop (𝓝 (A (-y)))) :
    Tendsto G atTop (𝓝 D) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have he : 0 < ε/3 := by positivity
  obtain ⟨r,hr,hb⟩ := hc _ he
  have hs := Metric.tendsto_nhds.mp (symmetric_slope hd) _ he
  obtain ⟨a,ha,hh⟩ := Metric.mem_nhdsWithin_iff.mp hs
  obtain ⟨y,hy,hy',h₁,h₂⟩ := hp _ (lt_min ha (half_pos hr))
  have h3 : dist ((A y-A (-y))/(2*y)) D < ε/3 := hh ⟨by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hy];exact (lt_min_iff.mp hy').1,hy.ne'⟩
  have h4 := Metric.tendsto_nhds.mp ((h₁.sub h₂).div_const (2*y)) _ he
  filter_upwards [h4,hb,Metric.tendsto_nhds.mp hu _ (half_pos hr)] with n hn h5 h6
  rw [Real.dist_eq,sub_zero,abs_lt] at h6
  have hle := (lt_min_iff.mp hy').2
  have h7 (z : ℝ) (hz : z ∈ Icc (u n-y) (u n+y)) : |z| < r := by
    rw [abs_lt]
    constructor <;> linarith [hz.1,hz.2]
  have h8 : DifferentiableOn ℝ (F n) (Icc (u n-y) (u n+y)) :=
    fun z hz => (h5 z (h7 z hz)).1.differentiableWithinAt
  obtain ⟨z,hz,heq⟩ := exists_deriv_eq_slope (F n)
    (show u n-y < u n+y by linarith) h8.continuousOn (h8.mono Ioo_subset_Icc_self)
  rw [show u n+y-(u n-y) = 2*y by ring] at heq
  have h9 := (h5 z (h7 _ (Ioo_subset_Icc_self hz))).2
  change dist ((F n (u n+y)-F n (u n-y))/(2*y)) ((A y-A (-y))/(2*y)) < ε/3 at hn
  rw [←heq,Real.dist_eq,abs_lt] at hn
  rw [Real.dist_eq,abs_lt] at h3 ⊢
  rw [abs_lt] at h9
  constructor <;> linarith

theorem compact_convergence {S : Set ℝ} (hs : IsCompact S)
    {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ∀ x ∈ S, ContinuousAt g x)
    (hc : ∀ x ∈ S, ∀ ε : ℝ, 0 < ε → ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop,
      ∀ y ∈ ball x r, dist (G n y) (G n x) < ε)
    (hp : ∀ x ∈ S, ∀ δ : ℝ, 0 < δ → ∃ y ∈ ball x δ, Tendsto (fun n => G n y) atTop (𝓝 (g y))) :
    TendstoUniformlyOn G g atTop S := by
  classical
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have he : 0 < ε/5 := by positivity
  have hh (x : S) : ∃ r : ℝ, 0 < r ∧ ∀ᶠ n in atTop, ∀ z ∈ ball (x:ℝ) r,
      dist (g z) (G n z) < ε := by
    obtain ⟨r,hr,h₁⟩ := hc x x.2 _ he
    obtain ⟨s,hs,h₂⟩ := Metric.continuousAt_iff.mp (hg x x.2) _ he
    obtain ⟨y,hy,h₃⟩ := hp x x.2 _ (lt_min hr hs)
    obtain ⟨hy₁,hy₂⟩ := lt_min_iff.mp (mem_ball.mp hy)
    refine ⟨_,lt_min hr hs,?_⟩
    filter_upwards [h₁,Metric.tendsto_nhds.mp h₃ _ he] with n hn hm z hz
    obtain ⟨hz₁,hz₂⟩ := lt_min_iff.mp (mem_ball.mp hz)
    have h4 := hn y (mem_ball.mpr hy₁)
    have h5 := hn z (mem_ball.mpr hz₁)
    have h6 := h₂ hy₂
    have h7 := h₂ hz₂
    rw [Real.dist_eq,abs_lt] at h4 h5 h6 h7 hm ⊢
    constructor <;> linarith
  choose r hr hb using hh
  obtain ⟨I,hi⟩ := hs.elim_finite_subcover (fun x : S => ball (x:ℝ) (r x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩)
  have hfin : ∀ᶠ n in atTop, ∀ x ∈ I, ∀ z ∈ ball (x:ℝ) (r x), dist (g z) (G n z) < ε :=
    I.finite_toSet.eventually_all.mpr fun x _ => hb x
  filter_upwards [hfin] with n hn z hz
  obtain ⟨x,hx,hz'⟩ := mem_iUnion₂.mp (hi hz)
  exact hn x hx z hz'

end XXZ.Step70.Angles.Potential
end
