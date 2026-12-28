import XXZ.PhaseFourGAnglePhaseSite
import XXZ.PhaseFourGAnglePhaseCentres

/-! Step 70, step70_assignment.md §2. At a zero of one of the
denominators the raw finite sum need not agree pointwise with its
holomorphic extension. Transfer the vertical derivative estimates
from punctured neighborhoods instead. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {f g : ℂ → ℂ} {x : ℝ}

theorem vertical_eq_of_eventuallyEq (h : f =ᶠ[𝓝 (x:ℂ)] g) (n : ℝ) :
    vertical n x f = vertical n x g := by
  have ht : Tendsto (fun y : ℝ => (x:ℂ)+y*Complex.I) (𝓝 0) (𝓝 (x:ℂ)) := by
    simpa using (show Continuous (fun y : ℝ => (x:ℂ)+y*Complex.I) by fun_prop).tendsto 0
  have he : (fun y : ℝ => log ‖f ((x:ℂ)+y*Complex.I)‖) =ᶠ[𝓝 0]
      (fun y : ℝ => log ‖g ((x:ℂ)+y*Complex.I)‖) := by
    filter_upwards [ht.eventually h] with y hy
    rw [hy]
  rw [vertical,vertical,he.deriv_eq]

theorem punctured_vertical (h : f =ᶠ[𝓝[≠] (x:ℂ)] g) (n : ℝ) :
    ∀ᶠ y : ℝ in 𝓝[≠] x, vertical n y f = vertical n y g := by
  have hh := (eventually_nhdsWithin_iff.mp h).eventually_nhds
  have hs : ∀ᶠ y : ℝ in 𝓝 x,
      ∀ᶠ w : ℂ in 𝓝 (y:ℂ), w ∈ ({(x:ℂ)}:Set ℂ)ᶜ → f w = g w :=
    Complex.continuous_ofReal.continuousAt.eventually hh
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with y hy hne
  have hn : (y:ℂ) ≠ x := fun he => hne (Complex.ofReal_injective he)
  apply vertical_eq_of_eventuallyEq
  filter_upwards [hy,isOpen_compl_singleton.mem_nhds hn] with z hz hzx
  exact hz hzx

theorem vertical_continuousAt (hf : AnalyticAt ℂ f x) (hn : f x ≠ 0) (n : ℝ) :
    ContinuousAt (fun t => vertical n t f) x := by
  have hr : ContinuousAt (fun t => rate n t f) x := by
    have hd : ContinuousAt (fun t : ℝ => logDeriv f t) x :=
      (hf.deriv.continuousAt.div hf.continuousAt hn).comp Complex.continuous_ofReal.continuousAt
    exact (Complex.continuous_im.continuousAt.comp hd).neg.div_const _
  refine hr.congr ?_
  filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
    (hf.eventually_analyticAt.and (hf.continuousAt.eventually_ne hn))] with y hy
  exact (Regular.vertical_eq ⟨hy.2,hy.1.differentiableAt⟩ n).symm

def PuncturedBound (f : ℕ → ℂ → ℂ) (G : ℝ → ℝ) (S : Set ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ x ∈ S,
    ∀ᶠ y : ℝ in 𝓝[≠] x, dist (G y) (vertical n y (f n)) < ε

variable {a b : ℕ → ℂ → ℂ} {G : ℝ → ℝ} {S : Set ℝ}

theorem PuncturedBound.of_dense_estimate (U : Set ℝ) (D : ℕ → Set ℝ)
    (hU : ∀ x ∈ S, U ∈ 𝓝 x)
    (hD : ∀ᶠ n : ℕ in atTop, ∀ x ∈ S, D n ∈ 𝓝[≠] x)
    (he : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ y ∈ U ∩ D n,
      dist (G y) (vertical n y (a n)) < ε) : PuncturedBound a G S := by
  intro ε hp
  filter_upwards [hD,he ε hp] with n hn hb x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hU x hx),hn x hx] with y hy hy'
  exact hb y ⟨hy,hy'⟩

theorem PuncturedBound.extend (h : PuncturedBound a G S) (hc : ∀ x ∈ S, ContinuousAt G x)
    (hb : ∀ᶠ n in atTop, ∀ x ∈ S, AnalyticAt ℂ (b n) x ∧ b n x ≠ 0)
    (he : ∀ᶠ n in atTop, ∀ x ∈ S, a n =ᶠ[𝓝[≠] (x:ℂ)] b n) :
    TendstoUniformlyOn (fun (n : ℕ) y => vertical n y (b n)) G atTop S := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hp
  filter_upwards [hb,he,h (ε/2) (half_pos hp)] with n hn h' hu x hx
  obtain ⟨ha,hne⟩ := hn x hx
  have hd := (hc x hx).dist (vertical_continuousAt ha hne n)
  have ht : Tendsto (fun y => dist (G y) (vertical n y (b n))) (𝓝[≠] x)
      (𝓝 (dist (G x) (vertical n x (b n)))) := hd.mono_left nhdsWithin_le_nhds
  refine lt_of_le_of_lt (le_of_tendsto ht ?_) (half_lt_self hp)
  filter_upwards [punctured_vertical (h' x hx) n,hu x hx] with y heq hy
  rw [heq] at hy
  exact hy.le

variable {α l M : ℝ} {t : Contour.Extension α} {F : ℕ → Factors}

structure ExtensionOf (A F : ℕ → Factors) (S : Set ℝ) : Prop where
  U : ∀ᶠ n in atTop, ∀ x ∈ S, (A n).U =ᶠ[𝓝[≠] (x:ℂ)] (F n).U
  Z : ∀ᶠ n in atTop, ∀ x ∈ S, (A n).Z =ᶠ[𝓝[≠] (x:ℂ)] (F n).Z
  W : ∀ᶠ n in atTop, ∀ x ∈ S, (A n).W =ᶠ[𝓝[≠] (x:ℂ)] (F n).W
  T : ∀ n, (F n).T = (A n).T
  G : ∀ n, (F n).G = (A n).G

structure HolomorphicFactors (F : ℕ → Factors) (S : Set ℝ) : Prop where
  U : ∀ᶠ n in atTop, ∀ x ∈ S, AnalyticAt ℂ (F n).U x ∧ (F n).U x ≠ 0
  Z : ∀ᶠ n in atTop, ∀ x ∈ S, AnalyticAt ℂ (F n).Z x ∧ (F n).Z x ≠ 0
  W : ∀ᶠ n in atTop, ∀ x ∈ S, AnalyticAt ℂ (F n).W x ∧ (F n).W x ≠ 0

theorem limits_of_extension {β : ℕ → ℝ} (D : ℕ → ℂ → Fusion.Data)
    (hl : 0 < l) (hβ : Tendsto β atTop (𝓝 α))
    (hh : ∀ n z i, (D n z).h i = actualSite n (evalAngle t (β n) i) z)
    (hr : HolomorphicFactors F (Icc l M))
    (he : ExtensionOf (fun n => Factors.ofData t (D n)) F (Icc l M))
    (hU : PuncturedBound (fun n => (Factors.ofData t (D n)).U) (limitU t) (Icc l M))
    (hZ : PuncturedBound (fun n => (Factors.ofData t (D n)).Z) (limitZ t) (Icc l M))
    (hW : PuncturedBound (fun n => (Factors.ofData t (D n)).W) (limitW t) (Icc l M)) :
    Limits t F (Icc l M) := by
  have h1 (x : ℝ) (hx : x ∈ Icc l M) (θ : ℝ) : ContinuousAt (siteKernel θ) x :=
    (siteKernel_continuousAt (hl.trans_le hx.1) θ).comp_of_eq
      (f:=fun y : ℝ => (θ,y)) (by fun_prop) rfl
  have hc (x : ℝ) (hx : x ∈ Icc l M) : ContinuousAt (limitU t) x :=
    (h1 x hx _).neg.div_const _
  have hd (x : ℝ) (hx : x ∈ Icc l M) : ContinuousAt (limitZ t) x :=
    (h1 x hx _).neg.div_const _
  have hw (x : ℝ) (hx : x ∈ Icc l M) : ContinuousAt (limitW t) x :=
    ((h1 x hx _).const_mul _).add ((h1 x hx _).const_mul _)
  have ht : Continuous (tAngle t) := by unfold tAngle evalAngle; fun_prop
  have hg : Continuous (gAngle t) := by unfold gAngle evalAngle; fun_prop
  refine limits_of_fusion (θ:=tAngle t ∘ β) (ψ:=gAngle t ∘ β) hl ?_ ?_ ?_ ?_ ?_
    (hU.extend hc hr.U he.U) (hZ.extend hd hr.Z he.Z) (hW.extend hw hr.W he.W)
  · rw [← tAngle_eq]
    exact (ht.tendsto α).comp hβ
  · rw [← gAngle_eq]
    exact (hg.tendsto α).comp hβ
  · intro n
    rw [he.T]
    funext z
    exact hh n z _
  · intro n
    rw [he.G]
    funext z
    change (D n z).h (t.u+2*t.v:ℕ) = actualSite n (gAngle t (β n)) z
    rw [hh,← actualSite_period n (gAngle t (β n)) (1-t.n)]
    congr 2
    unfold gAngle
    push_cast
    ring
  filter_upwards [hr.U,hr.Z,hr.W] with n h₁ h₂ h₃ x hx
  exact ⟨⟨(h₁ x hx).2,(h₁ x hx).1.differentiableAt⟩,
    ⟨(h₂ x hx).2,(h₂ x hx).1.differentiableAt⟩,
    ⟨(h₃ x hx).2,(h₃ x hx).1.differentiableAt⟩⟩

end XXZ.Step70.Angles.Phase
end

/-! The modulus estimate on the real line follows from the two
fusion inversion estimates. The reflected W factor has exactly the
same norm as W there. -/
noncomputable section
open Real Set Filter
open scoped Topology ComplexConjugate
namespace XXZ.Step70.Angles.Phase

variable {x δ : ℝ}

def inversion (u t : ℂ) := u*conj u / (t*conj t)

theorem inversion_norm {u t : ℂ} (h : ‖inversion u t-1‖ ≤ δ) :
    |(‖u‖/‖t‖)^2-1| ≤ δ := by
  have he := (abs_norm_sub_norm_le (inversion u t) 1).trans h
  rw [inversion,norm_div,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj,
    norm_one,← sq,← sq,← div_pow] at he
  exact he

theorem inversion_product {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : |a^2-1| ≤ δ) (h2 : |b^2-1| ≤ δ) : |a*b-1| ≤ δ := by
  rw [abs_le] at h1 h2 ⊢
  rcases le_total a b with h|h
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h ha,mul_le_mul_of_nonneg_right h hb]
  · constructor <;> nlinarith [mul_le_mul_of_nonneg_left h hb,mul_le_mul_of_nonneg_right h ha]

theorem Factors.Good.modulus {A : Factors} (h : A.Good x)
    (hU : ‖inversion (A.U x) (A.T x)-1‖ ≤ δ)
    (hZ : ‖inversion (A.Z x) (A.G x)-1‖ ≤ δ) :
    |‖A.psi x‖-1| ≤ δ := by
  have hw : ‖A.W x‖ ≠ 0 := norm_ne_zero_iff.mpr h.W.ne
  have he : ‖A.psi x‖ = ‖A.U x‖/‖A.T x‖ * (‖A.Z x‖/‖A.G x‖) := by
    simp only [Factors.psi,Pi.div_apply,Pi.mul_apply,flip,Function.comp_apply,
      Complex.conj_ofReal,norm_div,norm_mul,Complex.norm_conj]
    rw [mul_div_mul_right _ _ hw,div_mul_div_comm]
  rw [he]
  exact inversion_product (by positivity) (by positivity) (inversion_norm hU) (inversion_norm hZ)

end XXZ.Step70.Angles.Phase
end

noncomputable section
open Real Set Filter Metric
open scoped Topology
namespace XXZ.Step70.Angles.Phase
open Assignment Contour.Extension

variable {α l M r C D : ℝ} {j : ℕ} {F : ℕ → Factors}

theorem Limits.numbered_roots_of_inversion (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (h : Limits (atRow hα hi j) F (Icc l M)) (hl : l ≤ M)
    (hr : 0 < r) (hC : 0 < C) (hD : 0 ≤ D)
    (hd : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M, ∀ z ∈ ball (a:ℂ) r,
      AnalyticAt ℂ (F n).psi z ∧ (F n).psi z ≠ 0 ∧
      ‖scale (atRow hα hi j).σ n (logDeriv (F n).psi z)‖ ≤ C)
    (hinv : ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      ‖inversion ((F n).U a) ((F n).T a)-1‖ ≤ D*fusionError n ∧
      ‖inversion ((F n).Z a) ((F n).G a)-1‖ ≤ D*fusionError n) :
    ∀ᶠ n : ℕ in atTop, ∀ a ∈ Icc l M,
      Booking.Numbered (realPhase (atRow hα hi j).σ n l (F n).psi) n a →
      ∃ z ∈ closedBall (a:ℂ) (assignmentError n), 1+(F n).psi z = 0 ∧
        deriv (fun w => 1+(F n).psi w) z ≠ 0 ∧
        ∀ w ∈ closedBall (a:ℂ) (assignmentError n), 1+(F n).psi w = 0 → w = z := by
  refine h.numbered_roots hα hi hl hr hC hD hd ?_
  filter_upwards [h.reg,hinv] with n hn hu a ha
  exact (hn a ha).modulus (hu a ha).1 (hu a ha).2

end XXZ.Step70.Angles.Phase
end
