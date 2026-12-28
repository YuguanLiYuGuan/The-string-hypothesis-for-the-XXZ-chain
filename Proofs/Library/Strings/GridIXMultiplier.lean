import StringsIX.GridIXBranch

/-! A two-sided linear-in-length bound on the logarithm suffices. We
apply the Cauchy bound to exp(i P), so no control of the additive
integer in a logarithm branch is required. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


open MeasureTheory
variable {P Q : ℂ → ℂ} {U : Set ℂ} {σ n a d M R : ℝ} {z : ℂ}

theorem derivative_of_im (ha : AnalyticOnNhd ℂ P U) (hr : 0 < R)
    (hb : ∀ x ∈ U, |(P x).im| ≤ M) (hs : closedBall z R ⊆ U) :
    ‖deriv P z‖ ≤ Real.exp M / R / Real.exp (-M) := by
  let H : ℂ → ℂ := fun w => exp (I*P w)
  have hh : AnalyticOnNhd ℂ H U :=
    fun w hw => ((analyticAt_const (v:=I)).mul (ha w hw)).cexp'
  have hn (w : ℂ) : ‖H w‖ = Real.exp (-(P w).im) := by
    simp [H,Complex.norm_exp]
  have ht : ‖deriv H z‖ ≤ Real.exp M / R := by
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hh.differentiableOn.diffContOnCl_ball hs)
    intro w hw
    rw [hn,Real.exp_le_exp]
    linarith only [(abs_le.mp (hb _ (hs (sphere_subset_closedBall hw)))).1]
  have hz := hs (mem_closedBall_self hr.le)
  have hd : HasDerivAt H (H z * (I*deriv P z)) z :=
    ((ha z hz).differentiableAt.hasDerivAt.const_mul I).cexp
  rw [hd.deriv,norm_mul,norm_mul,norm_I,one_mul,hn] at ht
  rw [le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (neg_le_neg (abs_le.mp (hb z hz)).2)) (norm_nonneg _)).trans ht

theorem inner_tube (hu : IsOpen U) (hi : Slice U a d) :
    ∃ (V : Set ℂ) (R : ℝ), IsOpen V ∧ V ⊆ U ∧ Slice V a d ∧ 0 < R ∧
      ∀ z ∈ V, closedBall z R ⊆ U := by
  let K := Complex.ofReal '' Icc a d
  have hk : IsCompact K := isCompact_Icc.image Complex.continuous_ofReal
  have hs : U ∈ 𝓝ˢ K := hu.mem_nhdsSet.mpr (image_subset_iff.mpr hi)
  obtain ⟨r,hr,hd⟩ := (hasBasis_nhdsSet_thickening hk).mem_iff.mp hs
  have hp := half_pos hr
  refine ⟨thickening (r/2) K,r/2,isOpen_thickening,
    Subset.trans (thickening_mono (half_lt_self hr).le _) hd,
    (fun x hx => self_subset_thickening hp K (mem_image_of_mem _ hx)),hp,?_⟩
  intro z hz w hw
  obtain ⟨x,hx,ht⟩ := mem_thickening_iff.mp hz
  exact hd (mem_thickening_iff.mpr ⟨x,hx,(dist_triangle _ z _).trans_lt
    (by linarith only [mem_closedBall.mp hw,ht])⟩)

theorem Branch.im_le (h : Branch P Q σ n U) (hs : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hz : z ∈ U) (hb : |Real.log ‖Q z‖| ≤ (2*Real.pi*n)*M) :
    |(P z).im| ≤ M := by
  have hσ : |σ| = 1 := by rcases hs with rfl|rfl <;> norm_num
  rw [← h.eq z hz,log_wave,abs_mul,abs_neg,abs_mul,abs_mul,hσ,mul_one,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos),abs_of_pos hn] at hb
  exact le_of_mul_le_mul_left hb (by positivity)

def logRate (Q : ℂ → ℂ) (n : ℝ) (z : ℂ) :=
  deriv (fun t : ℝ => Real.log ‖Q (Tie.step z t)‖) 0 / (Real.pi*n)

structure Multiplier (G : ℕ → ℂ → ℂ) (N e : ℕ → ℝ) (U : Set ℂ)
    (M a d σ : ℝ) (T : ℝ → ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  order : a ≤ d
  grow : Tendsto N atTop atTop
  error : Tendsto e atTop (𝓝 0)
  domain : IsOpen U
  convex : Convex ℝ U
  slice : Slice U a d
  bound : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (G i) U ∧ (∀ z ∈ U, G i z ≠ 0) ∧
    ∀ z ∈ U, |Real.log ‖G i z‖| ≤ (2*Real.pi*N i)*M
  modulus : ∀ᶠ i in atTop, ∀ x ∈ Icc a d, |‖G i x‖ - 1| ≤ e i
  pos : ∀ x ∈ Icc a d, 0 < T x
  limit : ∀ x ∈ Icc a d,
    Tendsto (fun i => logRate (G i) (N i) x) atTop (𝓝 (-2*σ*T x))

variable {G : ℕ → ℂ → ℂ} {N e : ℕ → ℝ} {T : ℝ → ℝ} (h : Multiplier G N e U M a d σ T)
include h

theorem Multiplier.data :
    ∃ (F : ℕ → ℂ → ℂ) (V : Set ℂ) (C : ℝ), V ⊆ U ∧
      (∀ᶠ i in atTop, Branch (F i) (G i) σ (N i) U) ∧ Data F N e V C a d σ T := by
  classical
  let F := fun i => Classical.epsilon fun P => Branch P (G i) σ (N i) U
  have hb : ∀ᶠ i in atTop, Branch (F i) (G i) σ (N i) U := by
    filter_upwards [h.bound,h.grow.eventually_gt_atTop 0] with i hi hn
    exact Classical.epsilon_spec (exists_branch h.convex h.domain
      ⟨a,h.slice _ (left_mem_Icc.mpr h.order)⟩ hi.1 hi.2.1 h.sign hn)
  obtain ⟨V,r,hv,hs,hI,hr,hR⟩ := inner_tube h.domain h.slice
  refine ⟨F,V,Real.exp M / r / Real.exp (-M),hs,hb,h.sign,h.order,h.grow,h.error,hv,hI,
    ?_,?_,h.pos,?_⟩
  · filter_upwards [hb,h.bound,h.grow.eventually_gt_atTop 0] with i hi hj hn
    refine ⟨hi.analytic.mono hs,fun z hz => ?_⟩
    exact derivative_of_im hi.analytic hr
      (fun w hw => hi.im_le h.sign hn hw (hj.2.2 w hw)) (hR z hz)
  · filter_upwards [hb,h.modulus] with i hi hj x hx
    rw [hi.eq _ (h.slice _ hx)]
    exact hj x hx
  intro x hx
  apply (h.limit x hx).congr'
  filter_upwards [hb] with i hi
  exact (hi.normal_eq h.domain (h.slice _ hx)).symm

#print axioms XXZ.StringsIX.GridIX.derivative_of_im
#print axioms XXZ.StringsIX.GridIX.inner_tube
#print axioms XXZ.StringsIX.GridIX.Branch.im_le
#print axioms XXZ.StringsIX.GridIX.Multiplier.data
end XXZ.StringsIX.GridIX
end
