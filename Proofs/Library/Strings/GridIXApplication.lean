import StringsIX.GridIXAway
import StringsIX.GridIXZeroLimit
import StringsIX.GridIXTube

/-! From the real-slice modulus estimate and positive limiting density
to the weak limits of both counting measures on one fixed interval.
The holomorphic exponential representation and the upper derivative
bound on a common complex neighborhood are inputs. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000


open MeasureTheory
variable {P : ℂ → ℂ} {U : Set ℂ} {b M E R n σ : ℝ} {z w : ℂ} {x y : ℝ}
variable {a d δ : ℝ} {F : ℕ → ℂ → ℂ} {T : ℝ → ℝ} {N e : ℕ → ℝ}

theorem log_near_one (hs : |x - 1| ≤ δ) (hd : δ ≤ 1/2) : |Real.log x| ≤ 2*δ := by
  have hx := (abs_le.mp hs).1
  have hp : 0 < x := by linarith
  have hd' := (abs_nonneg _).trans hs
  have h₁ := Real.log_le_sub_one_of_pos hp
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [Real.log_inv] at h₂
  have hb : x⁻¹ ≤ 2*δ + 1 := by
    rw [← one_div,div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left (show 1/2 ≤ x by linarith) hd',hx]
  exact abs_le.mpr ⟨by linarith only [hb,h₂],by linarith only [h₁,(abs_le.mp hs).2,hd']⟩

theorem im_bound (hσ : σ = 1 ∨ σ = -1) (hn : 0 < n)
    (hs : |‖wave σ n z‖ - 1| ≤ δ) (hd : δ ≤ 1/2) : |z.im| ≤ 2*δ/n := by
  have hh := log_near_one hs hd
  have ht : |σ| = 1 := by rcases hσ with rfl|rfl <;> norm_num
  rw [log_wave,abs_mul,abs_neg,abs_mul,abs_mul,abs_mul,ht,abs_of_pos hn,
    abs_of_pos Real.pi_pos,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_one] at hh
  rw [le_div_iff₀ hn,mul_comm]
  apply le_trans _ hh
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hn.le
    (by linarith only [Real.two_le_pi])) (abs_nonneg _)

def displacement (e N : ℕ → ℝ) (i : ℕ) := 2 * e i / N i

structure Data (F : ℕ → ℂ → ℂ) (N e : ℕ → ℝ) (U : Set ℂ)
    (M a d σ : ℝ) (T : ℝ → ℝ) : Prop where
  sign : σ = 1 ∨ σ = -1
  order : a ≤ d
  grow : Tendsto N atTop atTop
  error : Tendsto e atTop (𝓝 0)
  domain : IsOpen U
  slice : Slice U a d
  bound : ∀ᶠ i in atTop, AnalyticOnNhd ℂ (F i) U ∧ ∀ v ∈ U, ‖deriv (F i) v‖ ≤ M
  modulus : ∀ᶠ i in atTop, ∀ x ∈ Icc a d, |‖wave σ (N i) (F i x)‖ - 1| ≤ e i
  pos : ∀ x ∈ Icc a d, 0 < T x
  limit : ∀ x ∈ Icc a d, Tendsto
    (fun i => normal (F i) σ (N i) x) atTop (𝓝 (-2*σ*T x))

variable (h : Data F N e U M a d σ T)
include h

theorem Data.phase :
    ∃ (V : Set ℂ) (b : ℝ), V ⊆ U ∧ Phase F N (displacement e N) V b M a d σ := by
  have ht (x : ℝ) (hx : x ∈ Icc a d) :
      ∃ t : ℝ, 0 < t ∧ Tendsto (fun i => (deriv (F i) x).re) atTop (𝓝 t) := by
    refine ⟨T x,h.pos x hx,derivative_tendsto ?_ (h.grow.eventually_gt_atTop 0)
      h.sign (h.limit x hx)⟩
    filter_upwards [h.bound] with i hi
    exact (hi.1 _ (h.slice _ hx)).differentiableAt
  obtain ⟨V,b,ho,hs,hv,hb⟩ := derivative_neighborhood h.domain h.slice h.bound ht
  refine ⟨V,b,hs,⟨h.order,hv,h.grow,hb⟩,h.sign,ho,?_,?_⟩
  · exact (h.error.const_mul 2).div_atTop h.grow
  filter_upwards [h.modulus,h.grow.eventually_gt_atTop 0,
    h.error.eventually (ge_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with i hi hn he x hx
  exact im_bound h.sign hn (hi x hx) he

omit h in
theorem Phase.matching {V : Set ℂ} {D : ℕ → ℝ}
    (hp : Phase F N D V b M a d σ) :
    ∀ᶠ i in atTop, ∀ x ∈ Ioc a d, ∀ k, Position (F i) (N i) k x →
      ∃ z ∈ V, F i z = (level (N i) k:ℂ) ∧ ‖z - x‖ ≤ D i / b ∧
        equation (F i) σ (N i) z = 0 ∧ deriv (equation (F i) σ (N i)) z ≠ 0 ∧
        ∀ w ∈ V, F i w = (level (N i) k:ℂ) → w = z := by
  obtain ⟨R,_,hd,hr⟩ := hp.radius
  filter_upwards [hp.bounds,hp.flat,hp.grow.eventually_gt_atTop 0,hr] with i hi he hn ht x hx k hk
  have hx' := Ioc_subset_Icc_self hx
  exact hi.near hp.sign hn hk (he x hx') ht (hd x hx')

theorem Data.result :
    ∃ (V : Set ℂ) (b : ℝ) (ν : FiniteMeasure ℝ), V ⊆ U ∧ 0 < b ∧
      Phase F N (displacement e N) V b M a d σ ∧
      (∀ A, MeasurableSet A → (ν A:ℝ) = ∫ x in A ∩ Ioc a d, T x) ∧
      Tendsto (available F N a d) atTop (𝓝 ν) ∧
      Tendsto (zeroMeasure F N σ V a d) atTop (𝓝 (ν.map Complex.ofReal)) := by
  obtain ⟨V,b,hV,hp⟩ := h.phase
  obtain ⟨i,hi⟩ := hp.bounds.exists
  obtain ⟨ν,hν,ha,hz⟩ := hp.both (T:=T)
    (ae_of_all _ fun x hx => h.limit x (Ioc_subset_Icc_self hx))
  exact ⟨V,b,ν,hV,hi.pos,hp,hν,ha,hz⟩

omit h in
theorem exponential_error (C : ℝ) {c : ℝ} (hc : 0 < c) (hn : Tendsto N atTop atTop) :
    Tendsto (fun i => C * Real.exp (-c * N i)) atTop (𝓝 0) := by
  simpa only [Function.comp_apply,neg_mul,mul_zero] using
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hn.const_mul_atTop hc)).const_mul C

#print axioms XXZ.StringsIX.GridIX.log_near_one
#print axioms XXZ.StringsIX.GridIX.im_bound
#print axioms XXZ.StringsIX.GridIX.Data.phase
#print axioms XXZ.StringsIX.GridIX.Phase.matching
#print axioms XXZ.StringsIX.GridIX.Data.result
#print axioms XXZ.StringsIX.GridIX.exponential_error
end XXZ.StringsIX.GridIX
end
