import XXZ.PhaseFourGAngleWindowEndpoint
import XXZ.PhaseFourGAngleWindowDistance
import XXZ.PhaseFourGAngleWindowBranches

/-! Step 70, step70_det.md §4.2 before (12). Bound every sublist
of size ≤ 2b of the doubled list of weights. Weak convergence for
a fixed compact window suffices. The final constant depends on the
density bound alone and is independent of that window. -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Angles

variable {ι : Type*} {l M t C β α : ℝ}

theorem endpoint_sublist (I : Finset ι) (x : ι → ℝ) (ht : 0 ≤ t)
    {J : Finset (ι × Bool)} (hJ : J ⊆ I ×ˢ Finset.univ) {b : ℕ} (hb : J.card ≤ 2*b) :
    (∑ y ∈ J, endpointWeight (x y.1)) ≤
      2*(b:ℝ)*(1+2*t) + 2*(∑ i ∈ I, endpointTail t (x i)) := by
  have h1 : (∑ y ∈ J, endpointWeight (x y.1)) ≤
      ∑ y ∈ J, ((1+2*t)+endpointTail t (x y.1)) := by
    refine Finset.sum_le_sum fun y _ => ?_
    exact sub_le_iff_le_add'.mp (le_max_left _ _)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at h1
  refine h1.trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)
  · have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun y => endpointTail t (x y.1))
      hJ (fun _ _ _ => le_max_right _ _)
    rw [Finset.sum_product] at h
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul,Nat.cast_ofNat,
      ← Finset.mul_sum] using h

theorem choose_endpoint_cut (hC : 0 ≤ C) (hβ : β ∈ Icc (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ 2*β*(1+2*t) + 4*C*(4*exp (-t/2)+exp (-t)) <
      (8+20*C)*detOmega β + ε := by
  have he (u : ℝ) (hu : 0 ≤ u) : 4*C*(4*exp (-(2*u)/2)+exp (-(2*u))) ≤ 20*C*exp (-u) := by
    rw [show -(2*u)/2 = -u by ring]
    have h := exp_le_exp.mpr (show -(2*u) ≤ -u by linarith)
    linarith [mul_le_mul_of_nonneg_left h hC]
  rcases hβ.1.eq_or_lt with hb|hb
  · subst β
    have ht : Tendsto (fun u => 20*C*exp (-u)) atTop (𝓝 0) := by
      simpa only [Function.comp_def,mul_zero] using
        (tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul (20*C)
    obtain ⟨u,hu,h⟩ := ((eventually_ge_atTop 0).and (ht.eventually (gt_mem_nhds hε))).exists
    refine ⟨2*u,by positivity,?_⟩
    rw [detOmega_zero]
    linarith [he u hu]
  have h0 := log_nonneg ((one_le_div hb).mpr hβ.2)
  have h := he (log (1/β)) h0
  rw [one_div,log_inv,neg_neg,exp_log hb] at h
  refine ⟨2*log (1/β),by positivity,?_⟩
  rw [detOmega,one_div,log_inv]
  rw [one_div,log_inv] at h0
  linarith [mul_nonneg hC (mul_nonneg hb.le h0)]

theorem endpointTail_bounded_extension (hl : 0 < l) (hm : l ≤ M) (ht : 0 ≤ t) :
    ∃ g : ℝ →ᵇ ℝ, ∀ x ∈ Icc l M, g x = endpointTail t x := by
  let u (x : ℝ) := max l (min M x)
  have hu (x : ℝ) : l ≤ u x := le_max_left _ _
  have hv (x : ℝ) : u x ≤ M := max_le hm (min_le_left _ _)
  have hp (x : ℝ) : 0 < u x := hl.trans_le (hu x)
  have hc : Continuous u := by unfold u; fun_prop
  have hlog : Continuous (fun x => log |u x|) :=
    hc.abs.log (fun x => (abs_pos.mpr (hp x).ne').ne')
  have hg : Continuous (fun x => endpointTail t (u x)) := by
    unfold endpointTail endpointWeight logMinus
    fun_prop
  let R := 1+M+logMinus l
  have hb (x : ℝ) : 0 ≤ endpointTail t (u x) ∧ endpointTail t (u x) ≤ R := by
    have h1 : logMinus (u x) ≤ logMinus l := by
      rw [logMinus,logMinus,abs_of_pos (hp x),abs_of_pos hl]
      exact max_le_max (neg_le_neg (log_le_log hl (hu x))) le_rfl
    have h2 : 0 ≤ R := by unfold R; linarith [logMinus_nonneg l]
    exact ⟨le_max_right _ _,max_le (by unfold endpointWeight R; linarith [hv x]) h2⟩
  let g : C(ℝ,ℝ) := ⟨_,hg⟩
  have hb' (x y : ℝ) : dist (g x) (g y) ≤ R := by
    rw [Real.dist_eq,abs_le]
    change -R ≤ endpointTail t (u x)-endpointTail t (u y) ∧
      endpointTail t (u x)-endpointTail t (u y) ≤ R
    constructor <;> linarith [(hb x).1,(hb x).2,(hb y).1,(hb y).2]
  refine ⟨BoundedContinuousFunction.mkOfBound g R hb',?_⟩
  intro x hx
  change endpointTail t (u x) = _
  rw [show u x = x by unfold u; rw [min_eq_right hx.2,max_eq_right hx.1]]


/-- Weak convergence of the real parts, counting each member once.
The measures and the selected members lie in the fixed compact interval. -/
structure WindowCenters (α : ℝ) (k : ℕ) (l M : ℝ) (τ : ℕ → Measure ℝ)
    {J : ℕ → Type*} (I : ∀ n, Finset (J n)) (x : ∀ n, J n → ℝ) : Prop where
  lower : 0 < l
  ordered : l ≤ M
  limit_mem : ∀ j < k, ∀ᵐ y ∂τ j, y ∈ Icc l M
  dominated : ∀ j < k, τ j ≤ (ordinaryRow α j).positive
  centers_mem : ∀ᶠ n in atTop, ∀ i ∈ I n, x n i ∈ Icc l M
  weak : ∀ g : ℝ →ᵇ ℝ,
    Tendsto (fun n => (∑ i ∈ I n, g (x n i))/n) atTop
      (𝓝 (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, g y ∂(τ j)))

variable {k : ℕ} {τ : ℕ → Measure ℝ} {J : ℕ → Type*}
    {I : ∀ n, Finset (J n)} {x : ∀ n, J n → ℝ}

theorem WindowCenters.tendsto_tail (h : WindowCenters α k l M τ I x) (ht : 0 ≤ t) :
    Tendsto (fun n => (∑ i ∈ I n, endpointTail t (x n i))/n) atTop
      (𝓝 (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, endpointTail t y ∂(τ j))) := by
  obtain ⟨g,hg⟩ := endpointTail_bounded_extension h.lower h.ordered ht
  have he : (∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, endpointTail t y ∂(τ j)) =
      ∑ j ∈ Finset.range k, (ordinaryRow α j).len * ∫ y, g y ∂(τ j) := by
    refine Finset.sum_congr rfl fun j hj => congrArg (fun v : ℝ => (ordinaryRow α j).len*v) ?_
    refine integral_congr_ae ?_
    filter_upwards [h.limit_mem j (Finset.mem_range.mp hj)] with y hy
    exact (hg y hy).symm
  rw [he]
  refine (h.weak g).congr' ?_
  filter_upwards [h.centers_mem] with n hn
  exact congrArg (fun v : ℝ => v/n) (Finset.sum_congr rfl fun i hi => hg _ (hn i hi))

theorem WindowCenters.largest (h : WindowCenters α k l M τ I x)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    {b : ℕ → ℕ} (hβ : β ∈ Icc (0:ℝ) 1)
    (hb : Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 β))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ D : Finset (J n × Bool), D ⊆ I n ×ˢ Finset.univ → D.card ≤ 2*b n →
      (∑ y ∈ D, endpointWeight (x n y.1)) / n < (8+20*C)*detOmega β + ε := by
  obtain ⟨t,ht,hcut⟩ := choose_endpoint_cut hC hβ hε
  have hs := prefix_endpointTail hα hρ hC ht τ h.dominated
  have he : 2*β*(1+2*t) + 2*(∑ j ∈ Finset.range k, (ordinaryRow α j).len *
      ∫ y, endpointTail t y ∂(τ j)) < (8+20*C)*detOmega β + ε := by linarith
  have hh := ((hb.const_mul 2).mul_const (1+2*t)).add ((h.tendsto_tail ht).const_mul 2)
  filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn D hD hd
  refine lt_of_le_of_lt ?_ hn
  have hx := div_le_div_of_nonneg_right (endpoint_sublist (I n) (x n) ht hD hd) (Nat.cast_nonneg n)
  exact hx.trans_eq (by ring)

theorem largest_constant (hα : α ∈ Ioo (0:ℝ) 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ {k : ℕ} {l M : ℝ} {τ : ℕ → Measure ℝ}
      {J : ℕ → Type*} {I : ∀ n, Finset (J n)} {x : ∀ n, J n → ℝ},
      WindowCenters α k l M τ I x →
      ∀ {b : ℕ → ℕ} {β : ℝ}, β ∈ Icc (0:ℝ) 1 →
      Tendsto (fun n => (b n:ℝ)/n) atTop (𝓝 β) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ D : Finset (J n × Bool),
        D ⊆ I n ×ˢ Finset.univ → D.card ≤ 2*b n →
        (∑ y ∈ D, endpointWeight (x n y.1)) / n < A*detOmega β + ε := by
  obtain ⟨r,hr,h1,h2⟩ := compact_interval hα
  have h0 : r ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hr⟩
  have hC := densityBound_pos h0
  refine ⟨8+20*densityBound r,by positivity,?_⟩
  intro k l M τ J I x h b β hβ hb ε hε
  exact h.largest hα hC.le (ordinaryRow_bounded hα h0 (by linarith) h2.le) hβ hb hε

end XXZ.Step70.Angles
