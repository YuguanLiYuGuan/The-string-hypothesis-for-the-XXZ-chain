import XXZ.PhaseFourSiteCircleActual
import XXZ.PhaseFourOrbit
import XXZ.PhaseFourSiteFusionContract

/-! Step65_fusion §1 and step65_orbit §1. In the pure imaginary
estimate the finite-grid separation is only used to choose a long
enough sample for the first polynomial. It does not occur in the
bound on its coefficients. -/
noncomputable section
open Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.Fusion
open Step33 Step37 Step37.FcWronskian _root_.XXZ.Step61.Site.Fusion.Fourier

variable {n : ℕ} {P : Formula n} {η : ℂ} {θ : FcSite n} {d : ℝ}

theorem Measured.first_entry (h : Measured P η θ) (hn : 0 < n) (hi : η.re=0)
    (hs : sinh η ≠ 0) (hd : 0 < d) (h1 : d ≤ 1)
    (hp : ∀ j : ℕ, 1 ≤ j → j ≤ n → d ≤ ‖sinh (j*η)‖)
    (k : Fin n) (s t : Word n) :
    ‖recovered P (η,θ) (.inl k) s t‖ ≤ Real.exp (200*n) := by
  have hg := rotation_grid hi hd hp
  obtain ⟨N,hN,-⟩ := samples n hd h1
  let B := recovered P (η,θ) ∘ Sum.inl
  let u : ℂ := log 4
  have hu : ‖exp u‖ = 4 := by rw [show u = log 4 from rfl,exp_log (by norm_num),norm_ofNat]
  have hf := hg.control (start_abs hi hu) (entry_degree n 1 B s t) hN (i:=0)
    (B:=4*(n+1:ℝ)*(2*Real.exp (81*n)))
  have hv := hf (fun j _ => by
    rw [Nat.zero_add,←xi_circle,entry_eval]
    have hξ : xi η u j = xi η (shift η u j) 0 := by rw [xi,xi,shift_zero]
    rw [hξ]
    have ha := ((h.fixed hg hi hs (pure_center hi hu j) s t).first hN).1 n
    rw [pairA_top] at ha
    exact ha)
  have ht := hv.1 k.val
  rw [entry,input_low] at ht
  apply ht.trans
  apply le_trans _ (absorb hn)
  have hh : ((n:ℝ)+1)^2 ≤ (n+1:ℝ)^4 := pow_le_pow_right₀ (by simp) (by norm_num)
  have he := Real.exp_pos (81*n)
  linarith [mul_le_mul_of_nonneg_right hh he.le,show 0 ≤ (n+1:ℝ)^2*Real.exp (81*n) by positivity]

end XXZ.Step61.Site.Fusion
end

noncomputable section
open Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step37 Step37.FcWronskian Step60.Fusion Bethe Orbit Chart Step65.Orbits

variable {n m d : ℕ} {P : Formula n} {α : ℂ}

theorem all_sites_event (P : Formula n) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, ∀ θ : FcSite n, Eligible P z θ := by
  have hs : ∀ᶠ z in 𝓝[≠] α, sinh z ≠ 0 := by simpa using sinh_add_eventually_ne α 0
  have hx (q : FcExpr (Symbol n)) :
      ∀ᶠ z in 𝓝[≠] α, ∀ θ : FcSite n, AnalyticAt ℂ (fun y => applied q y θ) z := by
    induction q with
    | const c => exact Eventually.of_forall fun _ _ => analyticAt_const
    | var k =>
      rcases k with f|i|u
      · filter_upwards [(f.property α).eventually_analyticAt] with z hz θ
        exact hz.smul (analyticAt_const (v:=(1:FcMat n)))
      · exact Eventually.of_forall fun _ θ =>
          analyticAt_const (v:=fcSiteCoordinates n θ i • (1:FcMat n))
      filter_upwards [hs] with z hz θ
      apply Bethe.matrix_analyticAt_of_entries
      exact Step60.Free.Physical.entry n (z:=z) (η:=id) analyticAt_id hz
        (δ:=fun _ => θ) analyticAt_const (u:=fun _ => u) analyticAt_const
    | add p q hp hq =>
      filter_upwards [hp,hq] with z hp hq θ
      exact (hp θ).add (hq θ)
    | mul p q hp hq =>
      filter_upwards [hp,hq] with z hp hq θ
      exact (hp θ).mul (hq θ)
  filter_upwards [hs,eventually_all.mpr (fun j => hx (P j))] with z hz he θ
  exact ⟨hz,fun j => he j θ⟩

theorem angle_sigma (m d : ℕ) :
    ‖sinh (angle d m)‖ = Arithmetic.Near.sigma (Arithmetic.Near.node m d) := by
  let u := (d:ℝ)*Real.pi/m
  have h : angle d m = (u:ℂ)*I := by unfold angle u; push_cast; ring
  rw [h,sinh_mul_I,←ofReal_sin,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  change |Real.sin u| = Real.sqrt (1-(2*Real.cos u)^2/4)
  rw [show 1-(2*Real.cos u)^2/4=Real.sin u ^ 2 by nlinarith [Real.sin_sq_add_cos_sq u],
    Real.sqrt_sq_eq_abs]

theorem key_node (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    2/(m:ℝ) ≤ ‖sinh (angle d m)‖ ∧ 1 ≤ cost (Arithmetic.Near.node m d) := by
  have hh : Arithmetic.Near.node m d ∈ Arithmetic.Near.nodes m :=
    Finset.mem_image.mpr ⟨d,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h0,h1⟩,hd⟩,rfl⟩
  obtain ⟨hl,hu,hs⟩ := Arithmetic.Near.nodes_sigma hh
  rw [angle_sigma]
  exact ⟨hs,one_cost ⟨hl,hu⟩⟩

theorem multiple_slope (k : ℕ) (h : sinh (k*α) = 0) :
    Tendsto (fun z => ‖sinh (k*z)‖/‖z-α‖) (𝓝[≠] α) (𝓝 (k:ℝ)) := by
  have hg : ‖cosh (k*α)‖ = 1 := by
    have e := cosh_sq_sub_sinh_sq (k*α)
    rw [h,zero_pow (by decide : 2 ≠ 0),sub_zero] at e
    exact norm_eq_one_of_pow_eq_one e (by decide)
  have hh := ((hasDerivAt_id' α).const_mul (k:ℂ)).csinh.tendsto_slope.norm
  simpa only [slope_def_field,h,sub_zero,norm_div,norm_mul,hg,mul_one,one_mul,norm_natCast] using hh

theorem gap_event (n : ℕ) (α : ℂ) :
    ∀ᶠ z in 𝓝[≠] α, ∀ k : ℕ, 1 ≤ k → k ≤ n → ‖z-α‖/2 ≤ ‖sinh (k*z)‖ := by
  have hh (k : Fin (n+1)) : ∀ᶠ z in 𝓝[≠] α, 1 ≤ k.val → ‖z-α‖/2 ≤ ‖sinh (k.val*z)‖ := by
    by_cases hk : 1 ≤ k.val
    · by_cases he : sinh (k.val*α)=0
      · have hb : (1:ℝ)/2 < k.val := by linarith [show (1:ℝ) ≤ k.val by exact_mod_cast hk]
        filter_upwards [(multiple_slope k.val he).eventually (lt_mem_nhds hb),
          self_mem_nhdsWithin] with z hz hz' _
        have hp : 0 < ‖z-α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz')
        have hq := (lt_div_iff₀ hp).mp hz
        linarith
      have h₁ : ContinuousAt (fun z => ‖z-α‖/2) α := by fun_prop
      have h₂ : ContinuousAt (fun z : ℂ => ‖sinh (k.val*z)‖) α := by fun_prop
      have ht := h₁.eventually_lt h₂ (by simpa using norm_pos_iff.mpr he)
      exact (ht.filter_mono nhdsWithin_le_nhds).mono fun _ hz _ => hz.le
    exact Eventually.of_forall fun _ hh => False.elim (hk hh)
  filter_upwards [eventually_all.mpr hh] with z hz k hk hl
  exact hz ⟨k,by omega⟩ hk

theorem delta_upper (hm : 2 ≤ m) (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m) :
    ∀ᶠ z in 𝓝[≠] angle d m, ‖δ m z‖ ≤ 2*(m:ℝ)^2*‖z-angle d m‖ := by
  let α := angle d m
  have hp : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : 1/(m:ℝ) < ‖sinh α‖ := (div_lt_div_of_pos_right (by norm_num) hp).trans_le
    (key_node hd h0 h1).1
  have h₁ : ∀ᶠ z in 𝓝[≠] α, 1/(m:ℝ) < ‖sinh z‖ :=
    ((continuous_sinh.continuousAt.norm.tendsto).eventually (lt_mem_nhds hs)).filter_mono
      nhdsWithin_le_nhds
  have he : sinh (m*α) = 0 := by
    have h := delta_zero (by omega : 0 < m) d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right (norm_pos_iff.mp (lt_trans (by positivity) hs))
  have h₂ := (multiple_slope m he).eventually (gt_mem_nhds (show (m:ℝ)<2*m by linarith))
  filter_upwards [h₁,h₂,self_mem_nhdsWithin] with z hz hu hne
  have hpos := lt_trans (by positivity) hz
  have hdz : 0 < ‖z-α‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hb := (div_lt_iff₀ hdz).mp hu
  rw [δ,norm_div,div_le_iff₀ hpos]
  have hmz := (div_lt_iff₀ hp).mp hz
  change ‖sinh (m*z)‖ ≤ 2*(m:ℝ)^2*‖z-α‖*‖sinh z‖
  calc
    _ ≤ 2*m*‖z-α‖ := hb.le
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hmz.le (show 0 ≤ 2*m*‖z-α‖ by positivity)
      linarith

end XXZ.Step61.Site
end

/-! Bounds for Q and δT at all nearby pure imaginary parameters.
The same punctured neighbourhood works for all ordered sites. -/
noncomputable section
open Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart Step65.Orbits

variable {n m d : ℕ} {P : Formula n}

theorem absorb_node (hn : 0 < n) :
    4*(n:ℝ)^2 * Real.exp (200*n) ≤ Real.exp (210*n) := by
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : (4:ℝ) ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
    rw [← Real.exp_nat_mul] at h
    norm_num at h
    exact h
  calc
    _ ≤ Real.exp 2 * Real.exp n ^ 2 * Real.exp (200*n) :=
      mul_le_mul_of_nonneg_right (mul_le_mul he (pow_le_pow_left₀ (by positivity)
        (by linarith [Real.add_one_le_exp (n:ℝ)]) _) (by positivity)
          (Real.exp_pos _).le) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      push_cast
      linarith

theorem fusion_axis_entry {z α : ℂ} (hn' : 0 < n) (hn : m ≤ n) (hP : UnscaledRead P)
    (he : ∀ θ, Eligible P z θ) (hi : z.re = 0) (hz : ‖z-α‖ < 1) (hne : z ≠ α)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ n → ‖z-α‖/2 ≤ ‖sinh (j*z)‖)
    (hu : ‖δ m z‖ ≤ 2*(m:ℝ)^2*‖z-α‖)
    (θ : FcSite n) (hθ : ∀ i, ‖θ i‖ ≤ 1/8)
    (hf : Fusion.Zhou.Recurrence z θ) (j : Index n) (s t : Word n) :
    ‖(scaleMatrix n (δ m z) (recovered P (z,θ)) j) s t‖ ≤ Real.exp (210*n) := by
  have hh := hf.hierarchy hi (he θ).1 hθ
  have hv := hh.measured hn' hP (he θ) hi hθ
  have hp : 0 < ‖z-α‖/2 := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hle : ‖z-α‖/2 ≤ 1 := by linarith
  rcases j with j|j
  · rw [scaleMatrix,Sum.elim_inl,one_smul]
    apply (hv.first_entry hn' hi (he θ).1 hp hle hg j s t).trans
    exact Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  rw [scaleMatrix,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul,norm_mul]
  have he' : ‖δ m z‖ ≤ 4*(n:ℝ)^2 * (‖z-α‖/2) := by
    have hm' : (m:ℝ)^2 ≤ (n:ℝ)^2 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn) _
    exact hu.trans (by
      change 2*(m:ℝ)^2*‖z-α‖ ≤ _
      linarith [mul_le_mul_of_nonneg_right hm' (norm_nonneg (z-α))])
  calc
    _ ≤ (4*(n:ℝ)^2 * (‖z-α‖/2)) * (Real.exp (200*n)/(‖z-α‖/2)) :=
      mul_le_mul he' (hv.coefficients hn' hi (he θ).1 hp hle hg (.inr j) s t)
        (norm_nonneg _) (by positivity)
    _ = 4*(n:ℝ)^2 * Real.exp (200*n) := by
      rw [mul_assoc,mul_div_cancel₀ _ hp.ne']
    _ ≤ _ := absorb_node hn'

theorem node_axis_exp (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h0 : 0 < d) (h1 : d < m) (hP : UnscaledRead P)
    (hr : ∀ z : ℂ, z.re=0 → sinh z ≠ 0 → ∀ θ : FcSite n,
      (∀ i, ‖θ i‖ ≤ 1/8) → Fusion.Zhou.Recurrence z θ) :
    ∀ᶠ z in 𝓝[≠] (angle d m), z.re=0 → ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ∀ j s t, ‖(scaleMatrix n (δ m z) (recovered P (z,θ)) j) s t‖ ≤ Real.exp (210*n) := by
  have hn' : 0 < n := by omega
  let α := angle d m
  have hb : ∀ᶠ z in 𝓝[≠] α, ‖z-α‖ < 1 := by
    have hh : ∀ᶠ z in 𝓝 α, z ∈ Metric.ball α 1 := Metric.ball_mem_nhds α zero_lt_one
    simpa [Metric.mem_ball,dist_eq_norm] using hh.filter_mono nhdsWithin_le_nhds
  filter_upwards [gap_event n α,delta_upper hm hd h0 h1,all_sites_event P α,hb,
    self_mem_nhdsWithin] with z hg hu he hz hne hi θ hθ j s t
  exact fusion_axis_entry hn' hn hP he hi hz hne hg hu θ hθ (hr z hi (he θ).1 θ hθ) j s t

theorem node_axis_of_fusion (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h0 : 0 < d) (h1 : d < m) (hP : UnscaledRead P)
    (hr : ∀ z : ℂ, z.re=0 → sinh z ≠ 0 → ∀ θ : FcSite n,
      (∀ i, ‖θ i‖ ≤ 1/8) → Fusion.Zhou.Recurrence z θ) :
    ∀ᶠ z in 𝓝[≠] (angle d m), z.re=0 → ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ∀ j s t, ‖(scaleMatrix n (δ m z) (recovered P (z,θ)) j) s t‖ ≤
        Real.exp (210*n*cost (Arithmetic.Near.node m d)) := by
  filter_upwards [node_axis_exp hm hn hd h0 h1 hP hr] with z hz hi θ hθ j s t
  exact (hz hi θ hθ j s t).trans (Real.exp_le_exp.mpr
    (le_mul_of_one_le_right (by positivity) (key_node hd h0 h1).2))

end XXZ.Step61.Site
end

/-! The same site shift bounds hold for every ordered list. -/
noncomputable section
open Complex Filter Matrix
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step37 Step37.FcWronskian Step60.Fusion Orbit Chart Step65.Orbits

variable {n m d : ℕ} {P : Formula n}

theorem node_axis (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h0 : 0 < d) (h1 : d < m) (hP : UnscaledRead P) :
    ∀ᶠ z in 𝓝[≠] (angle d m), z.re=0 → ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
      ∀ j s t, ‖(scaleMatrix n (δ m z) (recovered P (z,θ)) j) s t‖ ≤
        Real.exp (210*n*cost (Arithmetic.Near.node m d)) :=
  node_axis_of_fusion hm hn hd h0 h1 hP (fun _ hi hs _ hθ => Fusion.Zhou.recurrence hi hs hθ)

end XXZ.Step61.Site
end

