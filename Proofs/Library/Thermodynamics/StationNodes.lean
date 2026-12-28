import XXZ.PhaseFourHardyColumn
import XXZ.PhaseFourSitePoints
import XXZ.PhaseFourDetNodeData
import XXZ.PhaseFourSiteNodeAxis
import XXZ.PhaseFourSiteCircleActual

/-! Each coordinate of the recovered second polynomial is multiplied by
the vanishing pivot. We perform the estimate before taking its limit. -/
set_option maxHeartbeats 800000
noncomputable section
open Set Metric Matrix
open scoped Matrix.Norms.Operator
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Chart Step61.Auxiliary
variable {n : ℕ} {R K : ℝ} {P : Formula n}
    {α c : ℂ} {w : Index n → ℂ} {v : Word n → ℂ}

theorem right_norm {ι : Type} [Fintype ι] [DecidableEq ι] {A : (ι → ℂ) →L[ℂ] (ι → ℂ)}
    {s : (ι → ℂ) →ₗ[ℂ] (ι → ℂ)} (hk : 0 ≤ K)
    (h : ∀ k, ∃ y, A y = Pi.single k 1 ∧ ∀ j, ‖s y j‖ ≤ K)
    (x : ι → ℂ) : ‖s x‖ ≤ Fintype.card ι*K*‖A x‖ := by
  choose r he hb using h
  have hr (y : ι → ℂ) : A (∑ k, y k • r k) = y := by
    rw [map_sum]
    funext i
    simp [Finset.sum_apply,he,Pi.single_apply]
  have hi : Function.Injective A :=
    (LinearMap.injective_iff_surjective (f:=A.toLinearMap)).mpr
      (fun y => ⟨_,hr y⟩)
  let y := A x
  have hh : x = ∑ k, y k • r k := hi (hr y).symm
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (Fintype.card ι:ℝ)*K*‖A x‖)).mpr ?_
  intro j
  calc
    ‖s x j‖ = ‖s (∑ k, y k • r k) j‖ := by rw [←hh]
    _ ≤ ∑ _k : ι, K*‖A x‖ := by
      rw [map_sum,Finset.sum_apply]
      apply (norm_sum_le _ _).trans
      exact Finset.sum_le_sum fun k _ => by
        rw [map_smul,Pi.smul_apply,norm_smul,mul_comm]
        exact mul_le_mul (hb k j) (norm_le_pi_norm y k) (norm_nonneg _) hk
    _ = _ := by simp [mul_assoc]

def multiplier (c : ℂ) (j : Index n) := Sum.elim (fun _ => (1:ℂ)) (fun _ => c) j

theorem multiplier_ne (hc : c ≠ 0) (j : Index n) : multiplier c j ≠ 0 := by
  rcases j with j|j <;> simp [multiplier,hc]

theorem restored (hc : c ≠ 0) (x : Values n 0) :
    unscaled n c (unscaled n c⁻¹ x) = x := by
  funext i
  rw [unscaled_apply,unscaled_apply]
  rcases i with j|j <;> simp [hc]

theorem scaled_columns (hc : c ≠ 0) (hP : UnscaledRead P) (he : ∀ θ, Eligible P α θ)
    (hR : 0 < R) (hc' : Step61.Site.Station.Curves P α R) (hr : R ≤ 1)
    (hv : v ≠ 0) (ha : ∀ j, recovered P (α,0) j *ᵥ v = w j • v)
    (hk : 0 ≤ K)
    (hu : ∀ θ : FcSite n, (∀ s, ‖θ s‖ ≤ 1/8) → ∀ j s t,
      ‖scaleMatrix n c (recovered P (α,θ)) j s t‖ ≤ K) (k : Index n) :
    ∃ y, fderiv ℂ (mapCoeff n (Complex.cosh α)) w y = Pi.single k 1 ∧
      ∀ j, ‖unscaled n c y j‖ ≤ 2*((Fintype.card (Word n):ℝ)^2*K)/R^(4*n) := by
  let C := fun j : Index n => (Fintype.card (Word n):ℝ)^2*K / ‖multiplier c j‖
  have ht (θ : FcSite n) (hθ : ∀ s, ‖θ s‖ ≤ 1/8) (j : Index n) :
      ‖(Matrix.toEuclideanCLM (n:=Word n) (𝕜:=ℂ)) (recovered P (α,θ) j)‖ ≤ C j := by
    have h := op_le hk (hu θ hθ j)
    rw [scaleMatrix,map_smul,norm_smul] at h
    unfold C
    rw [le_div_iff₀ (norm_pos_iff.mpr (multiplier_ne hc _)),mul_comm]
    exact h
  obtain ⟨y,hy,hy'⟩ := direction hP he hR hc' ht hv ha hr k
  refine ⟨y,hy,?_⟩
  intro j
  rw [unscaled_apply,norm_mul]
  refine (mul_le_mul_of_nonneg_left (hy' j) (norm_nonneg _)).trans_eq ?_
  change ‖multiplier c j‖*(2*C j/R^(4*n))=_
  have hj := norm_ne_zero_iff.mpr (multiplier_ne hc j)
  unfold C
  rw [←mul_div_assoc, mul_left_comm, mul_div_cancel₀ _ hj]

end XXZ.Step65.Station
end

/-! Read the actual homogeneous coordinates on the punctured disk before
restoring the scale of the second polynomial. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Bethe Det
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem near_regular (n : ℕ) (α : ℂ) : ∀ᶠ z in 𝓝[≠] α, Pivots n z := by
  have hs (a : ℂ) : ∀ᶠ z in 𝓝[≠] a, sinh z ≠ 0 := by
    simpa using sinh_add_eventually_ne a 0
  have hk : ∀ᶠ z in 𝓝[≠] α, ∀ k ∈ Finset.Icc 1 n, sinh ((k:ℂ)*z) ≠ 0 := by
    rw [Filter.eventually_all_finset]
    intro k hk
    have hp : 0 < k := (Finset.mem_Icc.mp hk).1
    have ht : Tendsto (fun z => (k:ℂ)*z) (𝓝[≠] α) (𝓝[≠] (k*α)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨(show ContinuousAt (fun z => (k:ℂ)*z) α by fun_prop).continuousWithinAt,?_⟩
      filter_upwards [self_mem_nhdsWithin] with z hz
      exact mt (mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne')) hz
    exact ht.eventually (hs _)
  filter_upwards [hs α,hk] with z hz hj using ⟨hz,fun k h1 hn => hj k (Finset.mem_Icc.mpr ⟨h1,hn⟩)⟩

theorem recover_point (h : Homogeneous n m d U H A B τ) (hr : UnscaledRead P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (i : Word n) :
    ∀ᶠ z in 𝓝[≠] Step60.Fusion.angle d m, Step61.Site.column H i z ≠ 0 ∧
      ∀ j, recovered P (z,0) j *ᵥ Step61.Site.column H i z =
        unscaled n (δ m z)⁻¹ (data n (A i) (B i) z) j • Step61.Site.column H i z := by
  obtain ⟨w,hw,he⟩ := h.coordinates hm hd i
  filter_upwards [he,hw.site_eq (h.frame.line i),h.eigen.filter_mono nhdsWithin_le_nhds,
    (h.branch i).baxter.filter_mono nhdsWithin_le_nhds,
    (h.frame.line i).nonzero.filter_mono nhdsWithin_le_nhds,Jac.delta_event hm hd,
    near_regular n (Step60.Fusion.angle d m)] with z hx hs hz hb hv hc hp
  have hq : ScalarEquation n z 0 (w z) (τ i z) := by
    refine ⟨(fcSiteCoordinates_iff n 0 _ _).mpr (by simpa using hs),?_⟩
    rw [hx.1] at hb
    exact hb
  have ht : ∀ u, inhomogeneousSectorTransfer (2*n) n z 0 u *ᵥ Step61.Site.column H i z =
      τ i z u • Step61.Site.column H i z := hz i
  have hid := hr _ hc.1 (pivot_all hp) _ _ _ ⟨_,hv,ht⟩ hq
  have hh : unscaled n (δ m z)⁻¹ (data n (A i) (B i) z) = w z := by
    funext j
    rw [unscaled_apply,data,hx.1,hx.2]
    rcases j with k|k
    · rw [coord,Sum.elim_inl,Sum.elim_inl,one_mul,Q,input_low];rfl
    · rw [coord,Sum.elim_inr,Sum.elim_inr,ite_eq_right (show k.val ≠ n from k.isLt.ne),
        coeff_C_mul,inv_mul_cancel_left₀ hc.2,FcWronskian.T,input_low];rfl
  refine ⟨hv,?_⟩
  intro j
  rw [hh,←hid]
  exact applied_action (P j) ht

theorem axis_limit {α : ℂ} (ha : α.re=0) :
    ∃ᶠ z in 𝓝[≠] α, z.re = 0 := by
  have ht : Tendsto (fun x : ℝ => α + x*I) (𝓝[≠] 0) (𝓝[≠] α) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((show ContinuousAt (fun x : ℝ => α+x*I) 0 by fun_prop).continuousWithinAt
        (s:={(0:ℝ)}ᶜ)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h : x ≠ 0 := hx
    simp [h]
  intro h
  obtain ⟨x,hx⟩ := (ht.eventually h).exists
  simp [ha] at hx

end XXZ.Step65.Station
end

/-! The normalized site displacement exists by the homogeneous
specialization. It suffices to estimate it on the imaginary axis
arbitrarily near the resonance, in the same physical column. -/
noncomputable section
open Polynomial Complex Matrix Filter
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step60.Free.Reflection
  Step61.Orbit Step61.Chart Step61.Auxiliary Step61.Fixed.Comparison Step61.Site Det
variable {n m d : ℕ} {P : Formula n} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {R c K : ℝ}

def inverseCost (n : ℕ) (R K : ℝ) :=
  (Fintype.card (Index n):ℝ)*(2*((Fintype.card (Word n):ℝ)^2*K)/R^(4*n))

def NodeAxis (P : Formula n) (m d : ℕ) (K : ℝ) :=
  ∀ᶠ z in 𝓝[≠] Step60.Fusion.angle d m, z.re=0 → ∀ θ : FcSite n, (∀ i, ‖θ i‖ ≤ 1/8) →
    ∀ j s t, ‖scaleMatrix n (δ m z) (recovered P (z,θ)) j s t‖ ≤ K

def CurveData (P : Formula n) (c : ℝ) :=
  ∀ z, Pivots n z → z.re=0 →
    (∀ θ, Eligible P z θ) ∧ Step61.Site.Station.Curves P z (c*‖sinh z‖)

theorem pole_variation (h : Homogeneous n m d U H A B τ) (hr : UnscaledRead P)
    (hm : 2 ≤ m) (hd : d.Coprime m) (i : Word n)
    (hc : CurveData P c) (hc' : c ≤ 1) (hR : 0 < R) (hK : 0 ≤ K)
    (hb : R < c*‖sinh (Step60.Fusion.angle d m)‖) (hu : NodeAxis P m d K) :
    Orbits.NodeVariation n m d (inverseCost n R K) (A i) (B i) := by
  intro y
  obtain ⟨e,he,he'⟩ := h.variations hm hd i y
  refine ⟨e,he,he',?_⟩
  have ht := he.continuousAt.norm.tendsto.mono_left (nhdsWithin_le_nhds
    (s:={Step60.Fusion.angle d m}ᶜ))
  have ha : (Step60.Fusion.angle d m).re = 0 := by simp [Step60.Fusion.angle,←mul_div_assoc]
  have hv : ∀ᶠ z in 𝓝[≠] Step60.Fusion.angle d m, R < c*‖sinh z‖ :=
    ((show ContinuousAt (fun z => c*‖sinh z‖) (Step60.Fusion.angle d m) by fun_prop).eventually
      (lt_mem_nhds hb)).filter_mono nhdsWithin_le_nhds
  refine le_of_tendsto_of_frequently ht ?_
  apply ((axis_limit ha).and_eventually
    (hv.and (hu.and ((near_regular n _).and ((Jac.delta_event hm hd).and
      ((recover_point h hr hm hd i).and he')))))).mono
  rintro z ⟨hi,hz,hθ,hp,hδ,⟨hne,hact⟩,hJ⟩
  have hk : ‖sinh z‖ ≤ 1 := by
    have hz' : z = (z.im:ℂ)*I := by simpa [hi] using (Complex.re_add_im z).symm
    conv_lhs => rw [hz',sinh_mul_I,norm_mul,norm_I,mul_one,←ofReal_sin,norm_real,Real.norm_eq_abs]
    exact Real.abs_sin_le_one _
  have ht1 : c*‖sinh z‖ ≤ 1 := (mul_le_of_le_one_left (norm_nonneg _) hc').trans hk
  let u := unscaled n (δ m z)⁻¹ (data n (A i) (B i) z)
  let v := unscaled n (δ m z)⁻¹ (e z)
  have hder : fderiv ℂ (mapCoeff n (cosh z)) u v = y := by
    have hh := (Jac.partial_has (analytic_original n z u)).fderiv
    change fderiv ℂ (original n z) u = _ at hh
    rw [Step61.Site.original_eq n hp.sinh_ne] at hh
    rw [hh]
    exact hJ
  obtain ⟨hel,hcu⟩ := hc z hp hi
  have hd' := scaled_columns hδ.2 hr hel (hR.trans hz) hcu ht1 hne hact hK (hθ hi)
  have hbound := right_norm (s:=unscaled n (δ m z))
    (by have := hR.trans hz; positivity) hd' v
  rw [hder,restored hδ.2] at hbound
  apply hbound.trans
  unfold inverseCost
  have hch := hR.trans hz
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hR.le hz.le _)) (by positivity)) (norm_nonneg _)

end XXZ.Step65.Station
end

/-! Uniform exponential bound on the inverse after rescaling the
second block. The numerator d enters only through sin (πd/m). -/
noncomputable section
open Set Filter Real Polynomial
open scoped Topology
namespace XXZ.Step65.Station
open Step33 Step37 Step37.FcWronskian Step61.Site Step61.Orbit Arithmetic.Near Step70 Orbits
variable {n m d : ℕ} {x c b : ℝ}

theorem node_data (h0 : 0 < d) (h1 : d < m) :
    Arithmetic.Near.node m d ∈ Ioo (-2:ℝ) 2 ∧ param (Arithmetic.Near.node m d) = Step60.Fusion.angle d m := by
  have hm : (0:ℝ) < m := by exact_mod_cast h0.trans h1
  have ha : (d:ℝ)/m ∈ Ioo (0:ℝ) 1 :=
    ⟨by positivity, (div_lt_one hm).2 (by exact_mod_cast h1)⟩
  have hh := point_mem ha
  have he : Arithmetic.Near.node m d = 2 * point ((d:ℝ)/m) := by
    rw [Arithmetic.Near.node,point,show (d:ℝ)*π/m=π*(d/m) by ring]
  rw [he,param,show 2*point ((d:ℝ)/m)/2=point ((d:ℝ)/m) by ring,
    angleOf_point (Ioo_subset_Icc_self ha), Ray.atAngle,Step60.Fusion.angle]
  refine ⟨⟨by linarith [hh.1],by linarith [hh.2]⟩,?_⟩
  push_cast
  ring

theorem inverse_exponent (_hn : 1 ≤ n) (_hc : 0 < c) (_hc' : c ≤ 1)
    (hx : x ∈ Ioo (-2:ℝ) 2) :
    inverseCost n (exp (-((212-log (c/2))*cost x))) (exp (210*n*cost x)) ≤
    exp ((222+4*(212-log (c/2)))*n*cost x) := by
  have hi : (Fintype.card (Index n):ℝ)*2 ≤ exp (4*n) := by
    have he : Fintype.card (Index n) = n+n := by simp [Index]
    rw [he,Nat.cast_add]
    linarith [add_one_le_exp (4*n)]
  unfold inverseCost
  rw [←mul_div_assoc,←mul_assoc]
  apply (div_le_div_of_nonneg_right (mul_le_mul hi
    (mul_le_mul_of_nonneg_right (dim_exp n) (exp_pos _).le) (by positivity)
    (exp_pos _).le) (by positivity)).trans
  rw [←exp_add,←exp_add,←exp_nat_mul,←exp_sub,exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (one_cost hx)
    (show (0:ℝ) ≤ 12*n by positivity)]

def ValueInput : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ m d : ℕ, 2 ≤ m → m ≤ n → d.Coprime m →
    0 < d → d < m → ∀ {O H A B τ}, Homogeneous n m d O H A B τ →
    ∀ i, NodeValues n m d (exp (C*n*cost (Arithmetic.Near.node m d))) (A i) (B i)

def AxisInput : Prop :=
  ∀ {n m d : ℕ} {P : Formula n}, 2 ≤ m → m ≤ n → d.Coprime m →
    0 < d → d < m → UnscaledRead P → NodeAxis P m d (exp (210*n*cost (Arithmetic.Near.node m d)))

theorem nodes_of_axis (hv : ValueInput) (hu : AxisInput) : NodeBounds := by
  obtain ⟨c,hc,hc',h⟩ := Step61.Site.Station.actual
  obtain ⟨C,hC,hval⟩ := hv
  let b := 222+4*(212-log (c/2))
  have hb : 1 ≤ b := by
    unfold b;linarith [log_nonpos (by positivity : 0 ≤ c/2) (by linarith)]
  refine ⟨max C b,hb.trans (le_max_right C b),?_⟩
  filter_upwards [hval] with n hn
  intro m d hm hm' hd h0 h1
  obtain ⟨hx,hp⟩ := node_data h0 h1
  obtain ⟨P,hP,hz⟩ := h n
  obtain ⟨O,H,A,B,τ,hH⟩ := homogeneous_all n hm hd
  refine ⟨O,H,A,B,τ,hH,fun i => ?_⟩
  have hl (t : ℝ) (ht : t ≤ max C b) :
      exp (t*n*cost (Arithmetic.Near.node m d)) ≤ exp (max C b*n*cost (Arithmetic.Near.node m d)) := by
    have h₀ := one_cost hx
    gcongr
  constructor
  · have hi := hn m d hm hm' hd h0 h1 hH i
    have hc'' := hl C (le_max_left _ _)
    exact ⟨fun j => (hi.a j).trans hc'',fun j => (hi.b j).trans hc'',
      fun j => (hi.du j).trans hc'',fun j => (hi.dv j).trans hc''⟩
  intro y
  have hr := small_radius (show 0 < c/2 by positivity) (by linarith) hx
  rw [hp] at hr
  have he : c/2*‖Complex.sinh (Step60.Fusion.angle d m)‖ < c*‖Complex.sinh (Step60.Fusion.angle d m)‖ :=
    mul_lt_mul_of_pos_right (by linarith) (pos_of_mul_pos_right
      ((exp_pos _).trans_le hr) (by positivity))
  obtain ⟨e,h₁,h₂,h₃⟩ := pole_variation hH hP hm hd i hz hc' (exp_pos _) (by positivity)
    (hr.trans_lt he) (hu hm hm' hd h0 h1 hP) y
  exact ⟨e,h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right
    ((inverse_exponent (by omega : 1 ≤ n) hc hc' hx).trans
      (hl b (le_max_right _ _))) (norm_nonneg _))⟩

end XXZ.Step65.Station
end
theorem XXZ.Step65.Station.axis_input : XXZ.Step65.Station.AxisInput :=
  fun hm hn hd h0 h1 hP => XXZ.Step61.Site.node_axis hm hn hd h0 h1 hP

