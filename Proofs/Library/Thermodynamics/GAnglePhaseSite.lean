import XXZ.PhaseFourGAnglePhaseProduct
import XXZ.PhaseFourGAnglePhaseLimit
import XXZ.PhaseFourGAngleGapTrace
import XXZ.PhaseFourGAnglePotential

/-! Step 70, step70_fusion.md §1 and §7.1. The site term is
h(w) = tanh(w/2) X(w)^(2n). Compute its normal derivative exactly,
including the correction from the tanh factor. The angles may vary
with the chain length. -/
noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase

variable {x l M θ : ℝ}

def actualSite (n : ℕ) (θ : ℝ) (z : ℂ) :=
  siteH (fun y => y^(2*n)) (z+θ*Complex.I)

theorem X_norm (x θ : ℝ) :
    ‖X ((x:ℂ)+θ*Complex.I)‖ = (cosh x-cos θ)/2 := by
  change ‖cylinderSinh x θ ^ 2‖ = _
  rw [norm_pow]
  linarith [cylinderSinh_norm x θ]

theorem X_shift_pi (x θ : ℝ) :
    X ((x:ℂ)+((θ+π:ℝ):ℂ)*Complex.I) = -(1+X ((x:ℂ)+θ*Complex.I)) := by
  rw [X_detX,X_detX,Gaps.detX_cosh,Gaps.detX_cosh]
  push_cast
  rw [add_mul,← add_assoc,Complex.cosh_add_pi_mul_I]
  ring

theorem site_denom (hx : 0 < x) (θ : ℝ) : 0 < cosh x-cos θ :=
  sub_pos.mpr ((cos_le_one _).trans_lt (one_lt_cosh.mpr hx.ne'))

theorem X_ne (hx : 0 < x) (θ : ℝ) : X ((x:ℂ)+θ*Complex.I) ≠ 0 := by
  rw [← norm_pos_iff,X_norm]
  exact half_pos (site_denom hx θ)

theorem hyperbolic_ne (hx : 0 < x) (θ : ℝ) :
    Complex.sinh (((x:ℂ)+θ*Complex.I)/2) ≠ 0 ∧
    Complex.cosh (((x:ℂ)+θ*Complex.I)/2) ≠ 0 := by
  have h := X_ne hx θ
  have h' := X_ne hx (θ+π)
  rw [X_shift_pi,X_scale] at h'
  constructor
  · exact fun h0 => h (by simp [X,h0])
  · exact fun h0 => h' (by simp [h0])

theorem actualSite_regular (hx : 0 < x) (n : ℕ) (θ : ℝ) : Regular (actualSite n θ) x := by
  obtain ⟨hs,hc⟩ := hyperbolic_ne hx θ
  constructor
  · exact mul_ne_zero (by rw [Complex.tanh_eq_sinh_div_cosh]; exact div_ne_zero hs hc)
      (pow_ne_zero _ (X_ne hx θ))
  · unfold actualSite siteH X
    simp only [Complex.tanh_eq_sinh_div_cosh]
    fun_prop (disch:=assumption)

def logDistance (x θ : ℝ) := log ((cosh x-cos θ)/2)

theorem actualSite_log (hx : 0 < x) (n : ℕ) (θ y : ℝ) :
    log ‖actualSite n θ ((x:ℂ)+y*Complex.I)‖ =
      (logDistance x (y+θ) - logDistance x (y+θ+π))/2 + 2*(n:ℝ)*logDistance x (y+θ) := by
  let w := (x:ℂ)+((y+θ:ℝ):ℂ)*Complex.I
  have hw : (x:ℂ)+y*Complex.I+θ*Complex.I = w := by
    unfold w
    push_cast
    ring
  obtain ⟨hs,hc⟩ := hyperbolic_ne hx (y+θ)
  have h₁ : logDistance x (y+θ) = 2*log ‖Complex.sinh (w/2)‖ := by
    rw [logDistance,← X_norm,X,norm_pow,log_pow,Nat.cast_ofNat]
  have h₂ : logDistance x (y+θ+π) = 2*log ‖Complex.cosh (w/2)‖ := by
    rw [logDistance,← X_norm,X_shift_pi,norm_neg,X_scale,norm_pow,log_pow,Nat.cast_ofNat]
  have hn : ‖X w‖ ≠ 0 := norm_ne_zero_iff.mpr (X_ne hx (y+θ))
  rw [actualSite,siteH,hw,Complex.tanh_eq_sinh_div_cosh,norm_mul,norm_pow,norm_div,
    log_mul (div_ne_zero (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hc))
      (pow_ne_zero _ hn),
    log_div (norm_ne_zero_iff.mpr hs) (norm_ne_zero_iff.mpr hc),log_pow,h₁,h₂,
    show log ‖X w‖ = 2*log ‖Complex.sinh (w/2)‖ by rw [X,norm_pow,log_pow,Nat.cast_ofNat]]
  unfold w
  push_cast
  ring

theorem logDistance_deriv (hx : 0 < x) (θ : ℝ) :
    HasDerivAt (fun y => logDistance x (y+θ)) (siteKernel θ x) 0 := by
  have hd := (((hasDerivAt_id' (0:ℝ)).add_const θ).cos.const_sub (cosh x)).div_const 2
  have hh := hd.log (by simpa using (half_pos (site_denom hx θ)).ne')
  simp only [zero_add,mul_one,neg_neg] at hh
  simpa only [logDistance,siteKernel,div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)] using hh

theorem actualSite_vertical (hx : 0 < x) {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    vertical n x (actualSite n θ) =
      siteKernel θ x + (1/(4*(n:ℝ)))*(siteKernel θ x-siteKernel (θ+π) x) := by
  have h := logDistance_deriv hx θ
  have ht := (((h.sub (logDistance_deriv hx (θ+π))).div_const 2).add
    (h.const_mul (2*(n:ℝ))))
  have he : (fun y : ℝ => log ‖actualSite n θ ((x:ℂ)+y*Complex.I)‖) =
      (fun y => (logDistance x (y+θ)-logDistance x (y+(θ+π)))/2 + 2*(n:ℝ)*logDistance x (y+θ)) := by
    funext y
    rw [actualSite_log hx,add_assoc y θ π]
  have hv : deriv (fun y => (logDistance x (y+θ)-logDistance x (y+(θ+π)))/2 +
      2*(n:ℝ)*logDistance x (y+θ)) 0 =
      (siteKernel θ x-siteKernel (θ+π) x)/2 + 2*(n:ℝ)*siteKernel θ x := ht.deriv
  rw [vertical,he,hv]
  have hp : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  field_simp
  ring

theorem siteKernel_continuousAt (hx : 0 < x) (θ : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => siteKernel p.1 p.2) (θ,x) := by
  unfold siteKernel
  exact (continuous_sin.comp continuous_fst).continuousAt.div
    ((continuous_cosh.comp continuous_snd).sub (continuous_cos.comp continuous_fst)).continuousAt
      (site_denom hx θ).ne'

def siteCorrection (p : ℝ × ℝ) (x : ℝ) :=
  siteKernel p.1 x + p.2 * (siteKernel p.1 x - siteKernel (p.1+π) x)

theorem actualSite_uniform (hl : 0 < l) {θs : ℕ → ℝ} (ht : Tendsto θs atTop (𝓝 θ)) (M : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (actualSite n (θs n)))
      (siteKernel θ) atTop (Icc l M) := by
  have hp : Tendsto (fun n : ℕ => (θs n,1/(4*(n:ℝ)))) atTop (𝓝 (θ,0)) :=
    ht.prodMk_nhds (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<4)))
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hu : ∀ᶠ p : ℝ × ℝ in 𝓝 (θ,0), ∀ x ∈ Icc l M,
      dist (siteKernel θ x) (siteCorrection p x) < ε := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro x hx
    have hx' := hl.trans_le hx.1
    let z : (ℝ × ℝ) × ℝ := ((θ,0),x)
    have h₁ : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => siteKernel θ q.2) z :=
      (siteKernel_continuousAt hx' θ).comp_of_eq
        (f:=fun q : (ℝ × ℝ) × ℝ => (θ,q.2)) (by fun_prop) rfl
    have h₂ : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => siteKernel q.1.1 q.2) z :=
      (siteKernel_continuousAt hx' θ).comp_of_eq
        (f:=fun q : (ℝ × ℝ) × ℝ => (q.1.1,q.2)) (by fun_prop) rfl
    have h₃ : ContinuousAt (fun q : (ℝ × ℝ) × ℝ => siteKernel (q.1.1+π) q.2) z :=
      (siteKernel_continuousAt hx' (θ+π)).comp_of_eq
        (f:=fun q : (ℝ × ℝ) × ℝ => (q.1.1+π,q.2)) (by fun_prop) rfl
    have hc : ContinuousAt (fun q : (ℝ × ℝ) × ℝ =>
        dist (siteKernel θ q.2) (siteCorrection q.1 q.2)) z :=
      h₁.dist (h₂.add ((continuous_snd.comp continuous_fst).continuousAt.mul (h₂.sub h₃)))
    exact hc.eventually (gt_mem_nhds (by simpa [z,siteCorrection] using hε))
  filter_upwards [eventually_gt_atTop 0,hp.eventually hu] with n hn hh x hx
  rw [actualSite_vertical (hl.trans_le hx.1) hn]
  exact hh x hx

variable {α : ℝ} {t : Contour.Extension α} {F : ℕ → Factors}

theorem limits_of_fusion (hl : 0 < l) {θ ψ : ℕ → ℝ}
    (ht : Tendsto θ atTop (𝓝 (π-t.σ*π*t.A)))
    (hg : Tendsto ψ atTop (𝓝 (π-t.σ*π*(t.A-2*t.B))))
    (hT : ∀ n, (F n).T = actualSite n (θ n))
    (hG : ∀ n, (F n).G = actualSite n (ψ n))
    (hr : ∀ᶠ n in atTop, ∀ x ∈ Icc l M,
      Regular (F n).U x ∧ Regular (F n).Z x ∧ Regular (F n).W x)
    (hU : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).U) (limitU t) atTop (Icc l M))
    (hZ : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).Z) (limitZ t) atTop (Icc l M))
    (hW : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (F n).W) (limitW t) atTop (Icc l M)) :
    Limits t F (Icc l M) := by
  refine ⟨?_,hU,hZ,hW,?_,?_⟩
  · filter_upwards [hr] with n hn x hx
    obtain ⟨hu,hz,hw⟩ := hn x hx
    refine ⟨hu,hz,hw,?_,?_⟩
    · rw [hT]
      exact actualSite_regular (hl.trans_le hx.1) n _
    · rw [hG]
      exact actualSite_regular (hl.trans_le hx.1) n _
  · simp_rw [hT]
    exact actualSite_uniform hl ht M
  · simp_rw [hG]
    exact actualSite_uniform hl hg M

end XXZ.Step70.Angles.Phase
end

noncomputable section
open Real Set Filter
open scoped Topology
namespace XXZ.Step70.Angles.Phase

theorem X_cosh (w : ℂ) : X w = (Complex.cosh w-1)/2 := by
  have h := Complex.cosh_two_mul (w/2)
  rw [Complex.cosh_sq,show 2*(w/2)=w by ring] at h
  rw [X,h]
  ring

theorem actualSite_period (n : ℕ) (θ : ℝ) (m : ℤ) :
    actualSite n (θ+m*(2*π)) = actualSite n θ := by
  funext z
  have he : z + ((θ+m*(2*π):ℝ):ℂ)*Complex.I =
      (z+θ*Complex.I)+m*(2*π*Complex.I) := by
    push_cast
    ring
  have hh : ((z+θ*Complex.I)+m*(2*π*Complex.I))/2 =
      (z+θ*Complex.I)/2 + m*(π*Complex.I) := by ring
  rw [actualSite,actualSite,siteH,siteH,he,hh,Complex.tanh_periodic.int_mul m _,
    X_cosh,X_cosh,Complex.cosh_periodic.int_mul m _]

variable {α l M : ℝ} (t : Contour.Extension α)

def evalAngle (β : ℝ) (i : ℤ) :=
  π*t.m + (2*(i:ℝ) - t.u - 2*t.v)*(π*β)

def tAngle (β : ℝ) := evalAngle t β (t.u+t.v:ℕ)

def gAngle (β : ℝ) := evalAngle t β (t.u+2*t.v:ℕ) - (1-(t.n:ℝ))*(2*π)

theorem tAngle_eq : tAngle t α = π-t.σ*π*t.A := by
  rw [← t.first,tAngle,evalAngle]
  push_cast
  ring

theorem gAngle_eq : gAngle t α = π-t.σ*π*(t.A-2*t.B) := by
  rw [gAngle,evalAngle]
  push_cast
  linear_combination t.first + 2*t.second

theorem limits_of_data {β : ℕ → ℝ} (D : ℕ → ℂ → Fusion.Data)
    (hl : 0 < l) (hβ : Tendsto β atTop (𝓝 α))
    (hh : ∀ n z i, (D n z).h i = actualSite n (evalAngle t (β n) i) z)
    (hr : ∀ᶠ n in atTop, ∀ x ∈ Icc l M,
      Regular (Factors.ofData t (D n)).U x ∧ Regular (Factors.ofData t (D n)).Z x ∧
        Regular (Factors.ofData t (D n)).W x)
    (hU : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (Factors.ofData t (D n)).U)
      (limitU t) atTop (Icc l M))
    (hZ : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (Factors.ofData t (D n)).Z)
      (limitZ t) atTop (Icc l M))
    (hW : TendstoUniformlyOn (fun (n : ℕ) x => vertical n x (Factors.ofData t (D n)).W)
      (limitW t) atTop (Icc l M)) :
    Limits t (fun n => Factors.ofData t (D n)) (Icc l M) := by
  have ht : Continuous (tAngle t) := by unfold tAngle evalAngle; fun_prop
  have hg : Continuous (gAngle t) := by unfold gAngle evalAngle; fun_prop
  refine limits_of_fusion (θ:=tAngle t ∘ β) (ψ:=gAngle t ∘ β) hl ?_ ?_ ?_ ?_ hr hU hZ hW
  · rw [← tAngle_eq]
    exact (ht.tendsto α).comp hβ
  · rw [← gAngle_eq]
    exact (hg.tendsto α).comp hβ
  · intro n
    funext z
    exact hh n z _
  · intro n
    funext z
    change (D n z).h (t.u+2*t.v:ℕ) = actualSite n (gAngle t (β n)) z
    rw [hh,← actualSite_period n (gAngle t (β n)) (1-t.n)]
    congr 2
    unfold gAngle
    push_cast
    ring

end XXZ.Step70.Angles.Phase
end
