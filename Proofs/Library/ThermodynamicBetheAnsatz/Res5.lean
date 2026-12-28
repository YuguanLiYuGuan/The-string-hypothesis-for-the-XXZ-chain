import AnnalsGibbs.ClaudeTBARes4
import AnnalsGibbs.ClaudeTBASplitC4
import AnnalsGibbs.ClaudeTBAOdd

/-!
# (5.20)-(5.23) off resonance, with the premises of Theorem A(i)

Let 0 < α = p/s ≤ 1/2 in lowest terms; s = D_J = u_J + v_J is the length of the last row of the table of Section 4.3.  The
premises (P1)-(P3) of Section 3.2 at D = s give (3.14), hence U = lim A'/(rLA) for A = F_{0s}.  The module proves

* `split_last`: (3.14) at the last level in the variable w = x + i(π+y), with U(w) = φ'(w)/φ(w) - d_s(w-iπ),
* `calU_last`: U = ∂(ℋ + I_s) with the function I_s of (3.16) and (4.28), ∂ = ∂_x - i∂_y, ℋ = log|φ|,
* `calP_last`: 𝒫 = (U + μ_s - μ_0)/2 of (5.21) together with (5.24) is the function 𝒫 used in the theorems on the roots,
* `sum_last`, `sum_last_of`: (5.20) from the chain with free ends; it reads μ_0(w) + μ_s(w) = d_s(w-iπ),
* `van_off`: (5.23) along the lengths of one parity if the multiplier (2.4) of this parity is not identically one,
* `limitDp_off`: (5.23) if this holds for both parities.

The inputs of Section 5.3 about the finite chains are collected in `LastLevel`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Res
open Axis Lim Seg Plane InnerProductSpace Smooth Har Ang Inv

/-! ### Logarithmic derivatives of functions with the same modulus -/

/-- Two holomorphic functions with the same modulus near w have the same logarithmic derivative at w. -/
theorem logDeriv_of_norm {f g : ℂ → ℂ} {w : ℂ} (hf : DifferentiableAt ℂ f w) (hg : DifferentiableAt ℂ g w)
    (h : ∀ᶠ v in 𝓝 w, ‖f v‖ = ‖g v‖) : logDeriv f w = logDeriv g w := by
  rcases eq_or_ne (f w) 0 with h0 | h0
  · have h1 : g w = 0 := by
      have h2 := h.self_of_nhds
      rw [h0, norm_zero] at h2
      exact norm_eq_zero.1 h2.symm
    rw [logDeriv_apply, logDeriv_apply, h0, h1, div_zero, div_zero]
  · have h1 : g w ≠ 0 := fun h2 => h0 (by
      have h3 := h.self_of_nhds
      rw [h2, norm_zero] at h3
      exact norm_eq_zero.1 h3)
    have key : ∀ c : ℂ, (logDeriv f w * c).re = (logDeriv g w * c).re := fun c => by
      have l : HasDerivAt (fun t : ℝ => w + t * c) c 0 := by
        simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const c).const_add w
      have e : w + ((0:ℝ):ℂ) * c = w := by simp
      have d : ∀ {f : ℂ → ℂ}, DifferentiableAt ℂ f w → f w ≠ 0 →
          HasDerivAt (fun t : ℝ => Real.log ‖f (w + t * c)‖) (logDeriv f w * c).re 0 := fun {f} hf h0 => by
        have h2 : HasDerivAt (fun t : ℝ => f (w + t * c)) (deriv f w * c) 0 := by
          have h3 : HasDerivAt f (deriv f w) (w + ((0:ℝ):ℂ) * c) := by rw [e]; exact hf.hasDerivAt
          exact HasDerivAt.comp (h₂ := f) (h := fun t : ℝ => w + t * c) (0:ℝ) h3 l
        have h3 := hasDerivAt_log_norm h2 (by rwa [e])
        rw [e] at h3
        refine h3.congr_deriv ?_
        rw [logDeriv_apply]; congr 1; ring
      refine (d hf h0).unique ((d hg h1).congr_of_eventuallyEq ?_)
      have t1 : Tendsto (fun t : ℝ => w + t * c) (𝓝 0) (𝓝 w) := by
        have h2 := l.continuousAt.tendsto
        rwa [e] at h2
      exact (t1.eventually h).mono fun t ht => by beta_reduce; rw [ht]
    have k1 := key 1
    have k2 := key Complex.I
    rw [mul_one, mul_one] at k1
    rw [Complex.mul_I_re, Complex.mul_I_re] at k2
    exact Complex.ext k1 (neg_injective k2)

/-- F_ij'/F_ij has the period 2πi. -/
theorem logDeriv_zper {α : ℝ} (e : Ends) (L : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {i j : ℕ} (hij : i < j) (m : ℤ)
    {w : ℂ} (hw : w.re ≠ 0) : logDeriv (F i j) (w + m * ((2 * π : ℝ) * Complex.I)) = logDeriv (F i j) w := by
  have hre : (w + m * ((2 * π : ℝ) * Complex.I)).re = w.re := by simp
  have o := open_off (E := ({0} : Set ℝ)) isClosed_singleton
  have d1 := (hF.hol i j hij).differentiableAt (o.mem_nhds (show w.re ∉ ({0} : Set ℝ) from hw))
  have d2 := (hF.hol i j hij).differentiableAt
    (o.mem_nhds (show (w + m * ((2 * π : ℝ) * Complex.I)).re ∉ ({0} : Set ℝ) by rw [hre]; exact hw))
  have e1 : logDeriv (fun v => F i j (v + m * ((2 * π : ℝ) * Complex.I))) w =
      logDeriv (F i j) (w + m * ((2 * π : ℝ) * Complex.I)) := by
    rw [logDeriv_apply, logDeriv_apply, deriv_comp_add_const]
  rw [← e1]
  refine logDeriv_of_norm (DifferentiableAt.comp (g := F i j) (f := fun v : ℂ => v + m * ((2 * π : ℝ) * Complex.I)) w d2
    (by fun_prop)) d1 ?_
  filter_upwards [o.mem_nhds (show w.re ∉ ({0} : Set ℝ) from hw)] with v hv
  exact hF.norm_zper e L r hij m hv

/-! ### (3.14) at the last level -/

/-- U = lim A'/(rLA) of (3.14) at the last level D = s, as a function of w: U(w) = φ'(w)/φ(w) - d_s(w-iπ), φ(w) = sinh(w/2). -/
def Ulast (d : ℂ → ℂ) (w : ℂ) : ℂ := jW w - d (w - π * Complex.I)

section Last
variable {α : ℝ} {J : ℕ} {p : ℤ}

theorem last_width (hJ : Complete α J) : π * (row α J).c = π / (dimR α J : ℕ) := by
  rw [Ang.strip_width hJ]; unfold per dimR; push_cast; rfl

theorem last_one_lt (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) : 1 < dimR α J := by
  have h0 := hJ.pos
  have h1 := hJ.le_half
  have h2 : 0 < dimR α J := Nat.add_pos_left (u_pos α J hJ.one_le) _
  rcases Nat.lt_or_ge 1 (dimR α J) with h3 | h3
  · exact h3
  · have h4 : dimR α J = 1 := by omega
    rw [h4, Nat.cast_one, one_mul] at hp
    have h5 : (0:ℝ) < p := hp ▸ h0
    have h6 : (p:ℝ) < 1 := by rw [← hp]; linarith
    have h7 : 0 < p := by exact_mod_cast h5
    have h8 : p < 1 := by exact_mod_cast h6
    omega

theorem last_coprime (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) : IsCoprime p ((dimR α J : ℕ) : ℤ) := by
  obtain ⟨-, p', h1, h2, -⟩ := hJ.rational
  have h3 : ((dimR α J : ℕ) : ℝ) ≠ 0 := by
    have := last_one_lt hJ hp
    exact_mod_cast (by omega : dimR α J ≠ 0)
  have h4 : ((dimR α J : ℕ) : ℝ) * α = p' := by
    rw [mul_comm]; exact (eq_div_iff h3).1 h1
  have h5 : p = p' := by
    have := hp.symm.trans h4
    exact_mod_cast this
  rw [h5]; exact h2

/-- jW has the period 2πi. -/
theorem jW_zper (w : ℂ) (m : ℤ) : jW (w + m * ((2 * π : ℝ) * Complex.I)) = jW w := by
  have e1 : (w + m * ((2 * π : ℝ) * Complex.I)) / 2 = w/2 + m * (π * Complex.I) := by push_cast; ring
  unfold jW
  rw [e1, sinh_int, cosh_int]
  have h1 : ((-1:ℂ)^m) ≠ 0 := zpow_ne_zero _ (by norm_num)
  rcases eq_or_ne (Complex.sinh (w/2)) 0 with h0 | h0
  · rw [h0]; simp
  · field_simp

/-- The points ζ = w - iπ with w = x + i(π+y), |y| < π/s, x ≠ 0. -/
theorem last_mem (hJ : Complete α J) {w : ℂ} (hw : w ∈ Str (dimR α J)) :
    w - π * Complex.I ∈ offLines (π * (row α J).c) {0} := by
  refine ⟨?_, by simpa using hw.2⟩
  rw [last_width hJ, show (w - π * Complex.I).im = w.im - π by simp]
  exact hw.1

/-- sη₀ = iπp at the last level, as an identity for the heights. -/
theorem last_height (hp : ((dimR α J : ℕ) : ℝ) * α = p) : ((dimR α J : ℕ) : ℝ) * (π*α) = π * p := by rw [← hp]; ring

/-- At the last level φ_s = π - πp.  Hence the spectral parameter ζ + iφ_s - sη₀ of Section 3.2 with ζ = w - iπ is w - 2πip. -/
theorem last_shift (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (w : ℂ) :
    shiftD (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) = w + ((-p : ℤ) : ℂ) * ((2 * π : ℝ) * Complex.I) := by
  have ed : (row α J).d = 0 := hJ.d_last
  have eD := last_height hp
  have ep : Ang.phD α J = π - π * p := by
    have : Ang.phD α J = π * (1 - (row α J).σ * (row α J).d) - ((dimR α J : ℕ) : ℝ) * (π*α) := by
      unfold Ang.phD dimR; push_cast; ring
    rw [this, ed, eD]; ring
  unfold shiftD
  rw [eD, ep]; push_cast; ring

/-- G_s'/(2G_s) = φ'/φ at the last level, G_s being the product of the two edge factors 𝗌(u_0) and 𝗌(u_s). -/
theorem last_edge (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) {w : ℂ} (hw : w ∈ Str (dimR α J)) :
    logDeriv (fun ζ => edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ *
      Inv.edgeD Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ) (w - π * Complex.I) / 2 = jW w := by
  have eD := last_height hp
  have f1 : ∀ ζ, Inv.edgeD Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ =
      (-1:ℂ)^p * edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ := fun ζ => by
    unfold Inv.edgeD edge0
    have : ((dimR α J : ℕ) : ℂ) * (((π*α : ℝ) : ℂ) * Complex.I) = p * (π * Complex.I) := by
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, eD]; push_cast; ring
    rw [this, sinh_int]
  have f2 : HasDerivAt (edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J))
      (Complex.cosh (shiftD (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) / 2) * (1/2)) (w - π * Complex.I) := by
    have l : HasDerivAt (fun ζ : ℂ => shiftD (π*α) (Ang.phD α J) (dimR α J) ζ / 2) (1/2) (w - π * Complex.I) := by
      unfold shiftD
      exact ((hasDerivAt_id (w - π * Complex.I)).add_const _).div_const 2
    exact l.csinh
  have f3 : edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) ≠ 0 :=
    sinh_row hJ.isLen hJ.one_le le_rfl (offLines_sub _ _ (last_mem hJ hw))
  have c0 : ((-1:ℂ)^p) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have f4 := f2.mul (f2.const_mul ((-1:ℂ)^p))
  have f5 : (fun ζ => edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ *
      Inv.edgeD Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ) = fun ζ => edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ *
        ((-1:ℂ)^p * edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ) := funext fun ζ => by rw [f1]
  have f6 : jW w = Complex.cosh (shiftD (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) / 2) /
      (2 * edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I)) := by
    rw [← jW_zper w (-p), ← last_shift hJ hp]; rfl
  rw [logDeriv_apply, f5, f1 (w - π * Complex.I), f6]
  have f7 := f4.deriv
  rw [show deriv (fun ζ => edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ *
    ((-1:ℂ)^p * edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) ζ)) (w - π * Complex.I) = _ from f7]
  generalize edge0 Complex.sinh (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) = E at f3 ⊢
  generalize Complex.cosh (shiftD (π*α) (Ang.phD α J) (dimR α J) (w - π * Complex.I) / 2) = C
  generalize (-1:ℂ)^p = c at c0 ⊢
  field_simp
  ring

/-- **(3.14) at the last level.**  Let α = p/s ≤ 1/2, s = u_J + v_J.  By (P1) and (P2) at D = s, A'/(rLA) → U in probability,
uniformly on compact subsets of |y| < π/s, x ≠ 0, where A = F_{0s} at w = x + i(π+y) and U(w) = φ'(w)/φ(w) - d_s(x+iy). -/
theorem split_last {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)}
    [∀ L, IsProbabilityMeasure (P L)] (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {f : ℝ → ℝ} {d : ℂ → ℂ} (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α J) f d) :
    ProbZero P (Str (dimR α J)) fun L a w => logDeriv (F L a 0 (dimR α J)) w / ((e.r * L : ℕ) : ℂ) - Ulast d w := by
  intro K hK hKs ε hε
  obtain ⟨m, hm⟩ := phD_int α J
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α J) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have hD : 0 < dimR α J := Nat.add_pos_left (u_pos α J hJ.one_le) _
  have hT : 0 < π * (row α J).c := by rw [last_width hJ]; exact div_pos Real.pi_pos (Nat.cast_pos.2 hD)
  have hg : Continuous fun w : ℂ => w - π * Complex.I := by fun_prop
  have hKU : (fun w : ℂ => w - π * Complex.I) '' K ⊆ offLines (π * (row α J).c) {0} := by
    rintro _ ⟨w, h1, rfl⟩
    exact last_mem hJ (hKs h1)
  have key := eq_314 (P := P) (d := d) Complex.differentiable_sinh Complex.differentiable_cosh e hT hG hF hD h34.hol
    (fun ζ hζ => sinh_row hJ.isLen hJ.one_le le_rfl hζ) h34.p1 h34.p2 (hK.image hg) hKU hε
  refine prob_mono key (Eventually.of_forall fun L ω hω h3 => ?_)
  obtain ⟨w, h1, h4⟩ := hω
  have h5 := (h3 (w - π * Complex.I) (mem_image_of_mem _ h1)).2.2.2
  rw [last_edge hJ hp (hKs h1), last_shift hJ hp, logDeriv_zper e L (r L ω) (hF L ω) hD (-p) (hKs h1).2] at h5
  exact absurd h5 (not_lt.2 h4)

/-! ### U = ∂(ℋ + I_s) -/

/-- Two holomorphic functions on the strip |Im w| < t without the line Re w = 0 that agree at the real points x ≠ 0 are equal. -/
theorem eqOn_off {t : ℝ} (ht : 0 < t) {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (offLines t {0}))
    (hg : DifferentiableOn ℂ g (offLines t {0})) (h : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → f x = g x) : EqOn f g (offLines t {0}) := by
  have half : ∀ U : Set ℂ, IsOpen U → Convex ℝ U → U ⊆ offLines t {0} → ∀ x₁ : ℝ, (x₁ : ℂ) ∈ U → EqOn f g U := by
    intro U hU hUc hUs x₁ hx₁
    refine ((hf.mono hUs).analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq ((hg.mono hUs).analyticOnNhd hU)
      hUc.isPreconnected hx₁ ?_
    have h2 : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] x₁) (𝓝[≠] (x₁ : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x₁).mono_left nhdsWithin_le_nhds, by
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact fun h => hx (Complex.ofReal_injective h)⟩
    refine h2.frequently (Eventually.frequently ?_)
    filter_upwards [(tendsto_nhdsWithin_iff.1 h2).1.eventually (hU.mem_nhds hx₁)] with x hx
    refine h x fun h3 => (hUs hx).2 ?_
    rwa [Complex.ofReal_re]
  intro w hw
  rcases lt_or_gt_of_ne (show w.re ≠ 0 from hw.2) with h2 | h2
  · refine half (Smooth.strip t ∩ {w | w.re < 0}) ((strip_open t).inter (isOpen_lt Complex.continuous_re continuous_const))
      ((strip_convex t).inter (convex_halfSpace_re_lt 0)) (fun w hw => ⟨hw.1, (show w.re < 0 from hw.2).ne⟩) (-1)
      ⟨real_mem ht _, ?_⟩ ⟨hw.1, h2⟩
    change ((-1:ℝ):ℂ).re < 0
    rw [Complex.ofReal_re]; norm_num
  · refine half (Smooth.strip t ∩ {w | 0 < w.re}) ((strip_open t).inter (isOpen_lt continuous_const Complex.continuous_re))
      ((strip_convex t).inter (convex_halfSpace_re_gt 0)) (fun w hw => ⟨hw.1, (show 0 < w.re from hw.2).ne'⟩) 1
      ⟨real_mem ht _, ?_⟩ ⟨hw.1, h2⟩
    change 0 < ((1:ℝ):ℂ).re
    rw [Complex.ofReal_re]; norm_num

/-- Let d be holomorphic on the strip |Im w| < t without the line Re w = 0 and imaginary at the real points x ≠ 0, and let I be
harmonic in the strip, zero on the real axis and with the derivative ∂_yI(x,0) = Im d(x), x ≠ 0.  Then ∂_xI - i∂_yI = -d. -/
theorem partial_eq {t : ℝ} (ht : 0 < t) {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (offLines t {0}))
    (h0 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).re = 0) {I : ℂ → ℝ} (hI : HarmonicOnNhd I (Smooth.strip t)) (i0 : ∀ x : ℝ, I x = 0)
    (i1 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → HasDerivAt (fun y : ℝ => I (x + y * Complex.I)) (d x).im 0) {w : ℂ}
    (hw : w ∈ offLines t {0}) :
    ((fderiv ℝ I w 1 : ℝ) : ℂ) - Complex.I * ((fderiv ℝ I w Complex.I : ℝ) : ℂ) = -d w := by
  have dI : ∀ w ∈ Smooth.strip t, DifferentiableAt ℝ I w := fun w hw => (hI w hw).1.differentiableAt (by norm_num)
  refine eqOn_off ht (f := fun w => ((fderiv ℝ I w 1 : ℝ) : ℂ) - Complex.I * ((fderiv ℝ I w Complex.I : ℝ) : ℂ))
    (g := fun w => -d w) (fun w hw => (HarmonicAt.differentiableAt_complex_partial (hI w hw.1)).differentiableWithinAt) hd.neg
    (fun x hx => ?_) hw
  have a1 : fderiv ℝ I x 1 = 0 := by
    have h2 := (dI _ (real_mem ht x)).hasFDerivAt.comp_hasDerivAt x (Smooth.hasDerivAt_horiz x)
    have h3 : HasDerivAt (I ∘ fun x : ℝ => (x : ℂ)) 0 x := by
      have e : (I ∘ fun x : ℝ => (x : ℂ)) = fun _ => 0 := funext i0
      rw [e]; exact hasDerivAt_const x 0
    exact h2.unique h3
  have a2 : fderiv ℝ I x Complex.I = (d x).im := by
    have h1 : DifferentiableAt ℝ I ((x:ℂ) + ((0:ℝ):ℂ) * Complex.I) := by
      rw [Complex.ofReal_zero, zero_mul, add_zero]; exact dI _ (real_mem ht x)
    have h2 := h1.hasFDerivAt.comp_hasDerivAt (0:ℝ) (Smooth.hasDerivAt_vert x 0)
    rw [Complex.ofReal_zero, zero_mul, add_zero] at h2
    exact h2.unique (i1 x hx)
  rw [a1, a2]
  refine Complex.ext ?_ ?_
  · simp [h0 x hx]
  · simp

theorem jW_mul {w : ℂ} (h : Complex.sinh (w/2) ≠ 0) (c : ℂ) :
    Complex.cosh (w/2) * (c/2) / Complex.sinh (w/2) = jW w * c := by
  unfold jW
  generalize Complex.cosh (w/2) = C
  generalize Complex.sinh (w/2) = S at h ⊢
  field_simp

/-- The derivative of log|sinh(w/2)| along a curve. -/
theorem log_sinh_curve {g : ℝ → ℂ} {c : ℂ} {t : ℝ} (hg : HasDerivAt g c t) (h : (g t).re ≠ 0) :
    HasDerivAt (fun t => Real.log ‖Complex.sinh (g t / 2)‖) (jW (g t) * c).re t := by
  have s0 : Complex.sinh (g t / 2) ≠ 0 := Har.sinh_ne (by rw [Complex.div_ofNat_re]; exact div_ne_zero h two_ne_zero)
  have h1 := hasDerivAt_log_norm (HasDerivAt.comp (h₂ := Complex.sinh) (h := fun t => g t / 2) t (Complex.hasDerivAt_sinh _)
    (hg.div_const 2)) s0
  simp only [Function.comp_apply] at h1
  rwa [jW_mul s0] at h1

/-- The two partial derivatives of ℋ(w) = log|sinh(w/2)| at w = x + i(π+y). -/
theorem partial_H {x y : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun x' : ℝ => Real.log ‖Complex.sinh (wL (x', π + y) / 2)‖) (jW (wp (x, y))).re x ∧
      HasDerivAt (fun y' : ℝ => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖) (-(jW (wp (x, y))).im) y := by
  have r : (wL (x, π + y)).re ≠ 0 := by rw [wL_re]; exact hx
  constructor
  · have l : HasDerivAt (fun x' : ℝ => wL (x', π + y)) 1 x := by
      change HasDerivAt (fun x' : ℝ => (x':ℂ) + ((π + y : ℝ):ℂ) * Complex.I) 1 x
      exact (Smooth.hasDerivAt_horiz x).add_const _
    have h1 := log_sinh_curve (g := fun x' : ℝ => wL (x', π + y)) l r
    rw [mul_one] at h1; exact h1
  · have l : HasDerivAt (fun y' : ℝ => wL (x, π + y')) Complex.I y := by
      have h2 := ((((hasDerivAt_id y).const_add π).ofReal_comp).mul_const Complex.I).const_add (x:ℂ)
      rw [Complex.ofReal_one, one_mul] at h2
      exact h2
    have h1 := log_sinh_curve (g := fun y' : ℝ => wL (x, π + y')) l r
    rw [Complex.mul_I_re] at h1; exact h1

/-- The two partial derivatives of a function on ℝ² that is differentiable as a function of x + iy. -/
theorem partial_I {I : ℝ → ℝ → ℝ} {G : ℂ → ℝ} (hG : ∀ w, G w = I w.re w.im) {x y : ℝ}
    (h : DifferentiableAt ℝ G (x + y * Complex.I)) :
    HasDerivAt (fun x' : ℝ => I x' y) (fderiv ℝ G (x + y * Complex.I) 1) x ∧
      HasDerivAt (fun y' : ℝ => I x y') (fderiv ℝ G (x + y * Complex.I) Complex.I) y := by
  constructor
  · have h1 := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun x' : ℝ => (x':ℂ) + y * Complex.I) x h.hasFDerivAt
      ((Smooth.hasDerivAt_horiz x).add_const ((y:ℂ) * Complex.I))
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun x' => ?_)
    simp [hG]
  · have h1 := HasFDerivAt.comp_hasDerivAt (l := G) (f := fun y' : ℝ => (x:ℂ) + y' * Complex.I) y h.hasFDerivAt
      (Smooth.hasDerivAt_vert x y)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y' => ?_)
    simp [hG]

/-- **(5.21), the function U.**  With the function I_s of (3.16) and (4.28), U = ∂(ℋ + I_s) at w = x + i(π+y), |y| < π/s, x ≠ 0,
where ∂ = ∂_x - i∂_y and ℋ(w) = log|φ(w)|. -/
theorem calU_last (hJ : Complete α J) {b z : ℝ} {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (offLines (π * (row α J).c) {0})) (h0 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).re = 0)
    (h3 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).im = π * fDf α (fun i => (hole α b z i).fn) J x) {x y : ℝ}
    (hx : (x, y) ∈ Dom (dimR α J)) :
    calU Is x y = Ulast d (wp (x, y)) := by
  have hy : |y| < π * (row α J).c := by rw [last_width hJ]; exact hx.1
  have hT : 0 < π * (row α J).c := (abs_nonneg y).trans_lt hy
  have ed : (row α J).d = 0 := hJ.d_last
  have hw : (x:ℂ) + y * Complex.I ∈ Smooth.strip (π * (row α J).c) := Smooth.mem_strip hy x
  have k := partial_eq hT hd h0 hIs.harm (fun x => by simpa using hIs.zero x)
    (fun x h5 => by
      have h4 : (fun y : ℝ => Is ((x:ℂ) + y * Complex.I).re ((x:ℂ) + y * Complex.I).im) = Is x := by funext y; simp
      rw [h4]
      refine (hIs.normal x).congr_deriv ?_
      rw [h3 x h5]
      unfold XDf KK
      rw [ed]; simp) (show (x:ℂ) + y * Complex.I ∈ offLines _ {0} from ⟨hw, by simpa using hx.2⟩)
  obtain ⟨x1, y1⟩ := partial_H (y := y) (show x ≠ 0 from hx.2)
  obtain ⟨x2, y2⟩ := partial_I (I := Is) (fun _ => rfl) ((hIs.harm _ hw).1.differentiableAt (by norm_num))
  have e1 : wp (x, y) - π * Complex.I = x + y * Complex.I := by unfold wp wL; push_cast; ring
  have e2 := Complex.re_add_im (jW (wp (x, y)))
  unfold calU Ulast
  rw [(x1.fun_add x2).deriv, (y1.fun_add y2).deriv, e1]
  push_cast
  linear_combination k + e2

/-! ### (5.23) off resonance -/

section Final
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]

/-- The inputs of Section 5.3 about the chains with the ends e at α = p/s, in addition to (P1)-(P3) of Section 3.2.

`line`: for each eigenvector a the branch of its Baxter polynomial in the anisotropy (11_resonance.tex:17-20).
`small`: Proposition 3.2 at the last level, C_*/h_0 → 0 in probability, uniformly on compact subsets of |y| < π/s, x ≠ 0, where
C_* = F_{1s}.
`first`: (5.18), E_L|M_1'/(rL) - (mμ_0+μ_s)| → 0 at almost every w along the filter 𝔉 of lengths; m is the multiplier (2.4) of
the length L.  At the countably many other points a Baxter polynomial at a vertex vanishes and the sums (2.8) have no meaning. -/
structure LastLevel (𝔉 : Filter ℕ) (s : ℕ) (p : ℤ) (α : ℝ) (e : Ends) (P : ∀ L, Measure (Ω L)) {n : ∀ L, Ω L → ℕ}
    (r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool) (ω : ∀ L, Ω L → ℂ) (q : ∀ L, Ω L → ℂ → ℂ → ℂ) (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ)
    (μ₀ μ₁ : ℂ → ℂ) : Prop where
  line : ∀ L a, Line s (eta0 α) (Qplane (r L a)) (ω L a) (q L a)
  small : ProbZero P (Str s) fun L a w => F L a 1 s w / e.h Complex.sinh Complex.cosh (eta0 α) L 0 w
  first : ∀ᵐ x : ℝ × ℝ, x ∈ Dom s → Tendsto (fun L => ∫⁻ a, ‖M1 e s (eta0 α) L (ω L a) (q L a) (wp x) / ((e.r*L : ℕ) : ℂ) -
    (mult e s p (eta0 α) L (wp x) * μ₀ (wp x) + μ₁ (wp x))‖ₑ ∂P L) 𝔉 (𝓝 0)

theorem LastLevel.mono {𝔉 𝔉' : Filter ℕ} (h : 𝔉' ≤ 𝔉) {s : ℕ} {e : Ends} {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ}
    {r : ∀ L a, Fin (n L a) → ℂ ⊕ Bool} {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    {μ₀ μ₁ : ℂ → ℂ} (hl : LastLevel 𝔉 s p α e P r ω q F μ₀ μ₁) : LastLevel 𝔉' s p α e P r ω q F μ₀ μ₁ :=
  ⟨hl.line, hl.small, hl.first.mono fun _ h1 h2 => (h1 h2).mono_left h⟩

theorem Ulast_cont (hJ : Complete α J) {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (offLines (π * (row α J).c) {0})) :
    ContinuousOn (Ulast d) (Str (dimR α J)) := by
  exact ContinuousOn.sub (fun w hw => (jW_cont hw.2).continuousWithinAt)
    (hd.continuousOn.comp (by fun_prop) fun w hw => last_mem hJ hw)

section Chain
variable [∀ L, DiscreteMeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]
  (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) (e : Ends) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
  (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
  {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
  {f : ℝ → ℝ} {d : ℂ → ℂ} (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
    (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α J) f d)
include hJ hr hF h34

/-- d_s is imaginary at the real points x ≠ 0. -/
theorem last_re (he : UnitTwist e) (x : ℝ) (hx : x ∉ ({0} : Set ℝ)) : (d x).re = 0 := by
  obtain ⟨m, hm⟩ := phD_int α J
  have hG : ∀ L ω, MidGeo Complex.sinh Complex.cosh (π*α) (Ang.phD α J) ((-1)^m) {0} (Qplane (r L ω)) := fun L ω => by
    rw [hm]; exact geo_plane (π*α) m (hr L ω)
  have hD : 0 < dimR α J := Nat.add_pos_left (u_pos α J hJ.one_le) _
  have hT : 0 < π * (row α J).c := by rw [last_width hJ]; exact div_pos Real.pi_pos (Nat.cast_pos.2 hD)
  exact (limit_ID (P := P) Complex.differentiable_sinh Complex.differentiable_cosh e he hT hG hF hD h34.hol
    (fun ζ hζ => sinh_row hJ.isLen hJ.one_le le_rfl hζ) h34.p1 h34.p2).1 x hx

include hp

/-- The inputs of `Inputs` from (P1)-(P3) and the inputs of Section 5.3. -/
theorem LastLevel.inputs {𝔉 : Filter ℕ} {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ}
    (hl : LastLevel 𝔉 (dimR α J) p α e P r ω q F μ₀ μ₁) : Inputs 𝔉 (dimR α J) p α e P r ω q F (Ulast d) μ₀ μ₁ :=
  ⟨hl.line, hF, hl.small, split_last hJ hp e r hr hF h34, hl.first⟩

end Chain

/-- **(5.21) with (5.24).**  𝒫 = (U + μ_s - μ_0)/2 with U = ∂(ℋ + I_s) and μ_0 - μ_s from (5.24) is the function 𝒫 of (5.23) used
in the theorems on the roots. -/
theorem calP_last (hJ : Complete α J) {b z : ℝ} {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) {d : ℂ → ℂ}
    (hd : DifferentiableOn ℂ d (offLines (π * (row α J).c) {0})) (h0 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).re = 0)
    (h3 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).im = π * fDf α (fun i => (hole α b z i).fn) J x) {μ₀ μ₁ : ℂ → ℂ}
    {x : ℝ × ℝ} (hx : x ∈ Dom (dimR α J))
    (h524 : μ₀ (wp x) - μ₁ (wp x) = oddP α J b z (wL x)) : (Ulast d (wp x) + μ₁ (wp x) - μ₀ (wp x)) / 2 =
      calP ((row α J).u + (row α J).v : ℕ) Is (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2 := by
  rw [calP_odd, calU_last hJ hIs hd h0 h3 (x := x.1) (y := x.2) hx, ← h524]
  ring

section Limits
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, Countable (Ω L)] {P : ∀ L, Measure (Ω L)} [∀ L, IsProbabilityMeasure (P L)]

/-- **(5.20), eq:sum**, from the inputs for the chain with free ends: μ_0(w) + μ_s(w) = j(w) - U(w) = d_s(w-iπ), j = φ'/φ. -/
theorem sum_last (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} (hF : ∀ L ω, HolExt ((Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (Qplane (r L ω)) (π*α) {0} (F L ω))
    {f : ℝ → ℝ} {d : ℂ → ℂ} (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => (Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => (Ends.op 0 0).r * L)
      (dimR α J) f d)
    {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ}
    (hl : LastLevel atTop (dimR α J) p α (.op 0 0) P r ω q F μ₀ μ₁)
    (c₀ : ContinuousOn μ₀ (Str (dimR α J))) (c₁ : ContinuousOn μ₁ (Str (dimR α J))) {w : ℂ} (hw : w ∈ Str (dimR α J)) :
    μ₀ w + μ₁ w = d (w - π * Complex.I) := by
  have h1 := last_one_lt hJ hp
  rw [(hl.inputs hJ hp (.op 0 0) r hr hF h34).sum h1 hp (sinh_eta0 h1 hp (last_coprime hJ hp)) (Ulast_cont hJ h34.hol) c₀ c₁ hw]
  unfold Ulast; ring

/-- **(5.23) off resonance**, for the lengths of one parity.  Let 0 < α = p/s ≤ 1/2, let (P1)-(P3) hold at the last level D = s,
let the inputs of Section 5.3 and (5.20) hold, and let the multiplier m of the parity k not be identically one.  Then
(rL)⁻¹ Q'(w-η₀)/Q(w-η₀) → 𝒫(w) in measure on compact subsets of |y| < π/s, x ≠ 0, with 𝒫 from (5.21) and (5.24). -/
theorem van_off (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p) {b z : ℝ} (e : Ends) (he : UnitTwist e)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℂ → ℂ} (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α J)
      (fDf α (fun i => (hole α b z i).fn) J) d)
    {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ} {k : ℕ}
    (hl : LastLevel (Par k) (dimR α J) p α e P r ω q F μ₀ μ₁)
    (c₀ : ContinuousOn μ₀ (Str (dimR α J))) (c₁ : ContinuousOn μ₁ (Str (dimR α J)))
    (h20 : ∀ w ∈ Str (dimR α J), μ₀ w + μ₁ w = d (w - π * Complex.I))
    (h524 : ∀ x ∈ Dom (dimR α J), μ₀ (wp x) - μ₁ (wp x) = oddP α J b z (wL x))
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) (hk : ¬ Resonant e (dimR α J) p (eta0 α) k) :
    Van (Par k) (Dom (dimR α J)) P fun L a x => logDeriv (Qplane (r L a)) (wp x - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ) -
      calP ((row α J).u + (row α J).v : ℕ) Is (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x.1 x.2 := by
  have h1 := last_one_lt hJ hp
  have hc := last_coprime hJ hp
  refine ((hl.inputs hJ hp e r hr hF h34).off_resonance h1 hp hc (sinh_eta0 h1 hp hc) (Ulast_cont hJ h34.hol) c₀ c₁
    (fun w hw => by rw [h20 w hw]; unfold Ulast; ring) (Par_le k) (mult_par e _ p _ k) hk).congr
    (Eventually.of_forall fun L a => ae_of_all _ fun x hx => ?_)
  rw [calP_last hJ hIs h34.hol (last_re hJ e r hr hF h34 he) h34.p3 hx (h524 x hx)]

/-- (5.23) in the form used by the theorems on the roots, from the two parity classes of the length. -/
theorem limitDp_last (hJ : Complete α J) (e : Ends) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) {Pc : ℝ → ℝ → ℂ}
    (h : ∀ k < 2, Van (Par k) (Dom (dimR α J)) P fun L a x =>
      logDeriv (Qplane (r L a)) (wp x - eta0 α) / (((e.r*L : ℕ) : ℝ) : ℂ) - Pc x.1 x.2) :
    LimitDp α (π * (row α J).c) Pc P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω) :=
  limitDp_of_van (fun L a => Qplane_zeros (r L a)) (by
    have h1 := (h 0 (by norm_num)).sup (h 1 (by norm_num))
    rwa [Par_sup] at h1) (last_width hJ).le

/-- **(5.20) for two chains.**  The function d_s does not depend on the ends, because its values on the real axis determine it.
Hence the inputs for the chain with free ends give μ_0(w) + μ_s(w) = d_s(w-iπ) for the function d_s of any other chain. -/
theorem sum_last_of {Ω' : ℕ → Type*} [∀ L, MeasurableSpace (Ω' L)] [∀ L, DiscreteMeasurableSpace (Ω' L)] [∀ L, Countable (Ω' L)]
    {P' : ∀ L, Measure (Ω' L)} [∀ L, IsProbabilityMeasure (P' L)] (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p)
    {f : ℝ → ℝ} {d : ℂ → ℂ} (hd : DifferentiableOn ℂ d (offLines (π * (row α J).c) {0}))
    (h0 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).re = 0) (h3 : ∀ x : ℝ, x ∉ ({0} : Set ℝ) → (d x).im = π * f x)
    {n' : ∀ L, Ω' L → ℕ} (r' : ∀ L ω, Fin (n' L ω) → ℂ ⊕ Bool)
    (hr' : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n' L ω)), ∀ i, cylP (r' L ω (σ i)) = reflCyl (cylP (r' L ω i)))
    {F' : ∀ L, Ω' L → ℕ → ℕ → ℂ → ℂ} (hF' : ∀ L ω, HolExt ((Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (Qplane (r' L ω)) (π*α) {0} (F' L ω))
    {d' : ℂ → ℂ} (h34' : SecEst P' (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => (Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F' (fun L => (Ends.op 0 0).r * L)
      (dimR α J) f d')
    {ω' : ∀ L, Ω' L → ℂ} {q' : ∀ L, Ω' L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ}
    (hl' : LastLevel atTop (dimR α J) p α (.op 0 0) P' r' ω' q' F' μ₀ μ₁)
    (c₀ : ContinuousOn μ₀ (Str (dimR α J))) (c₁ : ContinuousOn μ₁ (Str (dimR α J))) :
    ∀ w ∈ Str (dimR α J), μ₀ w + μ₁ w = d (w - π * Complex.I) := fun w hw => by
  have hT : 0 < π * (row α J).c := by
    rw [last_width hJ]; exact div_pos Real.pi_pos (Nat.cast_pos.2 (Nat.add_pos_left (u_pos α J hJ.one_le) _))
  rw [sum_last hJ hp r' hr' hF' h34' hl' c₀ c₁ hw]
  refine eqOn_off hT h34'.hol hd (fun x hx => Complex.ext ?_ ?_) (last_mem hJ hw)
  · rw [last_re hJ (.op 0 0) r' hr' hF' h34' trivial x hx, h0 x hx]
  · rw [h34'.p3 x hx, h3 x hx]

/-- **(5.23) when no parity is resonant.**  Let 0 < α = p/s ≤ 1/2 in lowest terms, and let the multiplier (2.4) of neither
parity of the length be identically one.  Let (P1)-(P3) hold at the last level D = s with the function f_s of (4.28), and let the
inputs of Section 5.3 hold, for the chain in question and for a chain with free ends.  With (5.24) for μ_0 - μ_s,
(rL)⁻¹ Q'(w-η₀)/Q(w-η₀) converges to the function 𝒫 of (5.21), in measure on compact subsets of |y| < π/s, x ≠ 0. -/
theorem limitDp_off {Ω' : ℕ → Type*} [∀ L, MeasurableSpace (Ω' L)] [∀ L, DiscreteMeasurableSpace (Ω' L)] [∀ L, Countable (Ω' L)]
    {P' : ∀ L, Measure (Ω' L)} [∀ L, IsProbabilityMeasure (P' L)] (hJ : Complete α J) (hp : ((dimR α J : ℕ) : ℝ) * α = p)
    {b z : ℝ} (e : Ends) (he : UnitTwist e) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    {d : ℂ → ℂ} (h34 : SecEst P (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F (fun L => e.r * L) (dimR α J)
      (fDf α (fun i => (hole α b z i).fn) J) d)
    {ω : ∀ L, Ω L → ℂ} {q : ∀ L, Ω L → ℂ → ℂ → ℂ} {μ₀ μ₁ : ℂ → ℂ} (hl : LastLevel atTop (dimR α J) p α e P r ω q F μ₀ μ₁)
    {n' : ∀ L, Ω' L → ℕ} (r' : ∀ L ω, Fin (n' L ω) → ℂ ⊕ Bool)
    (hr' : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n' L ω)), ∀ i, cylP (r' L ω (σ i)) = reflCyl (cylP (r' L ω i)))
    {F' : ∀ L, Ω' L → ℕ → ℕ → ℂ → ℂ} (hF' : ∀ L ω, HolExt ((Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (Qplane (r' L ω)) (π*α) {0} (F' L ω))
    {d' : ℂ → ℂ} (h34' : SecEst P' (π*α) (Ang.phD α J) (π * (row α J).c) {0}
      (fun L => (Ends.op 0 0).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F' (fun L => (Ends.op 0 0).r * L)
      (dimR α J) (fDf α (fun i => (hole α b z i).fn) J) d')
    {ω' : ∀ L, Ω' L → ℂ} {q' : ∀ L, Ω' L → ℂ → ℂ → ℂ} (hl' : LastLevel atTop (dimR α J) p α (.op 0 0) P' r' ω' q' F' μ₀ μ₁)
    (c₀ : ContinuousOn μ₀ (Str (dimR α J))) (c₁ : ContinuousOn μ₁ (Str (dimR α J)))
    (h524 : ∀ x ∈ Dom (dimR α J), μ₀ (wp x) - μ₁ (wp x) = oddP α J b z (wL x))
    {Is : ℝ → ℝ → ℝ} (hIs : DataRow α b z J Is) (hk : ∀ k < 2, ¬ Resonant e (dimR α J) p (eta0 α) k) :
    LimitDp α (π * (row α J).c)
      (calP ((row α J).u + (row α J).v : ℕ) Is fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω) :=
  limitDp_last hJ e r fun k h1 => van_off hJ hp e he r hr hF h34 (hl.mono (Par_le k)) c₀ c₁
    (sum_last_of hJ hp h34.hol (last_re hJ e r hr hF h34 he) h34.p3 r' hr' hF' h34' hl' c₀ c₁) h524 hIs (hk k h1)

end Limits

end Final

end Last

#print axioms split_last
#print axioms calU_last
#print axioms calP_last
#print axioms sum_last_of
#print axioms van_off
#print axioms limitDp_off
end XXZ.AnnalsGibbs.TBA.Res
