import AnnalsGibbs.ClaudeTBALineM
import AnnalsGibbs.ClaudeTBAEdgeP
import AnnalsGibbs.ClaudeTBAThmI
import AnnalsGibbs.ClaudeTBAClo

/-!
Theorem A(i) at rational angles α = p/s, 0 < α ≤ 1/2, Δ = cos πα, with the function P of the TBA equations in place of the
pressure p.  The inputs about the finite chains are (3.15) for the lengths D_r = u_r + v_r of all rows, D_J = s included, and the
limit (5.23) of the logarithmic derivative of Q at the argument w - η₀ with the function 𝒫 of (5.21), (5.24).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ} {J : ℕ}

/-! ### The function 𝒫 of (5.21) and (5.24) -/

/-- 𝒫(w) = (U + μ_s - μ_0)/2 at w = x + i(π+y), where U = ∂(ℋ + I_s), ∂ = ∂_x - i∂_y, ℋ(w) = log|φ(w)|, φ(w) = sinh(w/2), and
μ_0 - μ_s = (s/2) ∫ W(u) tanh(s(w̃-u)/2) du, w̃ = w - iπ = x + iy. -/
def calP (s : ℝ) (I : ℝ → ℝ → ℝ) (W : ℝ → ℝ) (x y : ℝ) : ℂ :=
  (1/2 : ℂ) * (((deriv (fun x' => Real.log ‖Complex.sinh (wL (x', π + y) / 2)‖ + I x' y) x : ℝ) : ℂ) -
    Complex.I * ((deriv (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') y : ℝ) : ℂ) -
      ((s/2 : ℝ) : ℂ) * ∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2))

theorem cosh_sq_norm (a b : ℝ) : Complex.normSq (Complex.cosh ((a:ℂ) + b * Complex.I)) = (Real.cosh (2*a) + Real.cos (2*b)) / 2 := by
  have hc : Complex.cosh ((a:ℂ) + b * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  rw [hc, Complex.normSq_add_mul_I, Real.cosh_two_mul, Real.cos_two_mul]
  have h1 := Real.cosh_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  rw [mul_pow, mul_pow]
  linear_combination (Real.cos b ^ 2 - 1/2) * h1 + Real.sinh a ^ 2 * h2

theorem tanh_im (a b : ℝ) : (Complex.tanh ((a:ℂ) + b * Complex.I)).im = Real.sin (2*b) / (Real.cosh (2*a) + Real.cos (2*b)) := by
  have hs : Complex.sinh ((a:ℂ) + b * Complex.I) =
      ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  have hc : Complex.cosh ((a:ℂ) + b * Complex.I) =
      ((Real.cosh a * Real.cos b : ℝ) : ℂ) + ((Real.sinh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
    rw [Complex.cosh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.div_im, cosh_sq_norm, hs, hc]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  have h1 := Real.cosh_sq a
  rw [← sub_div, div_div_eq_mul_div, Real.sin_two_mul]
  congr 1
  linear_combination (2 * Real.sin b * Real.cos b) * h1

theorem tanh_bdd {b : ℝ} (hb : |b| < π/2) (a : ℝ) : ‖Complex.tanh ((a:ℂ) + b * Complex.I)‖ ≤ 1 / Real.cos b := by
  have hc : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  have h1 := cosh_sq_norm a b
  have h2 : Real.cos b * Real.cosh a ≤ ‖Complex.cosh ((a:ℂ) + b * Complex.I)‖ := by
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [← Complex.normSq_eq_norm_sq, h1, Real.cosh_two_mul, Real.cos_two_mul, mul_pow]
    have h3 := Real.cosh_sq a
    have h4 := Real.cos_sq_le_one b
    have h5 := sq_nonneg (Real.sinh a)
    rw [h3]
    nlinarith
  have h3 : ‖Complex.sinh ((a:ℂ) + b * Complex.I)‖ ≤ Real.cosh a := by
    refine abs_le_of_sq_le_sq' ?_ (Real.cosh_pos a).le |>.2
    have hs : Complex.sinh ((a:ℂ) + b * Complex.I) =
        ((Real.sinh a * Real.cos b : ℝ) : ℂ) + ((Real.cosh a * Real.sin b : ℝ) : ℂ) * Complex.I := by
      rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I]; push_cast; ring
    rw [← Complex.normSq_eq_norm_sq, hs, Complex.normSq_add_mul_I, mul_pow, mul_pow]
    have h3 := Real.cosh_sq a
    have h4 := Real.sin_sq_add_cos_sq b
    have h5 := sq_nonneg (Real.cos b)
    nlinarith
  rw [Complex.tanh_eq_sinh_div_cosh, norm_div, div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hc (Real.cosh_pos a)) h2) hc, one_mul]
  calc _ ≤ Real.cosh a * Real.cos b := mul_le_mul_of_nonneg_right h3 hc.le
    _ ≤ _ := by rw [mul_comm]; exact h2

theorem tanh_int {s x y : ℝ} (hb : |s * y / 2| < π / 2) {W : ℝ → ℝ} (hW : Integrable W) :
    Integrable fun u : ℝ => (W u : ℂ) * Complex.tanh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I) := by
  have h3 : 0 < Real.cos (s*y/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hb)
  have c1 : Continuous fun u : ℝ => ((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp ((continuous_const.mul (continuous_const.sub continuous_id)).div_const 2)).add continuous_const
  have c2 : Continuous fun u : ℝ => Complex.tanh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I) := by
    have h1 := (Complex.continuous_sinh.comp c1).div (Complex.continuous_cosh.comp c1) fun u hu => by
      have h2 := cosh_sq_norm (s*(x-u)/2) (s*y/2)
      have h6 : Complex.cosh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I) = 0 := hu
      rw [h6, map_zero] at h2
      have h4 := Real.cos_two_mul (s*y/2)
      have h5 := Real.one_le_cosh (2 * (s*(x-u)/2))
      nlinarith
    refine h1.congr fun u => ?_
    rw [Complex.tanh_eq_sinh_div_cosh]; rfl
  exact hW.ofReal.mul_bdd (c := 1 / Real.cos (s*y/2)) c2.aestronglyMeasurable (ae_of_all _ fun u => tanh_bdd hb _)

/-- -Im 𝒫 is the right side of (5.27), differentiated in the height. -/
theorem calP_im {s : ℝ} (hs : 0 < s) {I : ℝ → ℝ → ℝ} {W : ℝ → ℝ} (hW : Integrable W) {x y I' : ℝ} (hx : x ≠ 0) (hy : |y| < π * (1/s))
    (hI : HasDerivAt (I x) I' y) :
    -(calP s I W x y).im = Th' x y / 2 + I' / 2 +
      s/4 * ∫ u, W u * (Real.sin (s*y) / (Real.cosh (s*(x-u)) + Real.cos (s*y))) := by
  have hπ := Real.pi_pos
  have e1 : (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') = fun y' => Th x y' + I x y' := by
    funext y'
    rw [← Th_eq, ← log_sinh]; rfl
  have h1 : 0 < Real.cosh x + Real.cos y := by
    have := Real.one_lt_cosh.2 hx
    linarith [Real.neg_one_le_cos y]
  have e2 := ((Th_deriv h1).add hI).deriv
  have hb : |s * y / 2| < π / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
    have h2 : s * |y| < π := by
      have := mul_lt_mul_of_pos_left hy hs
      rwa [show s * (π * (1/s)) = π by field_simp] at this
    linarith
  have e3 : ∀ u : ℝ, (s:ℂ) * (wL (x, y) - u) / 2 = ((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I := fun u => by
    unfold wL; push_cast; ring
  have i1 := tanh_int (s := s) (x := x) hb hW
  have e4 : (∫ u : ℝ, (W u : ℂ) * Complex.tanh (s * (wL (x, y) - u) / 2)).im =
      ∫ u, W u * (Real.sin (s*y) / (Real.cosh (s*(x-u)) + Real.cos (s*y))) := by
    simp only [e3]
    have h2 := Complex.imCLM.integral_comp_comm i1
    refine h2.symm.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
    change ((W u : ℂ) * Complex.tanh (((s*(x-u)/2 : ℝ) : ℂ) + ((s*y/2 : ℝ) : ℂ) * Complex.I)).im = _
    rw [Complex.im_ofReal_mul, tanh_im, show 2 * (s*y/2) = s*y by ring, show 2 * (s*(x-u)/2) = s*(x-u) by ring]
  unfold calP
  rw [e1]
  have e5 : deriv (fun y' => Th x y' + I x y') y = Th' x y + I' := e2
  rw [e5, show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, Complex.sub_im, Complex.sub_im, Complex.ofReal_im,
    Complex.im_ofReal_mul, e4]
  have e6 : (Complex.I * ((Th' x y + I' : ℝ) : ℂ)).im = Th' x y + I' := by
    rw [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul, zero_add]
  rw [e6]
  ring

/-! ### (5.23) in measure -/

/-- The points x + iy of K at which (5.23) fails at length L with tolerance ε: with w = x + i(π+y), η₀ = iπα, Q(w-η₀) = 0, or
(rL)⁻¹ Q'(w-η₀)/Q(w-η₀) differs from 𝒫(w) by at least ε. -/
def FailD (α : ℝ) (Pc : ℝ → ℝ → ℂ) (N : ℝ) (Q : ℂ → ℂ) (K : Set (ℝ × ℝ)) (ε : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ K ∧ ¬ (Q (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I) ≠ 0 ∧
    ‖((N : ℝ) : ℂ)⁻¹ * logDeriv Q (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I) - Pc p.1 p.2‖ < ε)}

/-- (5.23) in measure for the product of the law and area, on every compact subset of the strip |y| < t without the line x = 0. -/
def LimitDp (α t : ℝ) (Pc : ℝ → ℝ → ℂ) {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L)) (N : ℕ → ℝ)
    (Q : ∀ L, Ω L → ℂ → ℂ) : Prop :=
  ∀ K : Set (ℝ × ℝ), IsCompact K → (∀ p ∈ K, |p.2| < t ∧ p.1 ≠ 0) → ∀ ε : ℝ, 0 < ε →
    Tendsto (fun L => ∫⁻ ω, volume (FailD α Pc (N L) (Q L ω) K ε) ∂P L) atTop (𝓝 0)

/-- Compact sets exhausting the strip |y| < t without the line x = 0. -/
def Kpun (t : ℝ) (n : ℕ) : Set (ℝ × ℝ) := Kbox t n ∩ {p | 1/((n:ℝ)+1) ≤ |p.1|}

theorem Kpun_compact (t : ℝ) (n : ℕ) : IsCompact (Kpun t n) :=
  (Kbox_compact t n).inter_right (isClosed_le continuous_const (continuous_fst.abs))

theorem Kpun_mem {t : ℝ} (ht : 0 < t) {p : ℝ × ℝ} (hp : |p.2| < t) (h0 : p.1 ≠ 0) : ∀ᶠ n : ℕ in atTop, p ∈ Kpun t n := by
  filter_upwards [Kbox_mem ht hp, tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (abs_pos.2 h0))] with n h1 h2
  exact ⟨h1, h2.le⟩

/-- Samples along which the failure sets are summable satisfy (5.23) at almost every point. -/
theorem dlog_ae {t : ℝ} (ht : 0 < t) {Pc : ℝ → ℝ → ℂ} {N : ℕ → ℝ} {Q : ℕ → ℂ → ℂ}
    (h : ∀ n : ℕ, ∑' k, volume (FailD α Pc (N k) (Q k) (Kpun t n) (1/((n:ℝ)+1))) ≠ ⊤) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < t → p.1 ≠ 0 →
      Tendsto (fun k => ((N k : ℝ) : ℂ)⁻¹ * logDeriv (Q k) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop (𝓝 (Pc p.1 p.2)) := by
  filter_upwards [ae_all_iff.2 fun n => ae_eventually_notMem (h n)] with p hp h1 h2
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨n, h3, h4⟩ := ((Kpun_mem ht h1 h2).and (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))).exists
  filter_upwards [hp n] with k hk
  rw [dist_eq_norm]
  by_contra h5
  exact hk ⟨h3, fun h6 => h5 (h6.2.trans h4)⟩

/-- The vertical derivative of the limit of the potentials near the phase π - a. -/
theorem KV_shift {N n : ℕ → ℕ} (r : ∀ k, Fin (n k) → ℂ ⊕ Bool) {m₀ : Measure Cyl} [IsFiniteMeasure m₀]
    (h : Tendsto (fun k => sph (rootM (N k) (cylP ∘ r k))) atTop (𝓝 (sph m₀))) {t : ℝ} {Pc : ℝ → ℝ → ℂ}
    (hF : ∀ᵐ p : ℝ × ℝ, |p.2| < t → p.1 ≠ 0 →
      Tendsto (fun k => (((N k : ℕ) : ℝ) : ℂ)⁻¹ * logDeriv (Qplane (r k)) (wL (p.1, π + p.2) - ((π*α : ℝ) : ℂ) * Complex.I)) atTop
        (𝓝 (Pc p.1 p.2))) :
    ∀ᵐ p : ℝ × ℝ, |p.2| < t → p.1 ≠ 0 → KV m₀ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 = -(Pc p.1 p.2).im := by
  have h9 := ae_sh (-(π - π*α)) hF
  have h10 := KV_of_lim (N := N) r h
    (D := {p | |p.2 + -(π - π*α)| < t ∧ p.1 ≠ 0}) (F := fun p => Pc p.1 (p.2 + -(π - π*α))) (h9.mono fun p hp hp2 => by
      refine (hp hp2.1 hp2.2).congr fun k => ?_
      have h12 : wL (p.1, π + (p.2 + -(π - π*α))) - ((π*α : ℝ) : ℂ) * Complex.I = wL p := by unfold wL; push_cast; ring
      rw [h12, Complex.ofReal_natCast])
  filter_upwards [ae_sh (π - π*α) h10] with p hp hy hx
  have e0 : p.2 + (π - π*α) + -(π - π*α) = p.2 := by ring
  have h12 := hp ⟨by rwa [e0], hx⟩
  beta_reduce at h12
  rw [e0] at h12
  rw [show π + (p.2 - π*α) = p.2 + (π - π*α) by ring]
  exact h12

theorem ae_fst_ne : ∀ᵐ p : ℝ × ℝ, p.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume (0:ℝ))

/-- (5.27) from the limit of the logarithmic derivative: the vertical derivative is -Im 𝒫. -/
theorem edge_of_KV {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} {μ : Measure Cyl} (hJ : Complete α J) (C : Plane.Competitor α J T ρ τ) {I : ℝ → ℝ → ℝ}
    (hI : ∀ x y : ℝ, |y| < π * (row α J).c → HasDerivAt (I x) (π * (mulC (XDh α (Plane.holes (J:ℕ∞) T ρ τ) J) y x).re) y)
    (h : ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α J).c → p.1 ≠ 0 → KV μ ((π + (p.2 - π*α) : ℝ) : Circ) p.1 =
      -(calP ((row α J).u + (row α J).v : ℕ) I (fun x => T J x - ρ J x - τ x) p.1 p.2).im) : EdgeV α J T ρ τ μ := by
  obtain ⟨hcs, -⟩ := hJ.rational
  have hs0 : (0:ℝ) < (((row α J).u + (row α J).v : ℕ) : ℝ) := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : 0 < (row α J).u + (row α J).v)
  have hW : Integrable fun x => T J x - ρ J x - τ x :=
    ((C.int_T J hJ.one_le le_rfl).sub (C.int_ρ J hJ.one_le le_rfl)).sub (C.int_τ J rfl)
  unfold EdgeV
  filter_upwards [h, ae_fst_ne] with p hp hx hy
  have h13 := calP_im hs0 hW hx (by rw [← hcs]; exact hy) (hI p.1 p.2 hy)
  rw [hp hy hx, h13, hcs]
  generalize (((row α J).u + (row α J).v : ℕ) : ℝ) = s at hs0 ⊢
  have e1 : ∀ u, (p.1 - u) / (1 / s) = s * (p.1 - u) := fun u => by field_simp
  have e2 : p.2 / (1 / s) = s * p.2 := by field_simp
  have e3 : 1 / (4 * (1 / s)) = s / 4 := by field_simp
  simp only [e1, e2, e3]
  ring

/-- Q(w + 2πij) = ςQ(w) with |ς| = 1, for every integer j. -/
theorem Qplane_zper {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (j : ℤ) :
    ∃ ς : ℂ, ‖ς‖ = 1 ∧ ∀ w, Qplane r (w + (j * (2 * π) : ℝ) * Complex.I) = ς * Qplane r w := by
  obtain ⟨ς₀, hς₀, hςw⟩ := Qplane_per r
  have hn : ‖ς₀‖ = 1 := by
    have h8 := congrArg norm hς₀
    rw [norm_mul, norm_one] at h8
    nlinarith [norm_nonneg ς₀]
  have hne : ς₀ ≠ 0 := norm_pos_iff.1 (by rw [hn]; exact one_pos)
  refine ⟨ς₀ ^ j, by rw [norm_zpow, hn, one_zpow], fun w => ?_⟩
  induction j generalizing w with
  | zero => simp
  | succ j ih =>
    rw [show w + ((((j:ℤ) + 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I = w + (((j:ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I by
      push_cast; ring, hςw, ih, zpow_add_one₀ hne]
    ring
  | pred j ih =>
    have h8 := hςw (w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I)
    rw [show w + (((-(j:ℤ) - 1 : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I + (2 * π : ℝ) * Complex.I = w + (((-(j:ℤ) : ℤ) : ℝ) * (2*π) : ℝ) * Complex.I by
      push_cast; ring, ih] at h8
    rw [zpow_sub_one₀ hne]
    refine mul_left_cancel₀ hne ?_
    rw [← h8]
    field_simp

/-- A full period: 2sη = 2πip at rational angles. -/
theorem Q_period (hJ : Complete α J) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : ∃ ς : ℂ, ‖ς‖ = 1 ∧ ∀ (w : ℂ) (l : ℕ),
    Qplane r (w + ((2*(((row α J).u + (row α J).v + l : ℕ) : ℝ) - 1) * (π*α) : ℝ) * Complex.I) =
      ς * Qplane r (w + ((2*((l : ℕ) : ℝ) - 1) * (π*α) : ℝ) * Complex.I) := by
  obtain ⟨-, p₀, hp₀, -, -⟩ := hJ.rational
  have hs0 : (((row α J).u + (row α J).v : ℕ) : ℝ) ≠ 0 := by
    have := (hJ.inv J le_rfl).v_pos
    exact_mod_cast (by omega : (row α J).u + (row α J).v ≠ 0)
  have hsα : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p₀ := by
    have h8 := hp₀
    rw [eq_div_iff hs0] at h8
    rw [mul_comm]; exact h8
  obtain ⟨ς, h1, h2⟩ := Qplane_zper r p₀
  refine ⟨ς, h1, fun w l => ?_⟩
  rw [← h2]
  congr 1
  rw [← hsα]
  push_cast; ring

/-! ### The theorem -/

section Roots
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- **(1.6) at rational angles in probability, from (3.15) and (5.23).**  Let α = p/s, 0 < α ≤ 1/2, with the table of J rows, let
(T,ρ_±) be the solution of (4.22) at (b,z), and let I_{D_r} be the functions of (3.16), (4.28).  Let the roots r_L(ω) on the cylinder
ℝ + i(ℝ/2πℤ) with its two ends be invariant under conjugation, let their number divided by N_L = rL converge in probability to
ν(b,z), let the fused eigenvalues (eq:finite) with the edge factors (eq:edge) satisfy (3.15) for the lengths D_r of all rows, and let
(5.23) hold with the function 𝒫 of (5.21), (5.24).  Then μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends, in
probability, to the measure of the strings, with both terminal species. -/
theorem roots_rational (hJ : Complete α J) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - nuE J α b z|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have hJ1 := hJ.one_le
  have hreg := eq_reg hL b z
  have hpos := eq_pos hL b z
  have C := eqComp hL b z
  have hprim := eq_prim hL b z hI hI0 hId
  have hc := mul_pos Real.pi_pos (hL.c_pos hJ1 le_rfl)
  set Pc := calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x with hPc
  refine prob_plane (α := α) (H := hE J α b z) P hL
    (fun j h1 h2 x y hy => prim_unique hprim (eq_prim_J hL b z) h1 h2 x hy)
    (N := fun L => ((e.r * L : ℕ) : ℝ)) (tendsto_natCast_atTop_atTop.comp e.tendsto_rL)
    (e := fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e) (fun L => Edge.edgeP e (π*α) L)
    (fun l => Edge.lim e α l) (fun i => (Edge.fac_ae e _ i).mono fun p hp => ⟨fun _ => hp, edge_fixed e.tendsto_rL _⟩)
    (Q := fun L ω => Qplane (r L ω)) (Vr := fun L ω x u => VC (rootM (e.r * L) (cylP ∘ r L ω)) ((u : ℝ) : Circ) x)
    (κr := fun L ω => κplane (e.r * L) (r L ω)) (fun L ω => (ae_not_rootP (r L ω)).mono fun p hp => Qplane_lg_wL (e.r * L) (r L ω) hp)
    (fun L ω => Qplane_per (r L ω)) h315 (mass := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν (ι := ℕ)
    (aux := fun n L ω => volume (FailD α Pc ((e.r * L : ℕ) : ℝ) (Qplane (r L ω)) (Kpun (π * (row α J).c) n) (1/((n:ℝ)+1))))
    (fun n => h523 _ (Kpun_compact _ _) (fun p hp => ⟨Kbox_lt hc hp.1, abs_pos.1 (lt_of_lt_of_le (by positivity) hp.2)⟩) _ (by positivity))
    (fun n L ω => ne_top_of_le_ne_top (Kpun_compact _ n).measure_lt_top.ne (measure_mono fun p hp => hp.1)) (fun φ ω hφ hm haux => ?_)
  let m : ℕ → Measure Cyl := fun k => rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))
  haveI hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
  have h1 : ∀ k, (m k).map reflCyl = m k := fun k => by
    obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 (nuE J α b z)) := hm.congr fun k => (rootM_univ _ _).symm
  obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_plane h1 h2
  refine ⟨ψ, fun x u => VC m₀ ((u : ℝ) : Circ) x, hψ, ae_cover h6, fun h7 => ?_⟩
  -- (5.3) for the limit
  have hT : ∀ r : ℕ, 1 ≤ r → r ≤ J → ∀ᵐ x, 0 < TE α b z r x := fun r a1 a2 => ae_of_all _ fun x => (hpos r a1 (by exact_mod_cast a2) x).1
  have hρ : ∀ r : ℕ, 1 ≤ r → r < J → ∀ᵐ x, 0 < rhoE J α b z r x := fun r a1 a2 =>
    ae_of_all _ fun x => (hpos r a1 (by exact_mod_cast a2.le) x).2
  have hper : ∀ᵐ p : ℝ × ℝ, ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ) (ς : ℕ → ℂ), PtL α (Plane.holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z)) J
      (fun s => VP m₀ s p.1) p.1 p.2 N κ e q ∧ ∀ L, ‖ς L‖ = 1 ∧ q L ((row α J).u + (row α J).v) = ς L * q L 0 ∧
        q L ((row α J).u + (row α J).v + 1) = ς L * q L 1 := by
    choose ς h9 h10 using fun k => Q_period hJ (r (φ (ψ k)) (ω (ψ k)))
    filter_upwards [h7] with p hp
    exact ⟨_, _, _, _, ς, hp, fun k => ⟨h9 k, h10 k _ 0, h10 k _ 1⟩⟩
  have hD : ∀ r : ℕ, 1 ≤ r → r ≤ J → DRow α (Plane.holes (J:ℕ∞) (TE α b z) (rhoE J α b z) (tauE J α b z)) m₀ r := fun r a1 a2 =>
    DRow_of_ED hL hreg a1 (by exact_mod_cast a2) (E_zero_rational hJ C hreg hT hρ (V := fun x s => VP m₀ s x)
      (fun x s j => VP_per m₀ j rfl x) hper (J - r) r a1 (by omega)).1
  -- (5.27) for the limit
  have hE : EdgeV α J (TE α b z) (rhoE J α b z) (tauE J α b z) m₀ := by
    have h8 := dlog_ae (α := α) (t := π * (row α J).c) hc (Pc := Pc) (N := fun k => ((e.r * φ k : ℕ) : ℝ)) (Q := fun k => Qplane (r (φ k) (ω k))) haux
    exact edge_of_KV hJ C (fun x y hy => hprim.deriv J hJ1 le_rfl x y hy) (KV_shift (N := fun k => e.r * φ (ψ k)) (fun k => r (φ (ψ k)) (ω (ψ k))) h3
      (h8.mono fun p hp hy hx => (hp hy hx).comp hψ.tendsto_atTop))
  have h8 := strings_rational hJ C hreg hD hE h4 h5.le
  have h9 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h3) (BoundedContinuousFunction.mkOfCompact f)
  have h10 : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], ∫ p, f p ∂(ρ.map zeta) = ∫ q, f (zeta q) ∂ρ := fun ρ _ =>
    integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable
  have h11 : Tendsto (fun k => ∫ p, f p ∂((m (ψ k)).map zeta)) atTop (𝓝 (∫ p, f p ∂(m₀.map zeta))) := h9
  rw [h10 m₀] at h11
  have h12 : Tendsto (fun k => ∫ q, f (zeta q) ∂(m (ψ k))) atTop (𝓝 (∫ q, f (zeta q) ∂m₀)) := h11.congr fun k => h10 _
  rw [h8] at h12
  obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h12) ε hε
  refine ⟨k, fun h13 => ?_⟩
  have h14 := hk k le_rfl
  rw [Real.dist_eq] at h14
  exact absurd h13 (not_le.2 h14)

/-- **Theorem A(i) at rational angles, from (3.15) and (5.23).**  Let 0 < α ≤ 1/2 be rational, Δ = cos πα; the table of
Section 4.3 has J rows, the last with two species (`exists_complete`), and α = p/s, s = u_J + v_J.  Let z satisfy
P_z(b,z) = ν - 1/2 (for 0 < ν ≤ 1/2 there is a unique z ≤ 0 with this property, `exists_unique_field`), let ρ_j, ρ_- be the
equilibrium densities of (4.22) at (b,z), and let I_{D_j} be the functions of (3.16), (4.28) (`exists_I`).  Let the rM roots, on the
cylinder with its two ends, be invariant under conjugation, let their number divided by rL converge to ν in probability, let (3.15)
hold for the fused eigenvalues with the edge factors (eq:edge) at the lengths D_j of all rows, and let (5.23) hold with 𝒫 given by
(5.21) and (5.24).  Then Σ_j u_j ∫ρ_j + v_J ∫ρ_- = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder
with its two ends to the measure of the strings of Definition 1.1, both terminal species included; no mass escapes to the ends. -/
theorem thmA_rational (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hL := hJ.isLen
  have e1 : nuE J α b z = ν := by linarith [(hasDerivAt_Pr_z hL b z).unique hd]
  have hm : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have C := eqComp hL b z
  refine ⟨?_, fun i => ?_, ?_, fun f ε hε => roots_rational P hJ b z hI hI0 hId e r hr (by rw [e1]; exact hν) h315 h523 f hε⟩
  · rw [← e1]
    have hJ1 := hJ.one_le
    clear hI hI0 hId h315 h523 hν hr
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by omega⟩
    unfold nuE nuS
    exact (hasSum_spc t (fun i => ((row α i).u:ℝ) * ∫ x, rhoE ((t+1:ℕ):ℕ∞) α b z i x)
      (fun i => ((row α i).v:ℝ) * ∫ x, tauE ((t+1:ℕ):ℕ∞) α b z x)).tsum_eq.symm
  · have hs : MeasurableSet ({Sum.inr i} : Set Cyl) := by
      rw [← image_singleton]; exact measurableSet_inr_image.2 (measurableSet_singleton _)
    rw [Measure.map_apply hm hs]
    have : (fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl)) ⁻¹' {Sum.inr i} = ∅ := by
      ext p; simp
    rw [this, measure_empty]
  · rw [measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ, ← measureReal_def, targetJ_real hJ C]
    exact e1

end Roots

#print axioms calP_im
#print axioms roots_rational
#print axioms thmA_rational
end XXZ.AnnalsGibbs.TBA.Ang
end
