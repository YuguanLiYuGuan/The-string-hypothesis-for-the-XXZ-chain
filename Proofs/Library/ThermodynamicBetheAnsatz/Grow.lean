import AnnalsGibbs.ClaudeTBAHeights
import AnnalsGibbs.ClaudeTBALemma42

/-!
Section 5.2, the lower bound (5.9).  On the wrong branch the difference of the potential is
π K_y * (a_n + H_{n-2}).  Its first part is half the difference of ℓ(u) = u/2 (Δ > 1) or log u
(Δ = 1) up to O(e^{-nt}) or O(n⁻³), because the kernel K_y has mass y and, on the line,
2 π K_y * a_n = 𝓗(n+y) - 𝓗(n-y) - π K_y * (a_{n+1} + a_{n-1} - 2 a_n).  Lemma 4.2 bounds the hole
term below by c/n or c/n².
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

theorem const_of_deriv {F : ℝ → ℝ} {t y : ℝ} (hd : ∀ y, |y| < t → HasDerivAt F 0 y) (hy : |y| < t) :
    F y = F 0 := by
  have ht : 0 < t := (abs_nonneg y).trans_lt hy
  exact (isOpen_Ioo (a := -t) (b := t)).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z (abs_lt.2 hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z (abs_lt.2 hz)).deriv) (abs_lt.1 hy) ⟨by linarith, ht⟩

namespace Heights
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

theorem mass_κ {y : ℝ} (hy : |y| < h.t) : ∫ x, h.κ y x ∂μ = 1 := by
  have h1 := h.κ_tr hy 0
  unfold Chars.tr at h1
  simp only [Γ.c_zero, one_mul, Γ.τ_zero, mul_zero, Real.cosh_zero, div_one, Complex.ofReal_one] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

/-- ∫ K_y = y. -/
theorem mass_Ki {y : ℝ} (hy : |y| < h.t) : ∫ x, h.Ki y x ∂μ = y := by
  have hc : ∀ (k : X → ℝ), conv μ k (fun _ => (1:ℝ)) 0 = ∫ x, k x ∂μ := fun k => by
    rw [conv_const, one_mul]
  have hd : ∀ y, |y| < h.t → HasDerivAt (fun y => conv μ (h.Ki y) (fun _ => (1:ℝ)) 0 - y) 0 y := by
    intro y hy
    refine ((h.hasDerivAt_conv (BM.const 1) hy 0).sub (hasDerivAt_id y)).congr_deriv ?_
    rw [hc, h.mass_κ hy, sub_self]
  have h1 := const_of_deriv hd hy
  simp only [hc, h.Ki_zero, integral_zero, sub_zero] at h1
  linarith

/-- For f ≥ m on X, K_y * f ≥ m y. -/
theorem conv_Ki_const_le {f : X → ℝ} (hb : BM f) {m : ℝ} (hm : ∀ x, m ≤ f x) {y : ℝ} (h0 : 0 ≤ y)
    (hy : y < h.t) (x : X) : m * y ≤ conv μ (h.Ki y) f x := by
  have hy' : |y| < h.t := by rwa [abs_of_nonneg h0]
  have h1 := conv_const (μ := μ) (h.Ki y) m x
  rw [h.mass_Ki hy'] at h1
  rw [← h1]
  refine integral_mono (conv_int (h.Ki_reg hy') (BM.const m) x) (conv_int (h.Ki_reg hy') hb x) fun u => ?_
  have h2 : 0 ≤ h.Ki y u := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, h.Ki_zero]
    · exact (h.Ki_pos e hy u).le
  exact mul_le_mul_of_nonneg_left (hm _) h2

theorem conv_Ki_le_const {f : X → ℝ} (hb : BM f) {m : ℝ} (hm : ∀ x, f x ≤ m) {y : ℝ} (h0 : 0 ≤ y)
    (hy : y < h.t) (x : X) : conv μ (h.Ki y) f x ≤ m * y := by
  have hy' : |y| < h.t := by rwa [abs_of_nonneg h0]
  have h1 := conv_const (μ := μ) (h.Ki y) m x
  rw [h.mass_Ki hy'] at h1
  rw [← h1]
  refine integral_mono (conv_int (h.Ki_reg hy') hb x) (conv_int (h.Ki_reg hy') (BM.const m) x) fun u => ?_
  have h2 : 0 ≤ h.Ki y u := by
    rcases h0.eq_or_lt with e | e
    · rw [← e, h.Ki_zero]
    · exact (h.Ki_pos e hy u).le
  exact mul_le_mul_of_nonneg_left (hm _) h2
end Heights

/-! ### Δ > 1 -/

/-- 1 - tanh(u/2) ≤ 2 e^{-u}, in the form used below. -/
theorem sinh_ratio (u : ℝ) : 1 - 2 * Real.exp (-u) ≤ Real.sinh u / (Real.cosh u + 1) := by
  have h1 : 0 < Real.cosh u + 1 := by linarith [Real.one_le_cosh u]
  rw [le_div_iff₀ h1, Real.sinh_eq, Real.cosh_eq]
  have h2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-u)
  nlinarith

theorem aCirc_ge {Y : ℝ} (hY : 0 < Y) (x : Circ) :
    (1 - 2 * Real.exp (-Y)) / (2 * π) ≤ aCirc Y x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change _ ≤ aCirc Y (x : Circ)
  rw [aCirc_coe]
  have h1 := den_pos hY x
  have h2 := Real.sinh_pos_iff.2 hY
  have h3 : Real.sinh Y / (Real.cosh Y + 1) ≤ Real.sinh Y / (Real.cosh Y - Real.cos x) :=
    div_le_div_of_nonneg_left h2.le h1 (by linarith [Real.neg_one_le_cos x])
  have h4 : Real.sinh Y / (2 * π * (Real.cosh Y - Real.cos x)) =
      Real.sinh Y / (Real.cosh Y - Real.cos x) / (2 * π) := by rw [div_div]; ring
  rw [h4]
  exact div_le_div_of_nonneg_right ((sinh_ratio Y).trans h3) Real.two_pi_pos.le

/-- (5.9) for Δ > 1, before the potential is inserted: with ℓ(u) = u/2,
π K_y * (a_n + H_{n-2}) exceeds half the difference of ℓ by c/n, uniformly in x and in
δ ≤ y ≤ t - δ. -/
theorem circ_growth {Δ : ℝ} (hΔ : 1 < Δ) {H : ℕ → Circ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hlow : ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ H j x)
    {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, δ ≤ y → y < Real.arcosh Δ →
      y / 2 + c / (n:ℝ) ≤ π * (conv volume (KiC (Real.arcosh Δ) y) ((circleModel Δ hΔ).a n) x +
        (circHeights Δ hΔ).KH H (n-2) y x) := by
  obtain ⟨c, hc, j₀, hj⟩ := hlow
  set t := Real.arcosh Δ with ht'
  have ht : 0 < t := Real.arcosh_pos hΔ
  have hπ := Real.pi_pos
  -- the exponential error is smaller than half the gain
  have hlim : Tendsto (fun n : ℕ => (n:ℝ) * Real.exp (-t * n)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop ht)
    have h2 := h1.const_mul t⁻¹
    rw [mul_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp, pow_one]
    rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, neg_mul]
  obtain ⟨n₂, hn₂⟩ := eventually_atTop.1 (hlim.eventually_lt_const
    (show 0 < π * c * δ / (2 * t) by positivity))
  refine ⟨π * c * δ / 2, by positivity, max n₂ (j₀ + 3), fun n hn x y h1 h2 => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn0 : (0:ℝ) < n := by positivity
  have hy0 : 0 < y := hδ.trans_le h1
  have e1 : (1 - 2 * Real.exp (-(n * t))) / (2 * π) * y ≤
      conv volume (KiC t y) ((circleModel Δ hΔ).a n) x :=
    (circHeights Δ hΔ).conv_Ki_const_le (aCirc_bm (by positivity)) (fun x => aCirc_ge (by positivity) x)
      hy0.le h2 x
  have e2 : c / (n:ℝ) * y ≤ (circHeights Δ hΔ).KH H (n-2) y x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn3
    have h3 : 3 + m - 2 = m + 1 := by omega
    rw [h3]
    unfold Heights.KH
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    refine (circHeights Δ hΔ).conv_Ki_const_le (hH m) (fun x => ?_) hy0.le h2 x
    refine le_trans ?_ (hj (m+1) (by omega) x)
    have h6 : ((m+1 : ℕ):ℝ) ≤ ((3+m : ℕ):ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 3 + m)
    exact div_le_div_of_nonneg_left hc.le (by positivity) h6
  have e3 := hn₂ n (by omega)
  rw [lt_div_iff₀ (by positivity)] at e3
  have e4 : Real.exp (-t * n) = Real.exp (-(n * t)) := by congr 1; ring
  rw [e4] at e3
  have e5 : y / 2 - y * Real.exp (-(n * t)) = π * ((1 - 2 * Real.exp (-(n * t))) / (2 * π) * y) := by
    field_simp
  have e6 : y * Real.exp (-(n * t)) ≤ π * c * δ / 2 / n := by
    rw [le_div_iff₀ hn0]
    have := Real.exp_pos (-(n * t))
    have h5 : y * Real.exp (-(n * t)) * n ≤ t * Real.exp (-(n * t)) * n := by gcongr
    nlinarith
  have e7 : π * c * δ / n ≤ π * (c / n * y) := by
    rw [show π * (c / n * y) = π * c * y / n by ring]
    gcongr
  have e8 : π * c * δ / n = π * c * δ / 2 / n + π * c * δ / 2 / n := by ring
  have e9 := mul_le_mul_of_nonneg_left e1 hπ.le
  have e10 := mul_le_mul_of_nonneg_left e2 hπ.le
  linarith

/-! ### Δ = 1 -/

/-- Second difference in the height: a_{n-1} + a_{n+1} - 2 a_n ≤ 2/(π n (n²-1)), uniformly. -/
theorem aLine_second {n : ℝ} (hn : 1 < n) (v : ℝ) :
    aLine (n-1) v + aLine (n+1) v - 2 * aLine n v ≤ 2 / (π * (n * (n^2 - 1))) := by
  have hπ := Real.pi_pos
  have h1 : 0 < n^2 - 1 := by nlinarith
  have d1 : 0 < v^2 + (n-1)^2 := by have : 0 < (n-1)^2 := by nlinarith
                                    positivity
  have d2 : 0 < v^2 + (n+1)^2 := by positivity
  have d3 : 0 < v^2 + n^2 := by positivity
  have e : aLine (n-1) v + aLine (n+1) v - 2 * aLine n v =
      2 * n * (n^2 - 1 - 3 * v^2) /
        (π * ((v^2 + (n-1)^2) * (v^2 + (n+1)^2) * (v^2 + n^2))) := by
    unfold aLine
    field_simp
    ring
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have hD : (n^2 - 1)^2 ≤ (v^2 + (n-1)^2) * (v^2 + (n+1)^2) := by nlinarith [sq_nonneg v, sq_nonneg (v^2)]
  have hE : (n^2 - 1)^2 * n^2 ≤ (v^2 + (n-1)^2) * (v^2 + (n+1)^2) * (v^2 + n^2) :=
    mul_le_mul hD (by nlinarith [sq_nonneg v]) (by positivity) (by positivity)
  have hF : 2 * n * (n^2 - 1 - 3 * v^2) * (n * (n^2-1)) ≤ 2 * ((n^2-1)^2 * n^2) := by
    have : 0 ≤ n^2 * (n^2 - 1) * v^2 := by positivity
    nlinarith
  calc 2 * n * (n^2 - 1 - 3 * v^2) * (π * (n * (n^2-1))) =
        π * (2 * n * (n^2 - 1 - 3 * v^2) * (n * (n^2-1))) := by ring
    _ ≤ π * (2 * ((n^2-1)^2 * n^2)) := by gcongr
    _ ≤ π * (2 * ((v^2 + (n-1)^2) * (v^2 + (n+1)^2) * (v^2 + n^2))) := by gcongr
    _ = _ := by ring

/-- Half the difference of 𝓗 at n ± y compared with that of log. -/
theorem ULine_ge {n y : ℝ} (hn : 1 < n) (h0 : 0 ≤ y) (h1 : y < 1) (x : ℝ) :
    Real.log (n+y) - Real.log (n-y) - 2 * x^2 * n / (n^2-1)^2 ≤ ULine x (n+y) - ULine x (n-y) := by
  have p1 : 0 < n + y := by linarith
  have p2 : 0 < n - y := by linarith
  have p3 : 0 < n^2 - 1 := by nlinarith
  have key : ∀ {r : ℝ}, 0 < r → ULine x r = Real.log r + Real.log (1 + x^2 / r^2) / 2 - Real.log 2 := by
    intro r hr
    have e : (x^2 + r^2) / 4 = (r/2)^2 * (1 + x^2 / r^2) := by field_simp; ring
    rw [ULine_eq, e, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div hr.ne' two_ne_zero]
    push_cast; ring
  rw [key p1, key p2]
  -- log(1+p) - log(1+q) ≤ p - q
  have q0 : 0 ≤ x^2 / (n+y)^2 := by positivity
  have hpq : x^2 / (n+y)^2 ≤ x^2 / (n-y)^2 := by
    apply div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
    exact pow_le_pow_left₀ p2.le (by linarith) 2
  have h2 : Real.log (1 + x^2 / (n-y)^2) - Real.log (1 + x^2 / (n+y)^2) ≤
      x^2 / (n-y)^2 - x^2 / (n+y)^2 := by
    rw [← Real.log_div (by positivity) (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_iff₀ (by positivity)]
    nlinarith
  have h3 : x^2 / (n-y)^2 - x^2 / (n+y)^2 ≤ 4 * x^2 * n / (n^2-1)^2 := by
    have e : x^2 / (n-y)^2 - x^2 / (n+y)^2 = 4 * x^2 * n * y / ((n-y) * (n+y))^2 := by
      field_simp; ring
    have e2 : n^2 - 1 ≤ (n-y) * (n+y) := by nlinarith
    rw [e]
    have e3 : (n^2-1)^2 ≤ ((n-y) * (n+y))^2 := pow_le_pow_left₀ p3.le e2 2
    have e4 : 4 * x^2 * n * y ≤ 4 * x^2 * n := by
      have : 0 ≤ 4 * x^2 * n := by positivity
      nlinarith
    exact div_le_div₀ (by positivity) e4 (by positivity) e3
  have e5 : 4 * x^2 * n / (n^2-1)^2 = 2 * (2 * x^2 * n / (n^2-1)^2) := by ring
  linarith

/-- π K_y * a_n is half the difference of log up to O(n⁻³), uniformly for bounded x. -/
theorem line_main {n : ℕ} (hn : 2 ≤ n) {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) (x : ℝ) :
    (Real.log (n+y) - Real.log (n-y)) / 2 - (x^2 * n / ((n:ℝ)^2-1)^2 + 1 / (n * ((n:ℝ)^2 - 1))) ≤
      π * conv volume (KiL 1 y) (lineModel.a n) x := by
  have hy' : |y| < 1 := by rwa [abs_of_nonneg h0]
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_pos
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hU := lineHeights.U_diff (m+1) hy' x
  have r := fun k => (Heights.row_reg lineModel k).bm
  have hR : Reg volume (KiL 1 y) := lineHeights.Ki_reg hy'
  have c1 := Heights.conv_sub hR ((r m).sub (r (m+1))) ((r (m+1)).sub (r (m+2))) x
  rw [Heights.conv_sub hR (r m) (r (m+1)) x, Heights.conv_sub hR (r (m+1)) (r (m+2)) x] at c1
  have c2 := lineHeights.conv_Ki_le_const (((r m).sub (r (m+1))).sub ((r (m+1)).sub (r (m+2))))
    (m := 2 / (π * (((m+2 : ℕ):ℝ) * (((m+2 : ℕ):ℝ)^2 - 1)))) (fun v => by
      have h3 := aLine_second (n := ((m+2 : ℕ):ℝ)) (by linarith) v
      have e1 : lineModel.a (m+1) v = aLine (((m+2 : ℕ):ℝ) - 1) v := by
        change aLine ((m+1 : ℕ):ℝ) v = _; congr 1; push_cast; ring
      have e2 : lineModel.a (m+1+1+1) v = aLine (((m+2 : ℕ):ℝ) + 1) v := by
        change aLine ((m+1+1+1 : ℕ):ℝ) v = _; congr 1; push_cast; ring
      have e3 : lineModel.a (m+1+1) v = aLine ((m+2 : ℕ):ℝ) v := rfl
      rw [e1, e2, e3]
      linarith) h0 h1 x
  change conv volume (KiL 1 y) _ x ≤ _ at c2
  rw [c1] at c2
  have c3 := ULine_ge (n := ((m+2 : ℕ):ℝ)) (by linarith) h0 h1 x
  have e4 : ∀ z, lineHeights.U x (((m+1+1 : ℕ):ℝ) * lineHeights.t + z) = ULine x (((m+2 : ℕ):ℝ) + z) := by
    intro z
    change ULine x (((m+1+1 : ℕ):ℝ) * 1 + z) = _
    rw [mul_one]
  have e5 := e4 (-y)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at e5
  rw [e4 y, e5] at hU
  have e6 : lineHeights.KA (m+1) y x = conv volume (KiL 1 y) (lineModel.a (m+1)) x := by
    unfold Heights.KA
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    rfl
  rw [e6] at hU
  change _ = π * (conv volume (KiL 1 y) (lineModel.a (m+3)) x + conv volume (KiL 1 y) (lineModel.a (m+1)) x) at hU
  set n : ℝ := ((m+2 : ℕ):ℝ) with hn2
  have hpos : 0 < n * (n^2 - 1) := by
    have : 0 < n^2 - 1 := by nlinarith
    positivity
  have c4 : 2 / (π * (n * (n^2-1))) * y ≤ 2 / (π * (n * (n^2-1))) :=
    mul_le_of_le_one_right (by positivity) h1.le
  have c5 : π * (2 / (π * (n * (n^2-1)))) = 2 * (1 / (n * (n^2 - 1))) := by field_simp
  have c6 := mul_le_mul_of_nonneg_left (c2.trans c4) hπ.le
  rw [c5] at c6
  have c7 : 2 * x^2 * n / (n^2-1)^2 = 2 * (x^2 * n / (n^2-1)^2) := by ring
  rw [c7] at c3
  change _ ≤ π * conv volume (KiL 1 y) (lineModel.a (m+1+1)) x
  have c8 : lineModel.a (m+1+1+1) = lineModel.a (m+3) := rfl
  rw [c8] at c6
  linarith

/-- s * f ≥ m ∫_{-1}^1 s at x if f ≥ m on [x-1, x+1] and f ≥ 0. -/
theorem conv_s_local {f : ℝ → ℝ} (hb : BM f) (hf : ∀ x, 0 ≤ f x) {m x : ℝ}
    (hm : ∀ v, |v| ≤ 1 → m ≤ f (x - v)) :
    m * ∫ u in Icc (-1:ℝ) 1, sLine 1 u ≤ conv volume lineModel.S.s f x := by
  have hs : Integrable (sLine 1) := integrable_sLine one_pos
  have h1 : m * ∫ u in Icc (-1:ℝ) 1, sLine 1 u =
      ∫ u, (Icc (-1:ℝ) 1).indicator (fun u => sLine 1 u * m) u := by
    rw [integral_indicator measurableSet_Icc, integral_mul_const, mul_comm]
  rw [h1]
  refine integral_mono ((hs.mul_const m).indicator measurableSet_Icc)
    (Heights.conv_int (ker_s lineModel).reg hb x) fun u => ?_
  change _ ≤ sLine 1 u * f (x - u)
  have h2 := (sLine_pos one_pos u).le
  by_cases hu : u ∈ Icc (-1:ℝ) 1
  · rw [indicator_of_mem hu]
    exact mul_le_mul_of_nonneg_left (hm u (abs_le.2 hu)) h2
  · rw [indicator_of_notMem hu]
    exact mul_nonneg h2 (hf _)

/-- (5.9) at Δ = 1, before the potential is inserted: with ℓ(u) = log u,
π K_y * (a_n + H_{n-2}) exceeds half the difference of ℓ by c/n², uniformly for |x| ≤ R and
δ ≤ y ≤ 1 - δ. -/
theorem line_growth {H : ℕ → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hp : ∀ n x, 0 < H (n+1) x)
    (hlow : ∀ K : Set ℝ, IsCompact K → ∃ c > 0, ∃ j₀ : ℕ, ∀ j, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ)^2 ≤ H j x)
    (R : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ c > 0, ∃ n₁ : ℕ, ∀ n, n₁ ≤ n → ∀ x y, |x| ≤ R → δ ≤ y →
      y ≤ 1 - δ → (Real.log (n+y) - Real.log (n-y)) / 2 + c / (n:ℝ)^2 ≤
        π * (conv volume (KiL 1 y) (lineModel.a n) x + lineHeights.KH H (n-2) y x) := by
  obtain ⟨c, hc, j₀, hj⟩ := hlow (Icc (-R-1) (R+1)) isCompact_Icc
  have hπ := Real.pi_pos
  by_cases hδ1 : δ < 1
  swap
  · exact ⟨1, one_pos, 0, fun n _ x y _ h1 h2 => absurd (h1.trans h2) (by linarith)⟩
  set S := ∫ u in Icc (-1:ℝ) 1, sLine 1 u with hS
  have hSpos : 0 < S := by
    rw [hS, setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun u => (sLine_pos one_pos u).le)
      (integrable_sLine one_pos).integrableOn]
    have e : Function.support (sLine 1) = univ := by
      ext u; simp only [Function.mem_support, mem_univ, iff_true]; exact (sLine_pos one_pos u).ne'
    rw [e, univ_inter, Real.volume_Icc]
    norm_num
  have hsin : 0 < Real.sin (π / (2*1) * δ) := lineHeights.sin_pos hδ hδ1
  set c₁ := 4 * Real.sin (π / (2*1) * δ) * (c * S) with hc₁
  have hc₁' : 0 < c₁ := by positivity
  obtain ⟨n₂, hn₂⟩ := exists_nat_ge (2 * (4 * R^2 + 2) / c₁)
  refine ⟨c₁ / 2, by positivity, max n₂ (j₀ + 3), fun n hn x y hx h1 h2 => ?_⟩
  have hn3 : 3 ≤ n := by omega
  have hn3' : (3:ℝ) ≤ n := by exact_mod_cast hn3
  have hn0 : (0:ℝ) < n := by linarith
  have hy0 : 0 < y := hδ.trans_le h1
  have hy1 : y < 1 := by linarith
  have e1 := line_main (by omega : 2 ≤ n) hy0.le hy1 x
  -- the hole term
  have e2 : c₁ / (n:ℝ)^2 ≤ π * lineHeights.KH H (n-2) y x := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn3
    have h3 : 3 + m - 2 = m + 1 := by omega
    rw [h3]
    unfold Heights.KH
    rw [ite_eq_right (Nat.succ_ne_zero m)]
    have h4 := lineHeights.conv_Ki_ge (hH m) (fun x => (hp m x).le) hy0.le hy1 x
    have h5 : c / (((3+m : ℕ):ℝ))^2 * S ≤ conv volume lineModel.S.s (H (m+1)) x := by
      refine conv_s_local (hH m) (fun x => (hp m x).le) fun v hv => ?_
      refine le_trans ?_ (hj (m+1) (by omega) (x - v) ?_)
      · have h6 : ((m+1 : ℕ):ℝ) ≤ ((3+m : ℕ):ℝ) := by exact_mod_cast (by omega : m + 1 ≤ 3 + m)
        have h7 : (0:ℝ) < ((m+1 : ℕ):ℝ) := by positivity
        exact div_le_div_of_nonneg_left hc.le (by positivity) (pow_le_pow_left₀ h7.le h6 2)
      · have h8 := abs_le.1 hx
        have h9 := abs_le.1 hv
        exact ⟨by linarith, by linarith⟩
    have h6 : Real.sin (π / (2*1) * δ) ≤ Real.sin (π / (2*1) * y) := by
      refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (by gcongr)
      · have : 0 < π / (2*1) * δ := by positivity
        linarith
      · calc π / (2*1) * y ≤ π / (2*1) * 1 := by gcongr
          _ = π / 2 := by ring
    have h7 : 4 * 1 / π * Real.sin (π / (2*1) * y) * conv volume lineModel.S.s (H (m+1)) x ≤
        conv volume (lineHeights.Ki y) (H (m+1)) x := h4
    calc c₁ / (((3+m : ℕ):ℝ))^2 =
          π * (4 * 1 / π * Real.sin (π / (2*1) * δ) * (c / (((3+m : ℕ):ℝ))^2 * S)) := by
            rw [hc₁]; field_simp
      _ ≤ π * (4 * 1 / π * Real.sin (π / (2*1) * y) * conv volume lineModel.S.s (H (m+1)) x) := by
            have h8 : 0 < Real.sin (π / (2*1) * y) := lineHeights.sin_pos hy0 hy1
            exact mul_le_mul_of_nonneg_left (mul_le_mul (by gcongr) h5 (by positivity)
              (by positivity)) hπ.le
      _ ≤ _ := by gcongr
  -- the errors
  have hsq : (n:ℝ)^2 / 2 ≤ (n:ℝ)^2 - 1 := by nlinarith
  have hx2 : x^2 ≤ R^2 := by
    rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have e3 : x^2 * n / ((n:ℝ)^2-1)^2 ≤ 4 * R^2 / (n:ℝ)^3 := by
    calc x^2 * n / ((n:ℝ)^2-1)^2 ≤ R^2 * n / ((n:ℝ)^2/2)^2 := by gcongr
      _ = 4 * R^2 / (n:ℝ)^3 := by field_simp; ring
  have e4 : 1 / (n * ((n:ℝ)^2 - 1)) ≤ 2 / (n:ℝ)^3 := by
    calc 1 / (n * ((n:ℝ)^2 - 1)) ≤ 1 / (n * ((n:ℝ)^2/2)) := by gcongr
      _ = 2 / (n:ℝ)^3 := by field_simp
  have e5 : 4 * R^2 / (n:ℝ)^3 + 2 / (n:ℝ)^3 ≤ c₁ / 2 / (n:ℝ)^2 := by
    have h3 : (n₂:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
    have h4 := hn₂.trans h3
    rw [div_le_iff₀ hc₁'] at h4
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 0 < (n:ℝ)^2 := by positivity
    calc (4 * R^2 + 2) * (n:ℝ)^2 ≤ (n * c₁ / 2) * (n:ℝ)^2 := by gcongr; linarith
      _ = c₁ / 2 * (n:ℝ)^3 := by ring
  have e6 : c₁ / (n:ℝ)^2 = c₁ / 2 / (n:ℝ)^2 + c₁ / 2 / (n:ℝ)^2 := by ring
  rw [mul_add]
  linarith

#print axioms circ_growth
#print axioms line_growth
end XXZ.AnnalsGibbs.TBA.Axis
end
