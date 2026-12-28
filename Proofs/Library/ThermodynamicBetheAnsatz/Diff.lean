import AnnalsGibbs.ClaudeTBAClimb
import AnnalsGibbs.ClaudeTBASmoothAx
import AnnalsGibbs.ClaudeTBALemma42

/-!
Lemma 6.4 (lem:different, 13c_distinct.tex) for Δ ≥ 1: the total densities of distinct rows are not
proportional on any open interval.  The proof uses only the equations (4.2), (4.3).  By ClaudeTBAClimb the
row j is holomorphic near iy for 0 ≤ y < jt and is not bounded by a multiple of Y_j near ijt, where t = 1 on
the line and t = arcosh Δ on the circle.  The impurity partition functions of Lemma 6.3 are not used.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth

/-- The continuation of the driving term: holomorphic for |Im w| < t, real on the imaginary axis, with an
isolated singularity at it near which the real part is bounded along the horizontal line. -/
structure Src (t : ℝ) (E : ℂ → ℂ) : Prop where
  diff : ∀ w : ℂ, |w.im| < t → DifferentiableAt ℂ E w
  thin : ∃ r, 0 < r ∧ SH r E
  axis : ∀ y : ℝ, |y| < t → (E (y * I)).im = 0
  punct : ∀ᶠ w in 𝓝[≠] ((t:ℂ) * I), AnalyticAt ℂ E w
  re_top : ∃ M, ∀ᶠ x : ℝ in 𝓝[>] 0, |(E (x + t * I)).re| ≤ M
  top : Tendsto (fun x : ℝ => ‖E (x + t * I)‖) (𝓝[>] 0) atTop

/-- Bounded even solutions of (4.2), (4.3) on the line of rapidities, the row j being indexed by n = j - 1. -/
structure LineSol (t β : ℝ) (σ : ℝ → ℝ) (l T : ℕ → ℝ → ℝ) : Prop where
  bl : ∀ n, BM (l n)
  bT : ∀ n, BM (T n)
  el : ∀ n x, l n (-x) = l n x
  eT : ∀ n x, T n (-x) = T n x
  l0 : ∀ x, l 0 x = β * σ x + cv (sLine t) (fun y => soft (l 1 y)) x
  T0 : ∀ x, T 0 x = σ x + cv (sLine t) (fun y => fill (l 1 y) * T 1 y) x
  l1 : ∀ n x, l (n+1) x = cv (sLine t) (fun y => soft (l n y) + soft (l (n+2) y)) x
  T1 : ∀ n x, T (n+1) x = cv (sLine t) (fun y => fill (l n y) * T n y + fill (l (n+2) y) * T (n+2) y) x

theorem im_zero_of_conj {z : ℂ} (h : starRingEnd ℂ z = z) : z.im = 0 := Complex.conj_eq_iff_im.1 h

theorem conj_axis (y : ℝ) : starRingEnd ℂ ((y:ℂ) * I) = -((y:ℂ) * I) := by
  rw [map_mul, conj_ofReal, conj_I]; ring

/-- For even f the continuation of s * f is even and real on the imaginary axis. -/
theorem ext_even (t : ℝ) {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (w : ℂ) : ext t f (-w) = ext t f w := by
  have e : ∀ u : ℝ, Plane.sC (t/π) (-w - u) * f u = Plane.sC (t/π) (w - ((-u : ℝ) : ℂ)) * f (-u) := fun u => by
    rw [hf, show w - ((-u : ℝ) : ℂ) = -(-w - u) by push_cast; ring]
    unfold Plane.sC
    rw [neg_div, Complex.cosh_neg]
  have h := integral_neg_eq_self (fun u : ℝ => Plane.sC (t/π) (w - u) * f u) volume
  unfold ext
  rw [← h]
  simp only [e]

theorem ext_axis (t : ℝ) {f : ℝ → ℝ} (hf : ∀ x, f (-x) = f x) (y : ℝ) : (ext t f (y * I)).im = 0 :=
  im_zero_of_conj (by rw [← ext_conj, conj_axis, ext_even t hf])

/-- The crossing extension of an even function is real on the imaginary axis. -/
theorem cross_even {t ε : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : BM f) (he : ∀ x, f (-x) = f x) {F : ℂ → ℂ} (hε : 0 < ε)
    (hF : SH ε F) (hFf : ∀ x : ℝ, F x = f x) (hFa : ∀ y : ℝ, |y| < ε → (F (y * I)).im = 0) :
    ∃ U : ℂ → ℂ, ∃ η, 0 < η ∧ η < t ∧ η ≤ ε ∧ (∀ w : ℂ, |w.im| < t + η → DifferentiableAt ℂ U w) ∧
      (∀ w : ℂ, |w.im| < t → U w = ext t f w / 2) ∧ (∀ v : ℂ, |v.im| < η → U (v + t * I) + U (v - t * I) = F v) ∧
      ∀ y : ℝ, |y| < t + η → (U (y * I)).im = 0 := by
  obtain ⟨U, η, h1, h2, h3, h4, h5, h6⟩ := cross ht hf hε hF hFf
  refine ⟨U, η, h1, h2, h3, h4, h5, h6, ?_⟩
  have hev : ∀ w : ℂ, |w.im| < t + η → U (-w) = U w := fun w hw => by
    have h := strip_zero (r := t + η) (G := fun w => U (-w) - U w) (fun v hv => by
      have a : DifferentiableAt ℂ (fun v : ℂ => -v) v := by fun_prop
      exact (DifferentiableAt.comp (f := fun v : ℂ => -v) v (h4 (-v) (by rwa [neg_im, abs_neg])) a).sub (h4 v hv))
      (x₀ := 0) (Eventually.of_forall fun x => by
        change U (-x) - U x = 0
        rw [h5 _ (by simpa using ht), h5 _ (by simpa using ht), ext_even t he, sub_self]).frequently hw
    exact sub_eq_zero.1 h
  have him : ∀ y : ℝ, ((y:ℂ) * I).im = y := fun y => by simp
  have hin : ∀ y : ℝ, |y| < t → (U (y * I)).im = 0 := fun y hy => by
    rw [h5 _ (by rwa [him]), Complex.div_ofNat_im, ext_axis t he, zero_div]
  have hpos : ∀ y : ℝ, 0 ≤ y → y < t + η → (U (y * I)).im = 0 := by
    intro y h0 h7
    rcases lt_or_ge y t with h | h
    · exact hin y (by rwa [abs_of_nonneg h0])
    have a : |y - t| < η := abs_lt.2 ⟨by linarith, by linarith⟩
    have b := h6 (((y - t : ℝ) : ℂ) * I) (by rwa [him])
    have e1 : ((y - t : ℝ) : ℂ) * I + t * I = y * I := by push_cast; ring
    have e2 : ((y - t : ℝ) : ℂ) * I - t * I = ((y - 2 * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [e1, e2] at b
    have c := congrArg Complex.im b
    rw [add_im, hFa _ (a.trans_le h3)] at c
    rcases h.eq_or_lt with h8 | h8
    · have e3 : ((y - 2 * t : ℝ) : ℂ) * I = -(y * I) := by rw [← h8]; push_cast; ring
      rw [e3, hev _ (by rw [him, abs_of_nonneg h0]; exact h7)] at c
      linarith
    · rw [hin (y - 2 * t) (abs_lt.2 ⟨by linarith, by linarith⟩), add_zero] at c
      exact c
  intro y hy
  rcases le_total 0 y with h | h
  · exact hpos y h (by rwa [abs_of_nonneg h] at hy)
  · have a := hpos (-y) (by linarith) (by rwa [abs_of_nonpos h] at hy)
    rwa [show ((-y : ℝ) : ℂ) * I = -(y * I) by push_cast; ring, hev _ (by rwa [him])] at a

/-- The sum over the neighbouring rows. -/
def nb {α β : Type*} [Add β] (h : ℕ → α → β) : ℕ → α → β
  | 0 => h 1
  | n+1 => fun y => h n y + h (n+2) y

theorem analytic_strip {r : ℝ} {G : ℂ → ℂ} (hG : ∀ w : ℂ, |w.im| < r → DifferentiableAt ℂ G w) {w : ℂ} (hw : |w.im| < r) :
    AnalyticAt ℂ G w :=
  DifferentiableOn.analyticAt (s := {w : ℂ | |w.im| < r}) (fun _ hu => (hG _ hu).differentiableWithinAt)
    ((strip_open r).mem_nhds hw)

theorem strip_nhds {r : ℝ} {w : ℂ} (hw : |w.im| < r) : ∀ᶠ v : ℂ in 𝓝 w, |v.im| < r := (strip_open r).mem_nhds hw

theorem bm_nb {h : ℕ → ℝ → ℝ} (h1 : ∀ n, BM (h n)) (n : ℕ) : BM (nb h n) := by
  rcases n with - | n
  · exact h1 1
  · exact (h1 n).add (h1 (n+2))

theorem nb_even {h : ℕ → ℝ → ℝ} (h2 : ∀ n x, h n (-x) = h n x) (n : ℕ) (x : ℝ) : nb h n (-x) = nb h n x := by
  rcases n with - | n
  · exact h2 1 x
  · change h n (-x) + h (n+2) (-x) = h n x + h (n+2) x
    rw [h2, h2]

/-- The crossing extension for all rows. -/
theorem nb_cross {t : ℝ} (ht : 0 < t) {h : ℕ → ℝ → ℝ} {hc : ℕ → ℂ → ℂ} {ρ : ℕ → ℝ} (h1 : ∀ n, BM (h n))
    (h2 : ∀ n x, h n (-x) = h n x) (h3 : ∀ n, 0 < ρ n) (h4 : ∀ n, SH (ρ n) (hc n)) (h5 : ∀ n (x : ℝ), hc n x = h n x)
    (h6 : ∀ n (y : ℝ), |y| < ρ n → (hc n (y * I)).im = 0) :
    ∃ (U : ℕ → ℂ → ℂ) (η : ℕ → ℝ), ∀ n, 0 < η n ∧ η n < t ∧ (∀ w : ℂ, |w.im| < t + η n → DifferentiableAt ℂ (U n) w) ∧
      (∀ w : ℂ, |w.im| < t → U n w = ext t (nb h n) w / 2) ∧
      (∀ v : ℂ, |v.im| < η n → U n (v + t * I) + U n (v - t * I) = nb hc n v) ∧
      ∀ y : ℝ, |y| < t + η n → (U n (y * I)).im = 0 := by
  have key : ∀ n, ∃ (U : ℂ → ℂ) (η : ℝ), 0 < η ∧ η < t ∧ (∀ w : ℂ, |w.im| < t + η → DifferentiableAt ℂ U w) ∧
      (∀ w : ℂ, |w.im| < t → U w = ext t (nb h n) w / 2) ∧
      (∀ v : ℂ, |v.im| < η → U (v + t * I) + U (v - t * I) = nb hc n v) ∧
      ∀ y : ℝ, |y| < t + η → (U (y * I)).im = 0 := by
    intro n
    have a : ∃ ε, 0 < ε ∧ SH ε (nb hc n) ∧ (∀ x : ℝ, nb hc n x = nb h n x) ∧
        ∀ y : ℝ, |y| < ε → (nb hc n (y * I)).im = 0 := by
      rcases n with - | n
      · exact ⟨ρ 1, h3 1, h4 1, h5 1, h6 1⟩
      · refine ⟨min (ρ n) (ρ (n+2)), lt_min (h3 n) (h3 (n+2)),
          ((h4 n).mono (min_le_left _ _)).add ((h4 (n+2)).mono (min_le_right _ _)), fun x => ?_, fun y hy => ?_⟩
        · change hc n x + hc (n+2) x = ((h n x + h (n+2) x : ℝ) : ℂ)
          rw [h5, h5, ofReal_add]
        · change (hc n (y * I) + hc (n+2) (y * I)).im = 0
          rw [add_im, h6 n y (hy.trans_le (min_le_left _ _)), h6 (n+2) y (hy.trans_le (min_le_right _ _)), add_zero]
    obtain ⟨ε, e1, e2, e3, e4⟩ := a
    obtain ⟨U, η, u1, u2, -, u3, u4, u5, u6⟩ := cross_even ht (bm_nb h1 n) (nb_even h2 n) e1 e2 e3 e4
    exact ⟨U, η, u1, u2, u3, u4, u5, u6⟩
  choose U η hU using key
  exact ⟨U, η, hU⟩

theorem log_soft (x : ℝ) : Complex.log (1 + cexp (x:ℂ)) = (soft x : ℂ) := by
  unfold soft
  rw [ofReal_log (by positivity), ofReal_add, ofReal_one, ofReal_exp]

theorem div_fill (x : ℝ) : cexp (x:ℂ) / (1 + cexp (x:ℂ)) = (fill x : ℂ) := by
  unfold fill
  rw [ofReal_div, ofReal_add, ofReal_one, ofReal_exp]

theorem eq_re_of_im {z : ℂ} (h : z.im = 0) : z = (z.re : ℂ) := by
  apply Complex.ext
  · simp
  · simpa using h

theorem bm_soft {f : ℝ → ℝ} (hf : BM f) : BM fun y => soft (f y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  refine ⟨continuous_soft.measurable.comp hf.meas, M + |soft 0|, fun y => ?_⟩
  have h1 := soft_lipschitz (f y) 0
  have h2 := hM y
  rw [sub_zero] at h1
  rw [Real.norm_eq_abs] at h2 ⊢
  linarith [abs_sub_abs_le_abs_sub (soft (f y)) (soft 0)]

theorem bm_fill {f : ℝ → ℝ} (hf : BM f) : BM fun y => fill (f y) :=
  ⟨continuous_fill.measurable.comp hf.meas, 1, fun y => by
    rw [Real.norm_of_nonneg (fill_pos _).le]; exact (fill_lt_one _).le⟩

theorem exp_axis {z : ℂ} (h : z.im = 0) : ∃ r : ℝ, 0 < r ∧ cexp z = r :=
  ⟨Real.exp z.re, Real.exp_pos _, by rw [ofReal_exp]; congr 1; exact eq_re_of_im h⟩

section Build
variable {t β : ℝ} {σ : ℝ → ℝ} {l T : ℕ → ℝ → ℝ} {E : ℂ → ℂ}

/-- **The solution on the line satisfies the hypotheses of the continuation along the axis.** -/
theorem LineSol.climb (L : LineSol t β σ l T) (ht : 0 < t) (S : Src t E) (hσ : ∀ x : ℝ, E x = σ x) :
    ∃ (Y T' : ℕ → ℂ → ℂ) (ε : ℕ → ℝ), Climb t Y T' ε ∧ ∀ n (x : ℝ), T' n x = T n x := by
  obtain ⟨hS, eS⟩ : ∃ hS : ℕ → ℝ → ℝ, hS = fun n y => soft (l n y) := ⟨_, rfl⟩
  obtain ⟨hH, eH⟩ : ∃ hH : ℕ → ℝ → ℝ, hH = fun n y => fill (l n y) * T n y := ⟨_, rfl⟩
  have bS : ∀ n, BM (hS n) := fun n => by rw [eS]; exact bm_soft (L.bl n)
  have bH : ∀ n, BM (hH n) := fun n => by rw [eH]; exact (bm_fill (L.bl n)).mul (L.bT n)
  have vS : ∀ n x, hS n (-x) = hS n x := fun n x => by rw [eS]; change soft _ = soft _; rw [L.el]
  have vH : ∀ n x, hH n (-x) = hH n x := fun n x => by rw [eH]; change fill _ * _ = fill _ * _; rw [L.el, L.eT]
  -- the continuations in the strip |Im w| < t
  obtain ⟨lc, elc⟩ : ∃ lc : ℕ → ℂ → ℂ, lc = fun n w => (if n = 0 then (β:ℂ) * E w else 0) + ext t (nb hS n) w / 2 := ⟨_, rfl⟩
  obtain ⟨tc, etc⟩ : ∃ tc : ℕ → ℂ → ℂ, tc = fun n w => (if n = 0 then E w else 0) + ext t (nb hH n) w / 2 := ⟨_, rfl⟩
  have lr : ∀ n (x : ℝ), lc n x = l n x := by
    intro n x
    rw [elc]; change (if n = 0 then (β:ℂ) * E x else 0) + ext t (nb hS n) x / 2 = _
    rw [ext_real ht]
    rcases n with - | n
    · rw [ite_eq_left rfl, hσ, L.l0 x, eS]
      change _ + ((2 * cv (sLine t) (fun y => soft (l 1 y)) x : ℝ) : ℂ) / 2 = _
      push_cast; ring
    · rw [ite_eq_right (Nat.succ_ne_zero n), L.l1 n x, eS]
      change _ + ((2 * cv (sLine t) (fun y => soft (l n y) + soft (l (n+2) y)) x : ℝ) : ℂ) / 2 = _
      push_cast; ring
  have tr : ∀ n (x : ℝ), tc n x = T n x := by
    intro n x
    rw [etc]; change (if n = 0 then E x else 0) + ext t (nb hH n) x / 2 = _
    rw [ext_real ht]
    rcases n with - | n
    · rw [ite_eq_left rfl, hσ, L.T0 x, eH]
      change _ + ((2 * cv (sLine t) (fun y => fill (l 1 y) * T 1 y) x : ℝ) : ℂ) / 2 = _
      push_cast; ring
    · rw [ite_eq_right (Nat.succ_ne_zero n), L.T1 n x, eH]
      change _ + ((2 * cv (sLine t) (fun y => fill (l n y) * T n y + fill (l (n+2) y) * T (n+2) y) x : ℝ) : ℂ) / 2 = _
      push_cast; ring
  obtain ⟨r₀, r1, r2⟩ := S.thin
  obtain ⟨r, hr⟩ : ∃ r, r = min r₀ (t/2) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact lt_min r1 (half_pos ht)
  have rt : r < t := by rw [hr]; exact (min_le_right _ _).trans_lt (half_lt_self ht)
  have sE : SH r E := r2.mono (by rw [hr]; exact min_le_left _ _)
  have half : ∀ {G : ℂ → ℂ}, SH r G → SH r fun w => G w / 2 := fun {G} h => by
    have := h.mul (SH.const (r := r) (2⁻¹ : ℂ))
    simpa only [div_eq_mul_inv] using this
  have sl : ∀ n, SH r (lc n) := fun n => by
    have a := half (ext_SH ht r0.le rt (bm_nb bS n))
    rw [elc]
    by_cases h : n = 0
    · simp only [h, ite_eq_left]
      rw [h] at a
      exact ((SH.const (β:ℂ)).mul sE).add a
    · simp only [h, ite_eq_right_iff, IsEmpty.forall_iff, ite_false]
      exact (SH.const 0).add a
  have st : ∀ n, SH r (tc n) := fun n => by
    have a := half (ext_SH ht r0.le rt (bm_nb bH n))
    rw [etc]
    by_cases h : n = 0
    · simp only [h, ite_eq_left]
      rw [h] at a
      exact sE.add a
    · simp only [h, ite_false]
      exact (SH.const 0).add a
  have la : ∀ n (y : ℝ), |y| < t → (lc n (y * I)).im = 0 := fun n y hy => by
    rw [elc]
    change ((if n = 0 then (β:ℂ) * E (y * I) else 0) + ext t (nb hS n) (y * I) / 2).im = 0
    rw [add_im, Complex.div_ofNat_im, ext_axis t (nb_even vS n), zero_div, add_zero]
    by_cases h : n = 0
    · rw [ite_eq_left h, Complex.im_ofReal_mul, S.axis y hy, mul_zero]
    · rw [ite_eq_right h, zero_im]
  have ta : ∀ n (y : ℝ), |y| < t → (tc n (y * I)).im = 0 := fun n y hy => by
    rw [etc]
    change ((if n = 0 then E (y * I) else 0) + ext t (nb hH n) (y * I) / 2).im = 0
    rw [add_im, Complex.div_ofNat_im, ext_axis t (nb_even vH n), zero_div, add_zero]
    by_cases h : n = 0
    · rw [ite_eq_left h, S.axis y hy]
    · rw [ite_eq_right h, zero_im]
  have lo := fun n => (sl n).soft_fill r0 fun x => by rw [lr, ofReal_im]
  choose ρ ρ1 ρ2 ρ3 ρ4 ρ5 using lo
  obtain ⟨U, ηU, hU⟩ := nb_cross ht (hc := fun n w => Complex.log (1 + cexp (lc n w))) bS vS ρ1 ρ3
    (fun n x => by change Complex.log (1 + cexp (lc n x)) = _; rw [lr, log_soft, eS]) (fun n y hy => by
      change (Complex.log (1 + cexp (lc n (y * I)))).im = 0
      rw [eq_re_of_im (la n y (hy.trans_le ((ρ2 n).trans rt.le))), log_soft, ofReal_im])
  obtain ⟨V, ηV, hV⟩ := nb_cross ht (hc := fun n w => tc n w * (cexp (lc n w) / (1 + cexp (lc n w)))) bH vH ρ1
    (fun n => ((st n).mono (ρ2 n)).mul (ρ4 n))
    (fun n x => by
      change tc n x * (cexp (lc n x) / (1 + cexp (lc n x))) = _
      rw [lr, div_fill, tr, eH]; change _ = ((fill (l n x) * T n x : ℝ) : ℂ); push_cast; ring) (fun n y hy => by
      have h := hy.trans_le ((ρ2 n).trans rt.le)
      change (tc n (y * I) * (cexp (lc n (y * I)) / (1 + cexp (lc n (y * I))))).im = 0
      rw [eq_re_of_im (la n y h), div_fill, Complex.im_mul_ofReal, ta n y h, zero_mul])
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ → ℂ → ℂ, Y = fun n w => cexp ((if n = 0 then (β:ℂ) * E w else 0) + U n w) := ⟨_, rfl⟩
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℂ → ℂ, T' = fun n w => (if n = 0 then E w else 0) + V n w := ⟨_, rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ε = fun n => min (min (ηU (n+1)) (ηV (n+1))) (min (ρ n) (ρ (n+2))) := ⟨_, rfl⟩
  have yl : ∀ n (w : ℂ), |w.im| < t → Y n w = cexp (lc n w) := fun n w hw => by
    rw [hY, elc]; change cexp (_ + U n w) = _; rw [(hU n).2.2.2.1 w hw]
  have tl : ∀ n (w : ℂ), |w.im| < t → T' n w = tc n w := fun n w hw => by
    rw [hT', etc]; change _ + V n w = _; rw [(hV n).2.2.2.1 w hw]
  have yS : ∀ n w, Y (n+1) w = cexp (U (n+1) w) := fun n w => by
    rw [hY]; change cexp ((if n + 1 = 0 then _ else 0) + _) = _; rw [ite_eq_right (Nat.succ_ne_zero n), zero_add]
  have tS : ∀ n w, T' (n+1) w = V (n+1) w := fun n w => by
    rw [hT']; change (if n + 1 = 0 then _ else 0) + _ = _; rw [ite_eq_right (Nat.succ_ne_zero n), zero_add]
  have y0 : ∀ w, Y 0 w = cexp (β * E w + U 0 w) := fun w => by
    rw [hY]; change cexp ((if (0:ℕ) = 0 then _ else 0) + _) = _; rw [ite_eq_left rfl]
  have t0 : ∀ w, T' 0 w = E w + V 0 w := fun w => by
    rw [hT']; change (if (0:ℕ) = 0 then _ else 0) + _ = _; rw [ite_eq_left rfl]
  have e1 : ∀ n, ε n ≤ ηU (n+1) := fun n => by rw [hε]; exact (min_le_left _ _).trans (min_le_left _ _)
  have e2 : ∀ n, ε n ≤ ηV (n+1) := fun n => by rw [hε]; exact (min_le_left _ _).trans (min_le_right _ _)
  have e3 : ∀ n, ε n ≤ ρ n := fun n => by rw [hε]; exact (min_le_right _ _).trans (min_le_left _ _)
  have e4 : ∀ n, ε n ≤ ρ (n+2) := fun n => by rw [hε]; exact (min_le_right _ _).trans (min_le_right _ _)
  have e0 : ∀ n, 0 < ε n := fun n => by
    rw [hε]; exact lt_min (lt_min (hU _).1 (hV _).1) (lt_min (ρ1 _) (ρ1 _))
  have ρt : ∀ n, ρ n < t := fun n => (ρ2 n).trans_lt rt
  have him : ∀ y : ℝ, ((y:ℂ) * I).im = y := fun y => by simp
  have ne1 : ∀ n (v : ℂ), |v.im| < ρ n → 1 + Y n v ≠ 0 := fun n v hv => by
    rw [yl n v (hv.trans (ρt n))]; exact ρ5 n v hv
  have aU : ∀ n (w : ℂ), |w.im| < t + ηU n → AnalyticAt ℂ (U n) w := fun n w hw => analytic_strip (hU n).2.2.1 hw
  have aV : ∀ n (w : ℂ), |w.im| < t + ηV n → AnalyticAt ℂ (V n) w := fun n w hw => analytic_strip (hV n).2.2.1 hw
  have fY0 : Y 0 = fun w => cexp (β * E w + U 0 w) := funext y0
  have fT0 : T' 0 = fun w => E w + V 0 w := funext t0
  have an0 : ∀ w : ℂ, AnalyticAt ℂ E w → |w.im| < t + ηU 0 → |w.im| < t + ηV 0 →
      AnalyticAt ℂ (Y 0) w ∧ AnalyticAt ℂ (T' 0) w := fun w h1 h2 h3 => by
    rw [fY0, fT0]
    exact ⟨((analyticAt_const.mul h1).add (aU 0 w h2)).cexp, h1.add (aV 0 w h3)⟩
  have hu0 := (hU 0).1
  have hv0 := (hV 0).1
  have hpath : Tendsto (fun x : ℝ => (x:ℂ) + t * I) (𝓝[>] 0) (𝓝 (t * I)) := by
    have c : Continuous fun x : ℝ => (x:ℂ) + t * I := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have top : |((t:ℂ) * I).im| = t := by rw [him, abs_of_pos ht]
  have bU : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖U 0 (x + t * I)‖ ≤ ‖U 0 (t * I)‖ + 1 :=
    (((aU 0 _ (by rw [top]; linarith)).continuousAt.tendsto.comp hpath).norm.eventually_lt_const (lt_add_one _)).mono
      fun x hx => le_of_lt hx
  have bV : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖V 0 (x + t * I)‖ ≤ ‖V 0 (t * I)‖ + 1 :=
    (((aV 0 _ (by rw [top]; linarith)).continuousAt.tendsto.comp hpath).norm.eventually_lt_const (lt_add_one _)).mono
      fun x hx => le_of_lt hx
  obtain ⟨M, hM⟩ := S.re_top
  have bY : ∀ᶠ x : ℝ in 𝓝[>] 0, |((β:ℂ) * E (x + t * I) + U 0 (x + t * I)).re| ≤ |β| * M + (‖U 0 (t * I)‖ + 1) := by
    filter_upwards [hM, bU] with x h1 h2
    rw [add_re, Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_re_le_norm _).trans h2))
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  refine ⟨Y, T', ε, ⟨ht, fun n => ⟨e0 n, (e1 n).trans_lt (hU _).2.1⟩, fun n w => by rw [hY]; exact Complex.exp_ne_zero _,
    fun n v hv => ⟨ne1 n v (hv.trans_le (e3 n)), ne1 (n+2) v (hv.trans_le (e4 n))⟩,
    fun w hw => an0 w (analytic_strip S.diff hw) (by linarith) (by linarith), fun n w hw => ?_,
    fun y hy => ?_, fun n y hy => ?_, fun n v hv => ?_, fun n v hv => ?_, ?_, ?_, ?_⟩, fun n x => ?_⟩
  · have fY : Y (n+1) = fun w => cexp (U (n+1) w) := funext (yS n)
    have fT : T' (n+1) = V (n+1) := funext (tS n)
    rw [fY, fT]
    exact ⟨(aU (n+1) w (by linarith [e1 n])).cexp, aV (n+1) w (by linarith [e2 n])⟩
  · rw [yl 0 _ (by rwa [him])]; exact exp_axis (la 0 y hy)
  · rw [yS]; exact exp_axis ((hU (n+1)).2.2.2.2.2 y (by linarith [e1 n]))
  · have a1 := hv.trans_le (e3 n)
    have a2 := hv.trans_le (e4 n)
    rw [yS, yS, ← Complex.exp_add, (hU (n+1)).2.2.2.2.1 v (hv.trans_le (e1 n)), yl n v (a1.trans (ρt n)),
      yl (n+2) v (a2.trans (ρt _))]
    change cexp (Complex.log (1 + cexp (lc n v)) + Complex.log (1 + cexp (lc (n+2) v))) = _
    rw [Complex.exp_add, Complex.exp_log (ρ5 n v a1), Complex.exp_log (ρ5 (n+2) v a2)]
  · have a1 := hv.trans_le (e3 n)
    have a2 := hv.trans_le (e4 n)
    rw [tS, tS, (hV (n+1)).2.2.2.2.1 v (hv.trans_le (e2 n)), yl n v (a1.trans (ρt n)), yl (n+2) v (a2.trans (ρt _)),
      tl n v (a1.trans (ρt n)), tl (n+2) v (a2.trans (ρt _)), mul_div_assoc, mul_div_assoc]
    rfl
  · have h1 : ∀ᶠ w in 𝓝[≠] ((t:ℂ) * I), |w.im| < t + ηU 0 := nhdsWithin_le_nhds
      (strip_nhds (by rw [top]; linarith))
    have h2 : ∀ᶠ w in 𝓝[≠] ((t:ℂ) * I), |w.im| < t + ηV 0 := nhdsWithin_le_nhds
      (strip_nhds (by rw [top]; linarith))
    filter_upwards [S.punct, h1, h2] with w a b c using an0 w a b c
  · refine ⟨Real.exp (|β| * M + (‖U 0 (t * I)‖ + 1)), bY.mono fun x hx => ?_⟩
    rw [y0, Complex.norm_exp]
    exact Real.exp_le_exp.2 ((le_abs_self _).trans hx)
  · have h1 := blow (F := 𝓝[>] (0:ℝ)) (q := fun _ => 1) (L := 1) (g := fun x : ℝ => E (x + t * I))
      (s := fun x : ℝ => V 0 (x + t * I)) tendsto_const_nhds one_ne_zero S.top ⟨_, bV⟩
    refine tendsto_atTop_mono' _ ?_ (h1.const_mul_atTop (Real.exp_pos (-(|β| * M + (‖U 0 (t * I)‖ + 1)))))
    filter_upwards [bY] with x hx
    rw [norm_mul, y0, t0, Complex.norm_exp, one_mul]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (abs_le.1 hx).1) (norm_nonneg _)
  · rw [tl n x (by simpa using ht), tr]

/-- Distinct rows of the solution are not proportional: the points where T_n = c T_{n'} do not accumulate. -/
theorem LineSol.not_prop (L : LineSol t β σ l T) (ht : 0 < t) (S : Src t E) (hσ : ∀ x : ℝ, E x = σ x)
    (hT : ∀ n x, 0 < T n x) {n n' : ℕ} (hn : n ≠ n') (c x₀ : ℝ) : ¬ ∃ᶠ x : ℝ in 𝓝[≠] x₀, T n x = c * T n' x := by
  obtain ⟨Y, T', ε, C, hC⟩ := L.climb ht S hσ
  intro h
  rcases lt_or_gt_of_ne hn with h1 | h1
  · exact C.not_prop h1 (c:ℂ) (x₀ := x₀) (h.mono fun x hx => by rw [hC, hC, hx, ofReal_mul])
  · refine C.not_prop h1 ((c⁻¹ : ℝ) : ℂ) (x₀ := x₀) (h.mono fun x hx => ?_)
    have hc : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hx; exact (hT n x).ne' hx
    rw [hC, hC, ← ofReal_mul, hx, inv_mul_cancel_left₀ hc]

end Build

theorem SH.congr {r : ℝ} {G G' : ℂ → ℂ} (h : SH r G) (he : ∀ w : ℂ, |w.im| < r → G' w = G w) : SH r G' := by
  obtain ⟨M, h0, hM⟩ := h.bdd
  refine ⟨fun w hw => (h.diff w hw).congr_of_eventuallyEq ((strip_nhds hw).mono fun v hv => he v hv), M, h0, fun w hw => ?_⟩
  rw [he w hw]; exact hM w hw

/-- A driving term of the form A/D + W with a simple zero of D at it. -/
theorem Src.of_pole {t η A : ℝ} {D W : ℂ → ℂ} {d : ℂ} (hη : 0 < η) (hD : Differentiable ℂ D)
    (h0 : D (t * I) = 0) (h1 : HasDerivAt D d (t * I)) (hd : d ≠ 0) (hn : ∀ w : ℂ, |w.im| < t → D w ≠ 0)
    (hb : ∃ r m, 0 < r ∧ 0 < m ∧ ∀ w : ℂ, |w.im| < r → m ≤ ‖D w‖) (ha : ∀ y : ℝ, |y| < t → (D (y * I)).im = 0)
    (hr : ∃ M, ∀ᶠ x : ℝ in 𝓝[>] 0, |((D (x + t * I))⁻¹).re| ≤ M) (ht : 0 < t) (hA : 0 < A)
    (hW : ∀ w : ℂ, |w.im| < t + η → DifferentiableAt ℂ W w) (hWb : ∃ r, 0 < r ∧ SH r W)
    (hWa : ∀ y : ℝ, |y| < t → (W (y * I)).im = 0) : Src t fun w => A * (D w)⁻¹ + W w := by
  have him : |((t:ℂ) * I).im| = t := by
    have : ((t:ℂ) * I).im = t := by simp
    rw [this, abs_of_pos ht]
  have aW : AnalyticAt ℂ W (t * I) := analytic_strip hW (by rw [him]; linarith)
  have hpath : Tendsto (fun x : ℝ => (x:ℂ) + t * I) (𝓝[>] 0) (𝓝 (t * I)) := by
    have c : Continuous fun x : ℝ => (x:ℂ) + t * I := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have hpath' : Tendsto (fun x : ℝ => (x:ℂ) + t * I) (𝓝[>] 0) (𝓝[≠] (t * I)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hpath, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx h
    have h2 : (x:ℂ) = 0 := by simpa using h
    exact (ne_of_gt hx) (by exact_mod_cast h2)
  have bW : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖W (x + t * I)‖ ≤ ‖W (t * I)‖ + 1 :=
    ((aW.continuousAt.tendsto.comp hpath).norm.eventually_lt_const (lt_add_one _)).mono fun x hx => le_of_lt hx
  have hp : ∀ᶠ w in 𝓝[≠] ((t:ℂ) * I), D w ≠ 0 := h1.eventually_ne hd
  refine ⟨fun w hw => (((hD w).inv (hn w hw)).const_mul _).add (hW w (by linarith)), ?_, fun y hy => ?_, ?_, ?_, ?_⟩
  · obtain ⟨r, m, r0, m0, hm⟩ := hb
    obtain ⟨r', r0', hr'⟩ := hWb
    refine ⟨min r r', lt_min r0 r0', SH.add ⟨fun w hw => ?_, A * m⁻¹, by positivity, fun w hw => ?_⟩
      (hr'.mono (min_le_right _ _))⟩
    · have h2 : D w ≠ 0 := fun h => by
        have := hm w (hw.trans_le (min_le_left _ _)); rw [h, norm_zero] at this; linarith
      exact ((hD w).inv h2).const_mul _
    · rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg hA.le]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ m0 (hm w (hw.trans_le (min_le_left _ _)))) hA.le
  · change ((A:ℂ) * (D (y * I))⁻¹ + W (y * I)).im = 0
    rw [add_im, Complex.im_ofReal_mul, Complex.inv_im, ha y hy, hWa y hy]; simp
  · filter_upwards [hp, nhdsWithin_le_nhds (strip_nhds (r := t + η) (w := (t:ℂ) * I) (by rw [him]; linarith))] with w k1 k2
    exact (analyticAt_const.mul ((hD.analyticAt w).inv k1)).add (analytic_strip hW k2)
  · obtain ⟨M, hM⟩ := hr
    refine ⟨A * M + (‖W (t * I)‖ + 1), ?_⟩
    filter_upwards [hM, bW] with x k1 k2
    rw [add_re, Complex.re_ofReal_mul]
    refine (abs_add_le _ _).trans (add_le_add ?_ ((Complex.abs_re_le_norm _).trans k2))
    rw [abs_mul, abs_of_pos hA]; exact mul_le_mul_of_nonneg_left k1 hA.le
  · have h2 : Tendsto (fun x : ℝ => D (x + t * I)) (𝓝[>] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hpath'.eventually hp⟩
      have := (hD.continuous.tendsto ((t:ℂ) * I)).comp hpath
      rwa [h0] at this
    exact blow (q := fun _ => (A:ℂ)) (L := (A:ℂ)) (g := fun x : ℝ => (D (x + t * I))⁻¹) (s := fun x : ℝ => W (x + t * I))
      tendsto_const_nhds (by exact_mod_cast hA.ne') ((tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ)).comp h2) ⟨_, bW⟩

/-- Δ = 1: the continuation of s(x) = 1/(4t cosh(πx/2t)). -/
theorem src_line {t : ℝ} (ht : 0 < t) : Src t fun w => ((1 / (4 * π * (t/π)) : ℝ) : ℂ) *
    (Complex.cosh (w / (2 * ((t/π : ℝ) : ℂ))))⁻¹ + 0 := by
  have hπ := Real.pi_pos
  obtain ⟨c, hc⟩ : ∃ c, c = t/π := ⟨_, rfl⟩
  have c0 : 0 < c := by rw [hc]; positivity
  have hcC : (c:ℂ) ≠ 0 := by exact_mod_cast c0.ne'
  have htc : t = π * c := by rw [hc]; field_simp
  rw [← hc]
  have e1 : (t:ℂ) * I / (2 * (c:ℂ)) = ((π:ℂ) / 2) * I := by rw [htc]; push_cast; field_simp
  have hs : Complex.cosh ((t:ℂ) * I / (2 * (c:ℂ))) = 0 := by rw [e1, Complex.cosh_mul_I, Complex.cos_pi_div_two]
  have hv : Complex.sinh ((t:ℂ) * I / (2 * (c:ℂ))) = I := by rw [e1, Complex.sinh_mul_I, Complex.sin_pi_div_two, one_mul]
  have lt_div : ∀ {a : ℝ}, a < t → a / π < c := fun {a} h => by rw [hc]; exact div_lt_div_of_pos_right h hπ
  have hd : ∀ w : ℂ, HasDerivAt (fun w : ℂ => Complex.cosh (w / (2 * (c:ℂ)))) (Complex.sinh (w / (2 * (c:ℂ))) * (1 / (2 * (c:ℂ)))) w :=
    fun w => (Complex.hasDerivAt_cosh _).comp w ((hasDerivAt_id w).div_const _)
  refine Src.of_pole (η := 1) (D := fun w : ℂ => Complex.cosh (w / (2 * (c:ℂ)))) (W := fun _ => 0) one_pos
    (fun w => (hd w).differentiableAt) hs (hd _) (by rw [hv]; simp [hcC]) (fun w hw => ?_) ?_ (fun y hy => ?_) ⟨0, ?_⟩ ht
    (by positivity) (fun _ _ => differentiableAt_const 0) ⟨1, one_pos, SH.const 0⟩ (fun _ _ => zero_im)
  · exact Plane.cosh_ne (y := |w.im| / π) (by positivity) (lt_div hw) (by rw [mul_div_cancel₀ _ hπ.ne'])
  · have h1 : t / 2 / π < c := lt_div (half_lt_self ht)
    have h2 : (0:ℝ) ≤ t / 2 / π := by positivity
    refine ⟨t/2, Real.cos (π * (t/2/π) / (2*c)), half_pos ht, Plane.cos_angle_pos h2 h1, fun w hw => ?_⟩
    have h3 := Plane.cosh_lower h2 h1 (w := w) (by rw [mul_div_cancel₀ _ hπ.ne']; exact hw.le)
    refine le_trans ?_ h3
    exact le_mul_of_one_le_left (Plane.cos_angle_pos h2 h1).le (Real.one_le_cosh _)
  · have e2 : (y:ℂ) * I / (2 * (c:ℂ)) = ((y / (2 * c) : ℝ) : ℂ) * I := by push_cast; ring
    rw [e2, Complex.cosh_mul_I, ← ofReal_cos, ofReal_im]
  · refine Eventually.of_forall fun x => ?_
    have e2 : ((x:ℂ) + t * I) / (2 * (c:ℂ)) = ((x / (2 * c) : ℝ) : ℂ) + ((π:ℂ) / 2) * I := by rw [add_div, e1]; push_cast; ring
    rw [e2, Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, Complex.cos_pi_div_two, Complex.sin_pi_div_two,
      mul_zero, zero_add, one_mul, ← ofReal_sinh, Complex.inv_re, Complex.re_ofReal_mul, I_re, mul_zero, zero_div, abs_zero]

/-- The kernel s on the circle, lifted to the line: s = a_t - s * a_{2t}. -/
theorem lift_sCirc {t : ℝ} (ht : 0 < t) (x : ℝ) :
    lift (sCirc t) x = aPer t x - cv (sLine t) (lift (aCirc (2 * t))) x := by
  have h2 : (0:ℝ) < 2 * t := by positivity
  have h := aCirc_first ht (x : Circ)
  rw [HalfKernel.cv_eq] at h
  have h3 : ∫ y : Circ, (circHalf t ht).s y • aCirc (2 * t) ((x : Circ) - y) =
      ∫ v : Circ, sCirc t ((x : Circ) - v) * aCirc (2 * t) v := by
    rw [← integral_sub_left_eq_self (fun v => sCirc t ((x : Circ) - v) * aCirc (2 * t) v) volume (x : Circ)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [sub_sub_cancel, smul_eq_mul]; rfl
  rw [h3, circ_cv ht (continuous_aCirc h2)] at h
  change aPer t x = lift (sCirc t) x + _ at h
  linarith

section Den
variable {t : ℝ}

/-- The denominator of the kernel a_t on the circle. -/
def dn (t : ℝ) (w : ℂ) : ℂ := (Real.cosh t : ℂ) - Complex.cos w

theorem dn_re (t : ℝ) (w : ℂ) : (dn t w).re = Real.cosh t - Real.cos w.re * Real.cosh w.im := by
  unfold dn
  rw [sub_re, ofReal_re, Complex.cos_eq w, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul,
    sub_re, ofReal_re, Complex.re_ofReal_mul, I_re, mul_zero, sub_zero]

theorem dn_im (t : ℝ) (w : ℂ) : (dn t w).im = Real.sin w.re * Real.sinh w.im := by
  unfold dn
  rw [sub_im, ofReal_im, Complex.cos_eq w, ← ofReal_cos, ← ofReal_cosh, ← ofReal_sin, ← ofReal_sinh, ← ofReal_mul, ← ofReal_mul,
    sub_im, ofReal_im, Complex.im_ofReal_mul, I_im, mul_one, zero_sub, zero_sub, neg_neg]

theorem dn_lower {r : ℝ} {w : ℂ} (hw : |w.im| ≤ r) : Real.cosh t - Real.cosh r ≤ ‖dn t w‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  rw [dn_re]
  have h1 : Real.cosh w.im ≤ Real.cosh r := Real.cosh_le_cosh.2 (hw.trans (le_abs_self r))
  have h2 := mul_le_mul_of_nonneg_right (Real.cos_le_one w.re) (Real.cosh_pos w.im).le
  linarith

theorem dn_gap {r : ℝ} (hr : 0 ≤ r) (h : r < t) : 0 < Real.cosh t - Real.cosh r := by
  have := Real.cosh_lt_cosh.2 (show |r| < |t| by rw [abs_of_nonneg hr, abs_of_nonneg (hr.trans h.le)]; exact h)
  linarith

theorem dn_ne {w : ℂ} (hw : |w.im| < t) : dn t w ≠ 0 := fun h => by
  have h1 := dn_lower (t := t) (le_refl |w.im|)
  rw [h, norm_zero] at h1
  linarith [dn_gap (abs_nonneg _) hw]

theorem dn_deriv (t : ℝ) (w : ℂ) : HasDerivAt (dn t) (Complex.sin w) w := by
  have := (Complex.hasDerivAt_cos w).const_sub (Real.cosh t : ℂ)
  rwa [neg_neg] at this

theorem dn_axis (t y : ℝ) : (dn t (y * I)).im = 0 := by rw [dn_im]; simp

/-- The kernel a_t on the circle is holomorphic and bounded in each strip |Im w| < r with r < t. -/
theorem per_SH {r : ℝ} (hr : 0 ≤ r) (h : r < t) (A : ℝ) : SH r fun w => (A:ℂ) * (dn t w)⁻¹ := by
  have hg := dn_gap hr h
  refine ⟨fun w hw => (((dn_deriv t w).differentiableAt).inv (dn_ne (hw.trans h))).const_mul _,
    |A| * (Real.cosh t - Real.cosh r)⁻¹, by positivity, fun w hw => ?_⟩
  rw [norm_mul, norm_inv, norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ hg (dn_lower hw.le)) (abs_nonneg _)

theorem per_real (t x : ℝ) : ((Real.sinh t / (2 * π) : ℝ) : ℂ) * (dn t x)⁻¹ = (aPer t x : ℂ) := by
  unfold dn aPer
  rw [← ofReal_cos, ← ofReal_sub, ← ofReal_inv, ← ofReal_mul]
  congr 1
  rw [← div_eq_mul_inv, div_div]

/-- Δ > 1: the continuation of s = a_t - s * a_{2t}. -/
theorem src_circ (ht : 0 < t) : ∃ E : ℂ → ℂ, Src t E ∧ ∀ x : ℝ, E x = lift (sCirc t) x := by
  have hπ := Real.pi_pos
  have h2 : (0:ℝ) < 2 * t := by positivity
  have htt : t < 2 * t := by linarith
  have hs := Real.sinh_pos_iff.2 ht
  have hf : lift (aCirc (2 * t)) = aPer (2 * t) := rfl
  obtain ⟨U, η, u1, u2, -, u3, u4, -, u6⟩ := cross_even ht (lift_bm (continuous_aCirc h2)) (fun x => by
      rw [hf]; unfold aPer; rw [Real.cos_neg]) ht (per_SH ht.le htt (Real.sinh (2 * t) / (2 * π)))
    (fun x => per_real (2 * t) x) (fun y _ => by
      rw [Complex.im_ofReal_mul, Complex.inv_im, dn_axis]; simp)
  have e0 : dn t ((t:ℂ) * I) = 0 := by
    apply Complex.ext
    · rw [dn_re]; simp
    · exact dn_axis t t
  refine ⟨fun w => ((Real.sinh t / (2 * π) : ℝ) : ℂ) * (dn t w)⁻¹ + -U w, Src.of_pole (d := Complex.sin (t * I)) u1
    (fun w => (dn_deriv t w).differentiableAt) e0 (dn_deriv t _) ?_ (fun w hw => dn_ne hw)
    ⟨t/2, Real.cosh t - Real.cosh (t/2), half_pos ht, dn_gap (half_pos ht).le (half_lt_self ht), fun w hw => dn_lower hw.le⟩
    (fun y _ => dn_axis t y) ⟨Real.cosh t / Real.sinh t ^ 2, ?_⟩ ht (by positivity) (fun w hw => (u3 w hw).neg)
    ⟨t/2, half_pos ht, ?_⟩ (fun y hy => ?_), fun x => ?_⟩
  · rw [Complex.sin_mul_I, ← ofReal_sinh]
    exact mul_ne_zero (by exact_mod_cast hs.ne') I_ne_zero
  · filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with x hx
    have hc : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2, Real.two_le_pi]⟩
    have hc1 := Real.cos_le_one x
    have r1 : ((x:ℂ) + t * I).re = x := by simp
    have i1 : ((x:ℂ) + t * I).im = t := by simp
    have k1 : (dn t (x + t * I)).re = Real.cosh t * (1 - Real.cos x) := by rw [dn_re, r1, i1]; ring
    have k2 : (dn t (x + t * I)).im = Real.sin x * Real.sinh t := by rw [dn_im, r1, i1]
    have hch := Real.cosh_pos t
    rw [Complex.inv_re, k1, abs_of_nonneg (div_nonneg (mul_nonneg hch.le (by linarith)) (Complex.normSq_nonneg _))]
    refine div_le_of_le_mul₀ (Complex.normSq_nonneg _) (by positivity) ?_
    have k3 : Real.sinh t ^ 2 * (1 - Real.cos x) ≤ Complex.normSq (dn t (x + t * I)) := by
      rw [Complex.normSq_apply, k1, k2]
      have k4 := Real.sin_sq_add_cos_sq x
      have k5 : (1 - Real.cos x) ≤ Real.sin x ^ 2 := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_right k5 (sq_nonneg (Real.sinh t)), mul_self_nonneg (Real.cosh t * (1 - Real.cos x))]
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left k3 hch.le]
  · have a := (ext_SH ht (half_pos ht).le (half_lt_self ht) (lift_bm (continuous_aCirc h2))).mul (SH.const (r := t/2) (-2⁻¹ : ℂ))
    refine a.congr fun w hw => ?_
    rw [u4 w (hw.trans (half_lt_self ht))]; ring
  · change (-U (y * I)).im = 0
    rw [neg_im, u6 y (by linarith), neg_zero]
  · change _ + -U x = _
    rw [per_real, u4 x (by simpa using ht), ext_real ht, lift_sCirc ht]
    push_cast; ring

end Den

/-- Zeros on a compact interval: finitely many if they do not accumulate. -/
theorem finite_of_isolated {P : ℝ → Prop} (h : ∀ x₀, ¬ ∃ᶠ x in 𝓝[≠] x₀, P x) (u v : ℝ) : {x ∈ Icc u v | P x}.Finite := by
  by_contra hs
  obtain ⟨x, -, hx⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hs isCompact_Icc (sep_subset _ _)
  exact h x ((accPt_iff_frequently_nhdsNE.1 hx).mono fun y hy => hy.2)

/-- Linear independence of two positive functions on an interval, from isolated points of proportionality. -/
theorem indep_of_isolated {F G : ℝ → ℝ} (hG : ∀ x, 0 < G x) (h : ∀ c x₀ : ℝ, ¬ ∃ᶠ x in 𝓝[≠] x₀, F x = c * G x)
    {u v : ℝ} (huv : u < v) {p q : ℝ} (hpq : ∀ x ∈ Ioo u v, p * F x + q * G x = 0) : p = 0 ∧ q = 0 := by
  have hm : (u + v) / 2 ∈ Ioo u v := ⟨by linarith, by linarith⟩
  have hp : p = 0 := by
    by_contra hp
    refine h (-q / p) ((u + v) / 2) (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hm)] with x hx
    have := hpq x hx
    field_simp
    linarith
  refine ⟨hp, ?_⟩
  have := hpq _ hm
  rw [hp, zero_mul, zero_add] at this
  exact (mul_eq_zero.1 this).resolve_right (hG _).ne'

section Isotropic
variable {b z : ℝ} {l T : ℕ → ℝ → ℝ}

theorem KOp_rows (s : ℝ → ℝ) (h : ℕ → ℝ → ℝ) : (∀ x, KOp volume s h 1 x = cv s (h 2) x) ∧
    ∀ n x, KOp volume s h (n+2) x = cv s (fun y => h (n+1) y + h (n+3) y) x := by
  constructor
  · intro x
    rw [KOp_cv]
    exact congrArg (fun F => cv s F x) (funext fun y => by rw [ite_eq_left rfl, zero_add])
  · intro n x
    rw [KOp_cv]
    exact congrArg (fun F => cv s F x) (funext fun y => by rw [ite_eq_right (by omega)]; rfl)

theorem line_sol (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) :
    LineSol 1 (4 * π * b * 1) (sLine 1) (fun n => l (n+1)) (fun n => T (n+1)) := by
  have el : ∀ n, l (n+1) = lineModel.l z b (n+1) := fun n => funext fun x => (lineModel.solution_eq hl hT (by omega) x).1
  have eT : ∀ n, T (n+1) = lineModel.T z b (n+1) := fun n => funext fun x => (lineModel.solution_eq hl hT (by omega) x).2
  refine ⟨fun n => by rw [el]; exact lineModel.l_bm z b _, fun n => by rw [eT]; exact lineModel.T_bm z b _,
    fun n x => by rw [el]; exact lineModel.l_even z b _ x, fun n x => by rw [eT]; exact lineModel.T_even z b _ x,
    fun x => ?_, fun x => ?_, fun n x => ?_, fun n x => ?_⟩
  · have h := hl.eq 1 le_rfl x
    rw [(KOp_rows _ _).1] at h
    exact h
  · have h := hT.eq 1 le_rfl x
    rw [(KOp_rows _ _).1] at h
    exact h
  · have h := hl.eq (n+2) (by omega) x
    rw [(KOp_rows _ _).2, show src lineModel.S.s (n+2) x = 0 from ite_eq_right (by omega), mul_zero, zero_add] at h
    exact h
  · have h := hT.eq (n+2) (by omega) x
    rw [(KOp_rows _ _).2, show src lineModel.S.s (n+2) x = 0 from ite_eq_right (by omega), zero_add] at h
    exact h

/-- Δ = 1: the points of proportionality of two rows are isolated. -/
theorem isolated_isotropic (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (c x₀ : ℝ) : ¬ ∃ᶠ x in 𝓝[≠] x₀, T j x = c * T k x := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine (line_sol hl hT).not_prop one_pos (src_line one_pos) (fun x => ?_) (fun n x => ?_) (by omega : n ≠ m) c x₀
  · rw [add_zero, ← sC_real one_pos]
    unfold Plane.sC
    push_cast; ring
  · change 0 < T (n+1) x
    rw [(lineModel.solution_eq hl hT (by omega) x).2]; exact lineModel.T_pos z b n x

/-- **Lemma 6.4 (lem:different) for Δ = 1**: on every open interval the total densities T_j, T_k of two distinct
rows are linearly independent, for all real b and z. -/
theorem lemma_6_4_isotropic (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    {u v : ℝ} (huv : u < v) {p q : ℝ} (h : ∀ x ∈ Ioo u v, p * T j x + q * T k x = 0) : p = 0 ∧ q = 0 := by
  refine indep_of_isolated (fun x => ?_) (isolated_isotropic hl hT hj hk hjk) huv h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [(lineModel.solution_eq hl hT hk x).2]; exact lineModel.T_pos z b m x

/-- The ratio T_j/T_k of two distinct rows takes each value finitely often on a compact interval. -/
theorem ratio_finite_isotropic (hl : NonlinearTBA volume lineModel.S.s 1 b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
    (c u v : ℝ) : {x ∈ Icc u v | T j x = c * T k x}.Finite :=
  finite_of_isolated (isolated_isotropic hl hT hj hk hjk c) u v

end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}

theorem KOp_rows_circ {t : ℝ} (ht : 0 < t) {h : ℕ → Circ → ℝ} (hh : ∀ j, 1 ≤ j → Continuous (h j)) :
    (∀ x : ℝ, KOp volume (sCirc t) h 1 (x : Circ) = cv (sLine t) (fun y => h 2 (y : Circ)) x) ∧
    ∀ n (x : ℝ), KOp volume (sCirc t) h (n+2) (x : Circ) =
      cv (sLine t) (fun y => h (n+1) (y : Circ) + h (n+3) (y : Circ)) x := by
  constructor
  · intro x
    have e : KOp volume (sCirc t) h 1 (x : Circ) = ∫ v : Circ, sCirc t ((x : Circ) - v) * h 2 v := by
      unfold KOp
      rw [show (fun y => (if (1:ℕ) = 1 then 0 else h (1-1) y) + h (1+1) y) = h 2 from
        funext fun y => by rw [ite_eq_left rfl, zero_add]]
      exact Axis.conv_swap _ _ _
    rw [e, circ_cv ht (hh 2 (by omega))]; rfl
  · intro n x
    have e : KOp volume (sCirc t) h (n+2) (x : Circ) = ∫ v : Circ, sCirc t ((x : Circ) - v) * (h (n+1) v + h (n+3) v) := by
      unfold KOp
      rw [show (fun y => (if n + 2 = 1 then 0 else h (n+2-1) y) + h (n+2+1) y) = fun y => h (n+1) y + h (n+3) y from
        funext fun y => by rw [ite_eq_right (by omega)]; rfl]
      exact Axis.conv_swap _ _ _
    rw [e]
    exact circ_cv ht (F := fun v => h (n+1) v + h (n+3) v) ((hh (n+1) (by omega)).add (hh (n+3) (by omega))) x

include hΔ in
theorem circ_sol (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    LineSol (Real.arcosh Δ) (4 * π * b * Real.sinh (Real.arcosh Δ)) (lift (sCirc (Real.arcosh Δ)))
      (fun n => lift (l (n+1))) (fun n => lift (T (n+1))) := by
  have ht := Real.arcosh_pos hΔ
  have el : ∀ j, 1 ≤ j → l j = (circleModel Δ hΔ).l z b j := fun j hj =>
    funext fun x => ((circleModel Δ hΔ).solution_eq hl hT hj x).1
  have eT : ∀ j, 1 ≤ j → T j = (circleModel Δ hΔ).T z b j := fun j hj =>
    funext fun x => ((circleModel Δ hΔ).solution_eq hl hT hj x).2
  have cl : ∀ j, 1 ≤ j → Continuous (l j) := fun j hj => by rw [el j hj]; exact (circleModel Δ hΔ).l_cont z b j
  have cT : ∀ j, 1 ≤ j → Continuous (T j) := fun j hj => by rw [eT j hj]; exact (circleModel Δ hΔ).T_cont z b j
  have K1 := KOp_rows_circ ht (h := fun i y => Real.log (1 + Real.exp (l i y))) fun j hj => continuous_soft.comp (cl j hj)
  have K2 := KOp_rows_circ ht (h := fun i y => fill (l i y) * T i y) fun j hj => (continuous_fill.comp (cl j hj)).mul (cT j hj)
  refine ⟨fun n => lift_bm (cl _ (by omega)), fun n => lift_bm (cT _ (by omega)), fun n x => ?_, fun n x => ?_,
    fun x => ?_, fun x => ?_, fun n x => ?_, fun n x => ?_⟩
  · change l (n+1) ((-x : ℝ) : Circ) = l (n+1) (x : Circ)
    rw [el _ (by omega), AddCircle.coe_neg]; exact (circleModel Δ hΔ).l_even z b _ _
  · change T (n+1) ((-x : ℝ) : Circ) = T (n+1) (x : Circ)
    rw [eT _ (by omega), AddCircle.coe_neg]; exact (circleModel Δ hΔ).T_even z b _ _
  · have h := hl.eq 1 le_rfl (x : Circ)
    rw [K1.1] at h
    exact h
  · have h := hT.eq 1 le_rfl (x : Circ)
    rw [K2.1] at h
    exact h
  · have h := hl.eq (n+2) (by omega) (x : Circ)
    rw [K1.2, show src (sCirc (Real.arcosh Δ)) (n+2) (x : Circ) = 0 from ite_eq_right (by omega), mul_zero, zero_add] at h
    exact h
  · have h := hT.eq (n+2) (by omega) (x : Circ)
    rw [K2.2, show src (sCirc (Real.arcosh Δ)) (n+2) (x : Circ) = 0 from ite_eq_right (by omega), zero_add] at h
    exact h

include hΔ in
/-- Δ > 1: the points of proportionality of two rows are isolated. -/
theorem isolated_easyAxis (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j ≠ k) (c x₀ : ℝ) : ¬ ∃ᶠ x : ℝ in 𝓝[≠] x₀, T j (x : Circ) = c * T k (x : Circ) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨E, hE, hs⟩ := src_circ (Real.arcosh_pos hΔ)
  refine (circ_sol hΔ hl hT).not_prop (Real.arcosh_pos hΔ) hE hs (fun n x => ?_) (by omega : n ≠ m) c x₀
  change 0 < T (n+1) (x : Circ)
  rw [((circleModel Δ hΔ).solution_eq hl hT (by omega) _).2]; exact (circleModel Δ hΔ).T_pos z b n _

include hΔ in
/-- **Lemma 6.4 (lem:different) for Δ > 1**: on every open interval of the circle the total densities T_j, T_k of
two distinct rows are linearly independent, for all real b and z. -/
theorem lemma_6_4_easyAxis (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j ≠ k) {u v : ℝ} (huv : u < v) {p q : ℝ}
    (h : ∀ x ∈ Ioo u v, p * T j (x : Circ) + q * T k (x : Circ) = 0) : p = 0 ∧ q = 0 := by
  refine indep_of_isolated (F := fun x : ℝ => T j (x : Circ)) (G := fun x : ℝ => T k (x : Circ)) (fun x => ?_)
    (isolated_easyAxis hΔ hl hT hj hk hjk) huv h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  change 0 < T (m+1) (x : Circ)
  rw [((circleModel Δ hΔ).solution_eq hl hT hk _).2]; exact (circleModel Δ hΔ).T_pos z b m _

include hΔ in
/-- The ratio T_j/T_k of two distinct rows takes each value finitely often on the circle. -/
theorem ratio_finite_easyAxis (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k)
    (hjk : j ≠ k) (c : ℝ) : {x : Circ | T j x = c * T k x}.Finite := by
  have h := (finite_of_isolated (isolated_easyAxis hΔ hl hT hj hk hjk c) 0 (2 * π)).image (fun x : ℝ => (x : Circ))
  refine h.subset fun x hx => ?_
  have hp : (0:ℝ) < 2 * π := by have := Real.pi_pos; positivity
  haveI : Fact ((0:ℝ) < 2 * π) := ⟨hp⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y ∈ Ico (0:ℝ) (0 + 2 * π) ∧ (y : Circ) = x :=
    ⟨(AddCircle.equivIco (2 * π) 0 x : ℝ), (AddCircle.equivIco (2 * π) 0 x).2, AddCircle.coe_equivIco⟩
  refine ⟨y, ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, ?_⟩, hy.2⟩
  change T j (y : Circ) = c * T k (y : Circ)
  rw [hy.2]; exact hx

end EasyAxis

#print axioms lemma_6_4_isotropic
#print axioms lemma_6_4_easyAxis
#print axioms ratio_finite_isotropic
#print axioms ratio_finite_easyAxis

end XXZ.AnnalsGibbs.TBA.Smooth
