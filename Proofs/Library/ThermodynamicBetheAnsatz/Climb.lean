import AnnalsGibbs.ClaudeTBACross

/-!
Continuation of a solution of the half-infinite equations along the imaginary axis.  Put Y_j = exp l_j.
The equations give, for w near the axis,
  Y_j(w+it) Y_j(w-it) = (1 + Y_{j-1}(w)) (1 + Y_{j+1}(w)),
  T_j(w+it) + T_j(w-it) = H_{j-1}(w) + H_{j+1}(w),   H = Y T / (1+Y).
On the axis all Y_j are positive, so Y_j and T_j extend step by step to the heights |Im w| < jt.  At the
height jt the product Y_j T_j is unbounded along the horizontal line while Y_j stays bounded: this holds
for j = 1 because of the driving term, and it passes from row j to row j+1.  For k > j the function T_k is
holomorphic at ijt.  Hence T_j and T_k are not proportional.  Row j is written with the index n = j - 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric Complex
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Smooth

/-- The functions Y_j = exp l_j and T_j near the closed strip |Im w| ≤ t, with the relations at its edges and
the behaviour of the first row at the point it. -/
structure Climb (t : ℝ) (Y T : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) : Prop where
  ht : 0 < t
  eps : ∀ n, 0 < ε n ∧ ε n < t
  ne : ∀ n w, Y n w ≠ 0
  ne1 : ∀ n (v : ℂ), |v.im| < ε n → 1 + Y n v ≠ 0 ∧ 1 + Y (n+2) v ≠ 0
  an0 : ∀ w : ℂ, |w.im| < t → AnalyticAt ℂ (Y 0) w ∧ AnalyticAt ℂ (T 0) w
  an : ∀ n (w : ℂ), |w.im| < t + ε n → AnalyticAt ℂ (Y (n+1)) w ∧ AnalyticAt ℂ (T (n+1)) w
  pos0 : ∀ y : ℝ, |y| < t → ∃ r : ℝ, 0 < r ∧ Y 0 (y * I) = r
  pos : ∀ n (y : ℝ), |y| < t + ε n → ∃ r : ℝ, 0 < r ∧ Y (n+1) (y * I) = r
  yrel : ∀ n (v : ℂ), |v.im| < ε n → Y (n+1) (v + t * I) * Y (n+1) (v - t * I) = (1 + Y n v) * (1 + Y (n+2) v)
  trel : ∀ n (v : ℂ), |v.im| < ε n → T (n+1) (v + t * I) + T (n+1) (v - t * I) =
    T n v * Y n v / (1 + Y n v) + T (n+2) v * Y (n+2) v / (1 + Y (n+2) v)
  punct : ∀ᶠ w in 𝓝[≠] ((t:ℂ) * I), AnalyticAt ℂ (Y 0) w ∧ AnalyticAt ℂ (T 0) w
  top : ∃ M, ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Y 0 (x + t * I)‖ ≤ M
  inf : Tendsto (fun x : ℝ => ‖Y 0 (x + t * I) * T 0 (x + t * I)‖) (𝓝[>] 0) atTop

/-- Y continued upwards, m steps. -/
def Yu (t : ℝ) (Y : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) : ℕ → ℕ → ℂ → ℂ
  | 0, n, w => Y n w
  | _+1, 0, w => Y 0 w
  | m+1, n+1, w => if w.im < t + ε n / 2 then Y (n+1) w else
      (1 + Yu t Y ε m n (w - t * I)) * (1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I)

/-- T continued upwards, m steps. -/
def Tu (t : ℝ) (Y T : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) : ℕ → ℕ → ℂ → ℂ
  | 0, n, w => T n w
  | _+1, 0, w => T 0 w
  | m+1, n+1, w => if w.im < t + ε n / 2 then T (n+1) w else
      Tu t Y T ε m n (w - t * I) * Yu t Y ε m n (w - t * I) / (1 + Yu t Y ε m n (w - t * I)) +
      Tu t Y T ε m (n+2) (w - t * I) * Yu t Y ε m (n+2) (w - t * I) / (1 + Yu t Y ε m (n+2) (w - t * I)) -
      Tu t Y T ε m (n+1) (w - 2 * t * I)

/-- The product Y T continued upwards, m steps; it has no poles at the zeros of 1 + Y. -/
def Gu (t : ℝ) (Y T : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) : ℕ → ℕ → ℂ → ℂ
  | 0, n, w => Y n w * T n w
  | _+1, 0, w => Y 0 w * T 0 w
  | m+1, n+1, w => if w.im < t + ε n / 2 then Y (n+1) w * T (n+1) w else
      (1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I) * Gu t Y T ε m n (w - t * I) +
      Yu t Y ε (m+1) (n+1) w * (Tu t Y T ε m (n+2) (w - t * I) * Yu t Y ε m (n+2) (w - t * I) /
        (1 + Yu t Y ε m (n+2) (w - t * I)) - Tu t Y T ε m (n+1) (w - 2 * t * I))

theorem analytic_shift {f : ℂ → ℂ} {w c : ℂ} (h : AnalyticAt ℂ f (w - c)) : AnalyticAt ℂ (fun w => f (w - c)) w :=
  AnalyticAt.comp (g := f) (f := fun w : ℂ => w - c) h (analyticAt_id.sub analyticAt_const)

theorem eventually_shift {P : ℂ → Prop} {w c : ℂ} (h : ∀ᶠ v in 𝓝 (w - c), P v) : ∀ᶠ v in 𝓝 w, P (v - c) :=
  ((continuous_id.sub continuous_const).tendsto w).eventually h

theorem eventually_shift_ne {P : ℂ → Prop} {w c : ℂ} (h : ∀ᶠ v in 𝓝[≠] (w - c), P v) : ∀ᶠ v in 𝓝[≠] w, P (v - c) := by
  have hT : Tendsto (fun v : ℂ => v - c) (𝓝[≠] w) (𝓝[≠] (w - c)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.sub continuous_const).tendsto w).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv h
    exact hv (sub_left_injective h)
  exact hT.eventually h

/-- If q → L ≠ 0, |g| → ∞ and s is bounded, then |q g + s| → ∞. -/
theorem blow {F : Filter ℝ} {q g s : ℝ → ℂ} {L : ℂ} (hq : Tendsto q F (𝓝 L)) (hL : L ≠ 0)
    (hg : Tendsto (fun x => ‖g x‖) F atTop) (hs : ∃ M, ∀ᶠ x in F, ‖s x‖ ≤ M) :
    Tendsto (fun x => ‖q x * g x + s x‖) F atTop := by
  obtain ⟨M, hM⟩ := hs
  have h1 : Tendsto (fun x => ‖q x‖ * ‖g x‖ + -M) F atTop :=
    tendsto_atTop_add_const_right _ _ (hq.norm.pos_mul_atTop (norm_pos_iff.2 hL) hg)
  refine tendsto_atTop_mono' F ?_ h1
  filter_upwards [hM] with x hx
  have h2 := norm_sub_norm_le (q x * g x) (-(s x))
  rw [norm_neg, sub_neg_eq_add, norm_mul] at h2
  linarith

theorem alg {a b d A s : ℂ} (h : 1 + a ≠ 0) :
    (1 + b) / d * (a * A) + (1 + a) * (1 + b) / d * s = (1 + a) * (1 + b) / d * (A * a / (1 + a) + s) := by
  have e : (1 + a) * (1 + b) / d * (A * a / (1 + a)) = (1 + b) / d * (a * A) := by
    rw [show (1 + a) * (1 + b) / d * (A * a / (1 + a)) = (1 + b) / d * (a * A) * ((1 + a) / (1 + a)) by ring, div_self h,
      mul_one]
  rw [mul_add ((1 + a) * (1 + b) / d), e]

namespace Climb
variable {t : ℝ} {Y T : ℕ → ℂ → ℂ} {ε : ℕ → ℝ} (C : Climb t Y T ε)
include C

/-- Below the height t the continued functions are the given ones. -/
theorem low (m n : ℕ) {w : ℂ} (hw : w.im < t) : Yu t Y ε m n w = Y n w ∧ Tu t Y T ε m n w = T n w ∧
    Gu t Y T ε m n w = Y n w * T n w := by
  rcases m with - | m
  · exact ⟨rfl, rfl, rfl⟩
  rcases n with - | n
  · exact ⟨rfl, rfl, rfl⟩
  have h : w.im < t + ε n / 2 := by linarith [(C.eps n).1]
  exact ⟨ite_eq_left h, ite_eq_left h, ite_eq_left h⟩

/-- The two branches agree up to the height t + ε. -/
theorem base_eq (m n : ℕ) {w : ℂ} (hw : w.im < t + ε n) : Yu t Y ε (m+1) (n+1) w = Y (n+1) w ∧
    Tu t Y T ε (m+1) (n+1) w = T (n+1) w ∧ Gu t Y T ε (m+1) (n+1) w = Y (n+1) w * T (n+1) w := by
  by_cases h : w.im < t + ε n / 2
  · exact ⟨ite_eq_left h, ite_eq_left h, ite_eq_left h⟩
  have h0 := C.eps n
  have ht := C.ht
  obtain ⟨v, hv⟩ : ∃ v, v = w - t * I := ⟨_, rfl⟩
  have e1 : w = v + t * I := by rw [hv]; ring
  have e2 : w - 2 * t * I = v - t * I := by rw [hv]; ring
  have i1 : v.im = w.im - t := by rw [hv]; simp
  have i2 : (v - t * I).im = w.im - 2 * t := by rw [hv]; simp; ring
  have hve : |v.im| < ε n := abs_lt.2 ⟨by rw [i1]; linarith, by rw [i1]; linarith⟩
  have a := C.low m n (w := v) (by rw [i1]; linarith)
  have b := C.low m (n+2) (w := v) (by rw [i1]; linarith)
  have d := C.low m (n+1) (w := v - t * I) (by rw [i2]; linarith)
  have hd : Y (n+1) (v - t * I) ≠ 0 := C.ne _ _
  obtain ⟨n1, n2⟩ := C.ne1 n v hve
  have y1 : Yu t Y ε (m+1) (n+1) w = Y (n+1) w := by
    refine (ite_eq_right h).trans ?_
    rw [← hv, e2, a.1, b.1, d.1, div_eq_iff hd, e1]
    exact (C.yrel n v hve).symm
  have t1 : Tu t Y T ε (m+1) (n+1) w = T (n+1) w := by
    refine (ite_eq_right h).trans ?_
    rw [← hv, e2, a.1, b.1, a.2.1, b.2.1, d.2.1, ← C.trel n v hve, ← e1]
    ring
  refine ⟨y1, t1, (ite_eq_right h).trans ?_⟩
  rw [y1, ← hv, e2, b.1, d.1, b.2.1, d.2.1, a.2.2]
  have y2 := C.yrel n v hve
  have t2 := C.trel n v hve
  rw [← e1] at y2 t2
  have t3 : T (n+1) w = T n v * Y n v / (1 + Y n v) + T (n+2) v * Y (n+2) v / (1 + Y (n+2) v) - T (n+1) (v - t * I) := by
    rw [← t2]; ring
  have y3 : Y (n+1) w = (1 + Y n v) * (1 + Y (n+2) v) / Y (n+1) (v - t * I) := by rw [eq_div_iff hd, y2]
  have key : (1 + Y (n+2) v) / Y (n+1) (v - t * I) * (Y n v * T n v) = Y (n+1) w * (T n v * Y n v / (1 + Y n v)) := by
    rw [y3]; field_simp
  rw [key, t3]; ring

variable {m n : ℕ} {y : ℝ}

/-- Holomorphy of the continued functions at iy, and positivity of Y there. -/
structure Reg (t : ℝ) (Y T : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) (m n : ℕ) (y : ℝ) : Prop where
  anY : AnalyticAt ℂ (Yu t Y ε m n) (y * I)
  anT : AnalyticAt ℂ (Tu t Y T ε m n) (y * I)
  pos : ∃ r : ℝ, 0 < r ∧ Yu t Y ε m n (y * I) = r
  g : ∀ᶠ w in 𝓝 (y * I : ℂ), Gu t Y T ε m n w = Yu t Y ε m n w * Tu t Y T ε m n w

omit C in
theorem Reg.ne (h : Reg t Y T ε m n y) : Yu t Y ε m n (y * I) ≠ 0 := by
  obtain ⟨r, h1, h2⟩ := h.pos
  rw [h2]; exact_mod_cast h1.ne'

omit C in
theorem Reg.ne1 (h : Reg t Y T ε m n y) : 1 + Yu t Y ε m n (y * I) ≠ 0 := by
  obtain ⟨r, h1, h2⟩ := h.pos
  rw [h2]; exact_mod_cast (by positivity : (0:ℝ) < 1 + r).ne'

theorem reg_of_base (h : ∀ᶠ w in 𝓝 (y * I : ℂ), Yu t Y ε m n w = Y n w ∧ Tu t Y T ε m n w = T n w ∧
      Gu t Y T ε m n w = Y n w * T n w)
    (h1 : AnalyticAt ℂ (Y n) (y * I) ∧ AnalyticAt ℂ (T n) (y * I)) (h2 : ∃ r : ℝ, 0 < r ∧ Y n (y * I) = r) :
    Reg t Y T ε m n y := by
  have e1 : Yu t Y ε m n =ᶠ[𝓝 (y * I : ℂ)] Y n := h.mono fun w hw => hw.1
  have e2 : Tu t Y T ε m n =ᶠ[𝓝 (y * I : ℂ)] T n := h.mono fun w hw => hw.2.1
  refine ⟨h1.1.congr e1.symm, h1.2.congr e2.symm, ?_, h.mono fun w hw => by rw [hw.1, hw.2.1, hw.2.2]⟩
  rw [e1.self_of_nhds]; exact h2

/-- **Continuation along the axis**: row j is holomorphic near iy for -t < y < jt. -/
theorem reg : ∀ (m n : ℕ) (y : ℝ), -t < y → y < (n+1) * t → y < (m+1) * t → Reg t Y T ε m n y := by
  have ht := C.ht
  have him : ∀ y : ℝ, ((y:ℂ) * I).im = y := fun y => by simp
  have hlow : ∀ (m n : ℕ) (y : ℝ), -t < y → y < t → Reg t Y T ε m n y := by
    intro m n y h1 h2
    have hy : |y| < t := abs_lt.2 ⟨h1, h2⟩
    refine C.reg_of_base ?_ ?_ ?_
    · have : ∀ᶠ w : ℂ in 𝓝 (y * I : ℂ), w.im < t :=
        (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by rw [mem_ofPred_eq, him]; exact h2)
      exact this.mono fun w hw => C.low m n hw
    · rcases n with - | n
      · exact C.an0 _ (by rwa [him])
      · exact C.an n _ (by rw [him]; linarith [(C.eps n).1])
    · rcases n with - | n
      · exact C.pos0 y hy
      · exact C.pos n y (by linarith [(C.eps n).1])
  intro m
  induction m with
  | zero => intro n y h1 _ h3; exact hlow 0 n y h1 (by simpa using h3)
  | succ m ih =>
    intro n y h1 h2 h3
    rcases n with - | n
    · exact hlow (m+1) 0 y h1 (by simpa using h2)
    have h0 := C.eps n
    push_cast at h2 h3
    by_cases hy : y < t + ε n
    · refine C.reg_of_base ?_ (C.an n _ ?_) (C.pos n y ?_)
      · have : ∀ᶠ w : ℂ in 𝓝 (y * I : ℂ), w.im < t + ε n :=
          (isOpen_lt Complex.continuous_im continuous_const).mem_nhds (by rw [mem_ofPred_eq, him]; exact hy)
        exact this.mono fun w hw => C.base_eq m n hw
      · rw [him]; exact abs_lt.2 ⟨by linarith, hy⟩
      · exact abs_lt.2 ⟨by linarith, hy⟩
    rw [not_lt] at hy
    have a := ih n (y - t) (by linarith) (by linarith) (by linarith)
    have b := ih (n+2) (y - t) (by linarith) (by push_cast; linarith) (by linarith)
    have d := ih (n+1) (y - 2 * t) (by linarith) (by push_cast; linarith) (by linarith)
    have e1 : (y * I - t * I : ℂ) = ((y - t : ℝ) : ℂ) * I := by push_cast; ring
    have e2 : (y * I - 2 * t * I : ℂ) = ((y - 2 * t : ℝ) : ℂ) * I := by push_cast; ring
    have hf : ∀ᶠ w : ℂ in 𝓝 (y * I : ℂ), ¬ w.im < t + ε n / 2 := by
      have : ∀ᶠ w : ℂ in 𝓝 (y * I : ℂ), t + ε n / 2 < w.im :=
        (isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by rw [mem_ofPred_eq, him]; linarith)
      exact this.mono fun w hw => not_lt.2 hw.le
    have fY : Yu t Y ε (m+1) (n+1) =ᶠ[𝓝 (y * I : ℂ)] fun w => (1 + Yu t Y ε m n (w - t * I)) *
        (1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I) := hf.mono fun w hw => ite_eq_right hw
    have fT : Tu t Y T ε (m+1) (n+1) =ᶠ[𝓝 (y * I : ℂ)] fun w =>
        Tu t Y T ε m n (w - t * I) * Yu t Y ε m n (w - t * I) / (1 + Yu t Y ε m n (w - t * I)) +
        Tu t Y T ε m (n+2) (w - t * I) * Yu t Y ε m (n+2) (w - t * I) / (1 + Yu t Y ε m (n+2) (w - t * I)) -
        Tu t Y T ε m (n+1) (w - 2 * t * I) := hf.mono fun w hw => ite_eq_right hw
    have aY := analytic_shift (w := y * I) (c := t * I) (by rw [e1]; exact a.anY)
    have aT := analytic_shift (w := y * I) (c := t * I) (by rw [e1]; exact a.anT)
    have bY := analytic_shift (w := y * I) (c := t * I) (by rw [e1]; exact b.anY)
    have bT := analytic_shift (w := y * I) (c := t * I) (by rw [e1]; exact b.anT)
    have dY := analytic_shift (w := y * I) (c := 2 * t * I) (by rw [e2]; exact d.anY)
    have dT := analytic_shift (w := y * I) (c := 2 * t * I) (by rw [e2]; exact d.anT)
    have na : 1 + Yu t Y ε m n (y * I - t * I) ≠ 0 := by rw [e1]; exact a.ne1
    have nb : 1 + Yu t Y ε m (n+2) (y * I - t * I) ≠ 0 := by rw [e1]; exact b.ne1
    have nd : Yu t Y ε m (n+1) (y * I - 2 * t * I) ≠ 0 := by rw [e2]; exact d.ne
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact (((analyticAt_const.add aY).mul (analyticAt_const.add bY)).div dY nd).congr fY.symm
    · exact ((((aT.mul aY).div (analyticAt_const.add aY) na).add ((bT.mul bY).div (analyticAt_const.add bY) nb)).sub dT).congr
        fT.symm
    · obtain ⟨r1, p1, q1⟩ := a.pos
      obtain ⟨r2, p2, q2⟩ := b.pos
      obtain ⟨r3, p3, q3⟩ := d.pos
      refine ⟨(1 + r1) * (1 + r2) / r3, by positivity, ?_⟩
      rw [fY.self_of_nhds]
      simp only [e1, e2, q1, q2, q3]
      push_cast; ring
    · have g1 := eventually_shift (w := y * I) (c := t * I) (by rw [e1]; exact a.g)
      have g2 := (analyticAt_const.add aY : AnalyticAt ℂ (fun w => 1 + Yu t Y ε m n (w - t * I)) _).continuousAt.eventually_ne na
      have g3 := dY.continuousAt.eventually_ne nd
      filter_upwards [hf, fY, fT, g1, g2, g3] with w hw hY hT h4 h5 h6
      refine (ite_eq_right hw).trans ?_
      rw [h4, hT, hY, add_sub_assoc]
      exact alg h5

omit C in
/-- Above the height t + ε/2 the continued functions are given by the relations. -/
theorem branch (m n : ℕ) {w : ℂ} (hw : t + ε n / 2 < w.im) :
    (Yu t Y ε (m+1) (n+1) =ᶠ[𝓝 w] fun w => (1 + Yu t Y ε m n (w - t * I)) *
      ((1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I))) ∧
    (Gu t Y T ε (m+1) (n+1) =ᶠ[𝓝 w] fun w =>
      (1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I) * Gu t Y T ε m n (w - t * I) +
      Yu t Y ε (m+1) (n+1) w * (Tu t Y T ε m (n+2) (w - t * I) * Yu t Y ε m (n+2) (w - t * I) /
        (1 + Yu t Y ε m (n+2) (w - t * I)) - Tu t Y T ε m (n+1) (w - 2 * t * I))) := by
  have hf : ∀ᶠ w : ℂ in 𝓝 w, ¬ w.im < t + ε n / 2 := by
    have : ∀ᶠ w : ℂ in 𝓝 w, t + ε n / 2 < w.im :=
      (isOpen_lt continuous_const Complex.continuous_im).mem_nhds hw
    exact this.mono fun w hw => not_lt.2 hw.le
  refine ⟨hf.mono fun w hw => ?_, hf.mono fun w hw => ite_eq_right hw⟩
  exact (ite_eq_right hw).trans (mul_div_assoc _ _ _)

/-- Behaviour at the height (n+1)t: holomorphic around the point, Y bounded and Y T unbounded on the right. -/
structure Top (t : ℝ) (Y T : ℕ → ℂ → ℂ) (ε : ℕ → ℝ) (m n : ℕ) (y : ℝ) : Prop where
  punct : ∀ᶠ w in 𝓝[≠] ((y:ℂ) * I), AnalyticAt ℂ (Yu t Y ε m n) w ∧ AnalyticAt ℂ (Gu t Y T ε m n) w
  top : ∃ M, ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Yu t Y ε m n (x + y * I)‖ ≤ M
  inf : Tendsto (fun x : ℝ => ‖Gu t Y T ε m n (x + y * I)‖) (𝓝[>] 0) atTop

/-- **The singularity climbs with the rows.** -/
theorem top_row : ∀ (m n : ℕ), n < m → Top t Y T ε m n ((n+1) * t) := by
  have ht := C.ht
  intro m
  induction m with
  | zero => intro n h; exact absurd h (Nat.not_lt_zero n)
  | succ m ih =>
    intro n hn
    rcases n with - | n
    · rw [show ((0:ℕ):ℝ) + 1 = 1 by norm_num, one_mul]
      exact ⟨C.punct.mono fun w hw => ⟨hw.1, hw.1.mul hw.2⟩, C.top, C.inf⟩
    have hnm : n < m := by omega
    have hnm' : (n:ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have h0 := C.eps n
    have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
    have a := ih n hnm
    have b := C.reg m (n+2) ((n+1) * t) (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
    have d := C.reg m (n+1) (n * t) (by nlinarith) (by push_cast; nlinarith) (by nlinarith)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ((n+1:ℕ):ℝ) * t + t := ⟨_, rfl⟩
    have hy1 : (((n+1:ℕ):ℝ) + 1) * t = y := by rw [hy]; ring
    have hy2 : t + ε n / 2 < y := by rw [hy]; push_cast; nlinarith
    rw [hy1]
    have e1 : ∀ x : ℂ, x + (y:ℂ) * I - t * I = x + (((n+1) * t : ℝ) : ℂ) * I := fun x => by rw [hy]; push_cast; ring
    have e2 : ∀ x : ℂ, x + (y:ℂ) * I - 2 * t * I = x + ((n * t : ℝ) : ℂ) * I := fun x => by rw [hy]; push_cast; ring
    have e1' : (y:ℂ) * I - t * I = (((n+1) * t : ℝ) : ℂ) * I := by have := e1 0; rwa [zero_add, zero_add] at this
    have e2' : (y:ℂ) * I - 2 * t * I = ((n * t : ℝ) : ℂ) * I := by have := e2 0; rwa [zero_add, zero_add] at this
    have bY := analytic_shift (w := y * I) (c := t * I) (by rw [e1']; exact b.anY)
    have bT := analytic_shift (w := y * I) (c := t * I) (by rw [e1']; exact b.anT)
    have dY := analytic_shift (w := y * I) (c := 2 * t * I) (by rw [e2']; exact d.anY)
    have dT := analytic_shift (w := y * I) (c := 2 * t * I) (by rw [e2']; exact d.anT)
    have nb : 1 + Yu t Y ε m (n+2) (y * I - t * I) ≠ 0 := by rw [e1']; exact b.ne1
    have nd : Yu t Y ε m (n+1) (y * I - 2 * t * I) ≠ 0 := by rw [e2']; exact d.ne
    obtain ⟨Q, hQ⟩ : ∃ Q : ℂ → ℂ, Q = fun w => (1 + Yu t Y ε m (n+2) (w - t * I)) / Yu t Y ε m (n+1) (w - 2 * t * I) :=
      ⟨_, rfl⟩
    obtain ⟨P, hP⟩ : ∃ P : ℂ → ℂ, P = fun w => Tu t Y T ε m (n+2) (w - t * I) * Yu t Y ε m (n+2) (w - t * I) /
        (1 + Yu t Y ε m (n+2) (w - t * I)) - Tu t Y T ε m (n+1) (w - 2 * t * I) := ⟨_, rfl⟩
    have aQ : AnalyticAt ℂ Q (y * I) := by rw [hQ]; exact (analyticAt_const.add bY).div dY nd
    have aP : AnalyticAt ℂ P (y * I) := by
      rw [hP]; exact ((bT.mul bY).div (analyticAt_const.add bY) nb).sub dT
    have nQ : Q (y * I) ≠ 0 := by rw [hQ]; exact div_ne_zero nb nd
    have him : ((y:ℂ) * I).im = y := by simp
    have hbr : ∀ w : ℂ, t + ε n / 2 < w.im →
        (Yu t Y ε (m+1) (n+1) =ᶠ[𝓝 w] fun w => (1 + Yu t Y ε m n (w - t * I)) * Q w) ∧
        (Gu t Y T ε (m+1) (n+1) =ᶠ[𝓝 w] fun w => Q w * Gu t Y T ε m n (w - t * I) + Yu t Y ε (m+1) (n+1) w * P w) := by
      intro w hw; rw [hQ, hP]; exact branch m n hw
    have hpath : Tendsto (fun x : ℝ => (x:ℂ) + y * I) (𝓝[>] 0) (𝓝 (y * I)) := by
      have c : Continuous fun x : ℝ => (x:ℂ) + y * I := by fun_prop
      have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using this
    have hin : ∀ᶠ x : ℝ in 𝓝[>] 0, t + ε n / 2 < ((x:ℂ) + y * I).im := Eventually.of_forall fun x => by
      have : ((x:ℂ) + y * I).im = y := by simp
      rw [this]; exact hy2
    have qT := aQ.continuousAt.tendsto.comp hpath
    have pT := aP.continuousAt.tendsto.comp hpath
    have qB : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Q (x + y * I)‖ ≤ ‖Q (y * I)‖ + 1 :=
      (qT.norm.eventually_lt_const (lt_add_one _)).mono fun x hx => le_of_lt hx
    have pB : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖P (x + y * I)‖ ≤ ‖P (y * I)‖ + 1 :=
      (pT.norm.eventually_lt_const (lt_add_one _)).mono fun x hx => le_of_lt hx
    obtain ⟨M, hM⟩ := a.top
    have yB : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Yu t Y ε (m+1) (n+1) (x + y * I)‖ ≤ (1 + M) * (‖Q (y * I)‖ + 1) := by
      filter_upwards [hin, hM, qB] with x h1 h2 h3
      rw [(hbr _ h1).1.self_of_nhds]
      beta_reduce
      rw [e1, norm_mul]
      have h4 : ‖1 + Yu t Y ε m n (x + (((n+1) * t : ℝ) : ℂ) * I)‖ ≤ 1 + M :=
        (norm_add_le _ _).trans (by rw [norm_one]; linarith)
      exact mul_le_mul h4 h3 (norm_nonneg _) ((norm_nonneg _).trans h4)
    refine ⟨?_, ⟨_, yB⟩, ?_⟩
    · have h1 : ∀ᶠ w : ℂ in 𝓝[≠] (y * I : ℂ), t + ε n / 2 < w.im := nhdsWithin_le_nhds
        ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by rw [mem_ofPred_eq, him]; exact hy2))
      have h2 := eventually_shift_ne (w := y * I) (c := t * I) (by rw [e1']; exact a.punct)
      have h3 : ∀ᶠ w in 𝓝[≠] (y * I : ℂ), AnalyticAt ℂ Q w := nhdsWithin_le_nhds aQ.eventually_analyticAt
      have h4 : ∀ᶠ w in 𝓝[≠] (y * I : ℂ), AnalyticAt ℂ P w := nhdsWithin_le_nhds aP.eventually_analyticAt
      filter_upwards [h1, h2, h3, h4] with w k1 k2 k3 k4
      have r1 : AnalyticAt ℂ (Yu t Y ε (m+1) (n+1)) w :=
        ((analyticAt_const.add (analytic_shift k2.1)).mul k3).congr (hbr w k1).1.symm
      exact ⟨r1, ((k3.mul (analytic_shift k2.2)).add (r1.mul k4)).congr (hbr w k1).2.symm⟩
    · refine (blow (g := fun x : ℝ => Gu t Y T ε m n (x + (((n+1) * t : ℝ) : ℂ) * I))
        (s := fun x : ℝ => Yu t Y ε (m+1) (n+1) (x + y * I) * P (x + y * I)) qT nQ a.inf
        ⟨(1 + M) * (‖Q (y * I)‖ + 1) * (‖P (y * I)‖ + 1), ?_⟩).congr' ?_
      · filter_upwards [yB, pB] with x h1 h2
        rw [norm_mul]
        exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
      · filter_upwards [hin] with x h1
        rw [(hbr _ h1).2.self_of_nhds]
        beta_reduce
        rw [e1]
        rfl

/-- **Different rows are not proportional**: the real points where T_n = c T_{n'} do not accumulate. -/
theorem not_prop {n n' : ℕ} (hn : n < n') (c : ℂ) {x₀ : ℝ} (hc : ∃ᶠ x : ℝ in 𝓝[≠] x₀, T n x = c * T n' x) : False := by
  have ht := C.ht
  have an : ∀ (k : ℕ) (w : ℂ), |w.im| < t → AnalyticAt ℂ (T k) w := fun k w hw => by
    rcases k with - | k
    · exact (C.an0 w hw).2
    · exact (C.an k w (by linarith [(C.eps k).1])).2
  have hs : ∀ w : ℂ, |w.im| < t → T n w = c * T n' w := fun w hw => by
    have h := strip_zero (r := t) (G := fun w => T n w - c * T n' w) (fun v hv =>
      ((an n v hv).sub (analyticAt_const.mul (an n' v hv))).differentiableAt) (hc.mono fun x hx => by
        change T n x - c * T n' x = 0; rw [hx, sub_self]) hw
    exact sub_eq_zero.1 h
  obtain ⟨m, hm⟩ : ∃ m, m = n + 1 := ⟨_, rfl⟩
  have hm' : (m:ℝ) = n + 1 := by rw [hm]; push_cast; ring
  have hn0 : (0:ℝ) ≤ n := n.cast_nonneg
  have hn1 : (n:ℝ) + 1 ≤ n' := by exact_mod_cast hn
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (n+1) * t := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  have rn : ∀ v, -t < v → v < y → Reg t Y T ε m n v := fun v h1 h2 => by
    rw [hy] at h2
    exact C.reg m n v h1 h2 (by rw [hm']; nlinarith)
  have rk : ∀ v, -t < v → v ≤ y → Reg t Y T ε m n' v := fun v h1 h2 => by
    rw [hy] at h2
    exact C.reg m n' v h1 (by nlinarith) (by rw [hm']; nlinarith)
  have tp : Top t Y T ε m n y := by rw [hy]; exact C.top_row m n (by omega)
  have hk := (rk y (by linarith) le_rfl).anT
  obtain ⟨F, hF⟩ : ∃ F : ℂ → ℂ, F = fun w => c * (Yu t Y ε m n w * Tu t Y T ε m n' w) := ⟨_, rfl⟩
  have hP : ∀ᶠ w in 𝓝[≠] ((y:ℂ) * I), AnalyticAt ℂ (Gu t Y T ε m n) w ∧ AnalyticAt ℂ F w := by
    have h1 : ∀ᶠ w in 𝓝[≠] ((y:ℂ) * I), AnalyticAt ℂ (Tu t Y T ε m n') w := nhdsWithin_le_nhds hk.eventually_analyticAt
    filter_upwards [tp.punct, h1] with w k1 k2
    exact ⟨k1.2, by rw [hF]; exact analyticAt_const.mul (k1.1.mul k2)⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhdsWithin_iff.1 hP
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (ρ/2) y := ⟨_, rfl⟩
  have d0 : 0 < δ := by rw [hδ]; exact lt_min (half_pos hρ) hy0
  have d1 : 2 * δ ≤ ρ := by rw [hδ]; linarith [min_le_left (ρ/2) y]
  have d2 : δ ≤ y := by rw [hδ]; exact min_le_right _ _
  obtain ⟨S, hS⟩ : ∃ S : Set ℂ, S = {w : ℂ | w.re = 0 ∧ 0 ≤ w.im ∧ w.im < y} := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Set ℂ, R = {w : ℂ | 0 ≤ w.re ∧ w.re < δ ∧ y - δ < w.im ∧ w.im ≤ y ∧ 0 < w.re + (y - w.im)} := ⟨_, rfl⟩
  have cS : Convex ℝ S := by
    rw [hS]
    intro u hu v hv p q hp hq hpq
    simp only [mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at *
    refine ⟨by rw [hu.1, hv.1]; ring, by nlinarith [mul_nonneg hp hu.2.1, mul_nonneg hq hv.2.1], ?_⟩
    rcases hp.eq_or_lt with h | h
    · rw [← h] at hpq ⊢; have : q = 1 := by linarith
      rw [this]; linarith [hv.2.2]
    · nlinarith [mul_lt_mul_of_pos_left hu.2.2 h, mul_le_mul_of_nonneg_left hv.2.2.le hq]
  have cR : Convex ℝ R := by
    rw [hR]
    intro u hu v hv p q hp hq hpq
    simp only [mem_ofPred_eq, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at *
    have hq' : q = 1 - p := by linarith
    rcases hp.eq_or_lt with h | h
    · have h1 : q = 1 := by linarith
      rw [← h, h1]
      simp only [zero_mul, one_mul, zero_add]
      exact hv
    · refine ⟨by nlinarith [mul_nonneg hp hu.1, mul_nonneg hq hv.1],
        by nlinarith [mul_lt_mul_of_pos_left hu.2.1 h, mul_le_mul_of_nonneg_left hv.2.1.le hq],
        by nlinarith [mul_lt_mul_of_pos_left hu.2.2.1 h, mul_le_mul_of_nonneg_left hv.2.2.1.le hq],
        by nlinarith [mul_le_mul_of_nonneg_left hu.2.2.2.1 hp, mul_le_mul_of_nonneg_left hv.2.2.2.1 hq],
        by nlinarith [mul_lt_mul_of_pos_left hu.2.2.2.2 h, mul_le_mul_of_nonneg_left hv.2.2.2.2.le hq]⟩
  have pU : IsPreconnected (S ∪ R) := by
    refine IsPreconnected.union (((y - δ/2 : ℝ):ℂ) * I) ?_ ?_ cS.isPreconnected cR.isPreconnected
    · rw [hS]; refine ⟨by simp, ?_, ?_⟩ <;> simp <;> linarith
    · rw [hR]; refine ⟨by simp, ?_, ?_, ?_, ?_⟩ <;> simp <;> linarith
  have eS : ∀ w ∈ S, w = ((w.im : ℝ) : ℂ) * I := fun w hw => by
    rw [hS] at hw
    apply Complex.ext
    · simp [hw.1]
    · simp
  have aS : ∀ w ∈ S, AnalyticAt ℂ (Gu t Y T ε m n) w ∧ AnalyticAt ℂ F w := fun w hw => by
    have h := hw
    rw [hS] at h
    have r1 := rn w.im (by linarith [h.2.1]) h.2.2
    have r2 := rk w.im (by linarith [h.2.1]) h.2.2.le
    rw [eS w hw]
    exact ⟨(r1.anY.mul r1.anT).congr (r1.g.mono fun v hv => hv.symm), by rw [hF]; exact analyticAt_const.mul (r1.anY.mul r2.anT)⟩
  have aR : ∀ w ∈ R, AnalyticAt ℂ (Gu t Y T ε m n) w ∧ AnalyticAt ℂ F w := fun w hw => by
    rw [hR] at hw
    obtain ⟨h1, h2, h3, h4, h5⟩ := hw
    refine hball ⟨?_, fun h => ?_⟩
    · rw [mem_ball_iff_norm]
      have e1 : (w - y * I).re = w.re := by simp
      have e2 : (w - y * I).im = w.im - y := by simp
      have := Complex.norm_le_abs_re_add_abs_im (w - y * I)
      rw [e1, e2, abs_of_nonneg h1, abs_of_nonpos (by linarith)] at this
      linarith
    · have h' : w = y * I := h
      rw [h'] at h5; simp at h5
  have hE := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (f := Gu t Y T ε m n) (g := F) (U := S ∪ R) (z₀ := 0)
    (fun w hw => hw.elim (fun h => (aS w h).1) fun h => (aR w h).1)
    (fun w hw => hw.elim (fun h => (aS w h).2) fun h => (aR w h).2) pU
    (Or.inl (by rw [hS]; exact ⟨by simp, by simp, by simpa using hy0⟩)) (by
      have h0 : ∀ᶠ w : ℂ in 𝓝 0, |w.im| < t :=
        (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using ht)
      filter_upwards [h0] with w hw
      have hw' := (abs_lt.1 hw).2
      rw [(C.low m n hw').2.2, hF]
      change _ = c * (Yu t Y ε m n w * Tu t Y T ε m n' w)
      rw [(C.low m n hw').1, (C.low m n' hw').2.1, hs w hw]
      ring)
  obtain ⟨M, hM⟩ := tp.top
  have hpath : Tendsto (fun x : ℝ => (x:ℂ) + y * I) (𝓝[>] 0) (𝓝 (y * I)) := by
    have c : Continuous fun x : ℝ => (x:ℂ) + y * I := by fun_prop
    have := (c.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using this
  have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ‖Tu t Y T ε m n' (x + y * I)‖ ≤ ‖Tu t Y T ε m n' (y * I)‖ + 1 :=
    ((hk.continuousAt.tendsto.comp hpath).norm.eventually_lt_const (lt_add_one _)).mono fun x hx => le_of_lt hx
  have h2 : ∀ᶠ x : ℝ in 𝓝[>] 0, x ∈ Ioo 0 δ := Ioo_mem_nhdsGT d0
  have h3 := tp.inf.eventually_gt_atTop (‖c‖ * (M * (‖Tu t Y T ε m n' (y * I)‖ + 1)))
  obtain ⟨x, k1, k2, k3, k4⟩ := (h1.and (h2.and (h3.and hM))).exists
  have h4 := hE (x := (x:ℂ) + y * I) (Or.inr (by
    rw [hR]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> first | exact k2.1.le | exact k2.2 | exact d0 | exact k2.1))
  rw [h4, hF] at k3
  change _ < ‖c * (Yu t Y ε m n (x + y * I) * Tu t Y T ε m n' (x + y * I))‖ at k3
  rw [norm_mul, norm_mul] at k3
  have h5 := mul_le_mul k4 k1 (norm_nonneg _) ((norm_nonneg _).trans k4)
  exact absurd k3 (not_lt.2 (mul_le_mul_of_nonneg_left h5 (norm_nonneg _)))

#print axioms not_prop

end Climb

end XXZ.AnnalsGibbs.TBA.Smooth
