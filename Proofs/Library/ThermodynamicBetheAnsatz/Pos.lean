import AnnalsGibbs.ClaudeTBAAna
import AnnalsGibbs.ClaudeTBAExc

/-!
The exponents gU, gV of -a_L, -a_R for the children of a strict segment, Δ < 1 (Section 5.1, 09_segments.tex): if they are
nonnegative in all rows up to R then they are positive in row R for almost every (x,t).

At a fixed x ≠ 0 they are analytic on 0 < t < πc_R, so it suffices that they do not vanish identically.  Of the two children
of a segment of length D_{r+1} one has the length D_r and one the length v_r.  The first function gS has gS(0) = 0 and
gS'(0) = 2πT_r(x) > 0.  The second function gC has gC(0) = gV_r(πc_r) and gV_r'(πc_r) - gC'(0) = 2πρ_r(x) > 0, which is (4.35)
at the point x.  If gC = 0 then gV_r(πc_r) = 0 and gV_r < 0 before πc_r, a contradiction to the sign in row r.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α : ℝ} {Λ : ℕ∞} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The strips of the functions I -/

theorem lt_of_succ {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : (r:ℕ∞) < Λ := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self r) h

theorem row_data (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : 0 < (row α r).c ∧ 0 ≤ (row α r).d ∧
    (row α r).A = (row α r).c + (row α r).d ∧ (row α r).A < 1 :=
  ⟨hL.c_pos h1 h2, sub_nonneg.2 ((hL.adm h1 h2).inv r le_rfl).c_le, by unfold Step.d; ring, hL.A_lt h1 h2⟩

theorem next_c_le (hL : IsLen α Λ) (r : ℕ) : (row α (r+1)).c ≤ (row α r).c ∧ (row α (r+1)).c ≤ (row α r).d := by
  rw [row_succ hL.le_half, Step.next_c]; exact ⟨min_le_left _ _, min_le_right _ _⟩

theorem decD (hL : IsLen α Λ) (hr : Reg Λ H) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) :
    Decay (π * (row α r).c) (XDh α H r) := by
  rw [XDh_eq hL hr h1 h2]
  exact XD_decay hL h1 h2 (hr.upto h2) (hr.ft r h1 h2)

theorem decUV (hL : IsLen α Λ) (hr : Reg Λ H) : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ →
    Decay (π * (row α r).c) (XUh α H r) ∧ Decay (π * (row α r).A) (XVh α H r)
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ _ => by
    have e1 : XUh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).1
    have e2 : XVh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).2
    rw [e1, e2]; exact ⟨Decay.zero _, Decay.zero _⟩
  | r+2 => fun _ h2 => by
    have h1 : 1 ≤ r + 1 := by omega
    have h3 := (lt_of_succ h2).le
    have hπ := Real.pi_pos
    have i2 := (decUV hL hr (r+1) h1 h3).2
    obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h3
    have hd := hL.d_pos (r+1) h1 (lt_of_succ h2)
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · obtain ⟨⟨-, -, r3, r4, -⟩, -, ⟨e1, e2⟩, -⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, e1, e2, r3, r4]
      exact ⟨i2.mono (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hπ.le), decD hL hr h1 h3⟩
    · obtain ⟨⟨-, -, r3, r4, -⟩, -, ⟨e1, e2⟩, -⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, e1, e2, r3, r4]
      exact ⟨decD hL hr h1 h3, i2.mono (by positivity) (mul_le_mul_of_nonneg_left (by linarith) hπ.le)⟩

/-! ### Analyticity of the exponents -/

theorem ana_sub {f : ℝ → ℝ} (a : ℝ) {s : ℝ} (h : AnalyticAt ℝ f (a - s)) : AnalyticAt ℝ (fun s => f (a - s)) s :=
  AnalyticAt.comp (g := f) (f := fun s => a - s) h (analyticAt_const.sub analyticAt_id)

theorem ana_gaD (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (hΛ : (r:ℕ∞) ≤ Λ) {s : ℝ} (h0 : 0 < s)
    (h2 : s < 2 * (π * (row α r).c)) : AnalyticAt ℝ (gaD α H r x) s := by
  obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 hΛ
  have hd' := mul_nonneg Real.pi_pos.le hd
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  obtain ⟨dU, dV⟩ := decUV hL hr r h1 hΛ
  have a1 := ana_sub (π * ((row α r).A + (row α r).c)) (Th_ana (den_pos hx (π * ((row α r).A + (row α r).c) - s)))
  have a2 := ana_sub (π * (row α r).c) (s := s) (Jf_ana dU x (abs_lt.2 ⟨by linarith, by linarith⟩))
  have a3 := ana_sub (π * (row α r).A) (s := s) (Jf_ana dV x (abs_lt.2 ⟨by linarith, by linarith⟩))
  exact a1.add (analyticAt_const.mul (a2.sub a3))

theorem ana_gaV (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → ∀ s : ℝ, 0 < s →
    s < π * (row α r).A → AnalyticAt ℝ (gaV α H r x) s
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ _ _ _ _ => analyticAt_const
  | r+2 => fun _ hΛ s h2 h3 => by
    have h1 : 1 ≤ r + 1 := by omega
    have h4 := (lt_of_succ hΛ).le
    have hπ := Real.pi_pos
    obtain ⟨hc, hd, hA, -⟩ := row_data hL h1 h4
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · obtain ⟨⟨-, -, r3, -, -⟩, -, -, ⟨-, e2⟩, -⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, r3] at h3
      rw [show r + 2 = r + 1 + 1 from rfl, e2]
      exact ana_gaD hL hr hx h1 h4 h2 (by linarith [mul_pos hπ hc])
    · obtain ⟨⟨-, -, r3, -, -⟩, -, -, ⟨-, e2⟩, -⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, r3] at h3
      rw [show r + 2 = r + 1 + 1 from rfl, e2]
      refine ana_gaV hL hr hx (r+1) h1 h4 s h2 (h3.trans ?_)
      exact mul_lt_mul_of_pos_left (by linarith) hπ

/-! ### The two new functions of row r+1 -/

section New
variable (α : ℝ) (H : ℕ → ℝ → ℝ)

/-- Minus the exponent for the child of length D_r of a segment of length D_{r+1}. -/
def gS (r : ℕ) (x t : ℝ) : ℝ := Th x (π * (row α r).A - t) - gaD α H r x (π * (row α r).c - t) -
  (row α r).σ * (JD α H (r+1) x t + JV α H r x (π * (row α r).d - t))

/-- Minus the exponent for the child of length v_r of a segment of length D_{r+1}. -/
def gC (r : ℕ) (x t : ℝ) : ℝ := Th x (π * (row α r).A - t) - gaV α H r x (π * (row α r).d - t) +
  (row α r).σ * (JD α H (r+1) x t + JD α H r x (π * (row α r).c - t))

end New

theorem next_sw_g {r : ℕ} (h1 : 1 ≤ r) (hs : (row α r).d < (row α r).c) :
    gU α H (r+1) = gC α H r ∧ gV α H (r+1) = gS α H r := by
  obtain ⟨⟨-, -, r3, r4, r5⟩, ⟨e1, e2⟩, -, ⟨e3, e4⟩, -⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
  have hA : (row α r).c + (row α r).d = (row α r).A := by unfold Step.d; ring
  constructor <;> funext x t
  · unfold gU gC; rw [e2, e3, r3, r4, r5, hA]; ring
  · unfold gV gS; rw [e1, e4, r3, r4, r5, hA]; ring

theorem next_not_g {r : ℕ} (h1 : 1 ≤ r) (hs : ¬ (row α r).d < (row α r).c) :
    gU α H (r+1) = gS α H r ∧ gV α H (r+1) = gC α H r := by
  obtain ⟨⟨-, -, r3, r4, r5⟩, ⟨e1, e2⟩, -, ⟨e3, e4⟩, -⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
  have hA : (row α r).d + (row α r).c = (row α r).A := by unfold Step.d; ring
  constructor <;> funext x t
  · unfold gU gS; rw [e2, e3, r3, r4, r5, hA]
  · unfold gV gC; rw [e1, e4, r3, r4, r5, hA]

/-- gS is odd in t. -/
theorem gS_eq (r : ℕ) (x t : ℝ) : gS α H r x t = Th x (π * (row α r).A - t) - Th x (π * (row α r).A + t) -
    (row α r).σ * (JU α H r x t + JD α H (r+1) x t + JV α H r x (π * (row α r).d - t) -
      JV α H r x (π * (row α r).d + t)) := by
  unfold gS gaD
  rw [show π * ((row α r).A + (row α r).c) - (π * (row α r).c - t) = π * (row α r).A + t by ring,
    show π * (row α r).c - (π * (row α r).c - t) = t by ring,
    show π * (row α r).A - (π * (row α r).c - t) = π * (row α r).d + t by unfold Step.d; ring]
  ring

theorem ana_gS (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) :
    AnalyticOnNhd ℝ (gS α H r x) (Ioo 0 (π * (row α (r+1)).c)) := by
  intro t ht
  have hπ := Real.pi_pos
  have h3 := (lt_of_succ h2).le
  obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h3
  have hd := hL.d_pos r h1 (lt_of_succ h2)
  obtain ⟨n1, n2⟩ := next_c_le hL r
  have m1 := mul_le_mul_of_nonneg_left n1 hπ.le
  have m2 := mul_le_mul_of_nonneg_left n2 hπ.le
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have pc := mul_pos hπ hc
  obtain ⟨t0, t1⟩ := ht
  have a1 := ana_sub (π * (row α r).A) (Th_ana (den_pos hx (π * (row α r).A - t)))
  have a2 := ana_sub (π * (row α r).c) (s := t) (ana_gaD hL hr hx h1 h3 (by linarith) (by linarith))
  have a3 := Jf_ana (decD hL hr (show 1 ≤ r+1 by omega) h2) x (abs_lt.2 ⟨by linarith, t1⟩)
  have a4 := ana_sub (π * (row α r).d) (s := t) (Jf_ana (decUV hL hr r h1 h3).2 x (abs_lt.2 ⟨by linarith, by linarith⟩))
  exact (a1.sub a2).sub (analyticAt_const.mul (a3.add a4))

theorem ana_gC (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) :
    AnalyticOnNhd ℝ (gC α H r x) (Ioo 0 (π * (row α (r+1)).c)) := by
  intro t ht
  have hπ := Real.pi_pos
  have h3 := (lt_of_succ h2).le
  obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h3
  have hd := hL.d_pos r h1 (lt_of_succ h2)
  obtain ⟨n1, n2⟩ := next_c_le hL r
  have m1 := mul_le_mul_of_nonneg_left n1 hπ.le
  have m2 := mul_le_mul_of_nonneg_left n2 hπ.le
  have hA' : π * (row α r).A = π * (row α r).c + π * (row α r).d := by rw [hA, mul_add]
  have pc := mul_pos hπ hc
  obtain ⟨t0, t1⟩ := ht
  have a1 := ana_sub (π * (row α r).A) (Th_ana (den_pos hx (π * (row α r).A - t)))
  have a2 := ana_sub (π * (row α r).d) (s := t) (ana_gaV hL hr hx r h1 h3 _ (by linarith) (by linarith))
  have a3 := Jf_ana (decD hL hr (show 1 ≤ r+1 by omega) h2) x (abs_lt.2 ⟨by linarith, t1⟩)
  have a4 := ana_sub (π * (row α r).c) (s := t) (Jf_ana (decD hL hr h1 h3) x (abs_lt.2 ⟨by linarith, by linarith⟩))
  exact (a1.sub a2).add (analyticAt_const.mul (a3.add a4))

/-! ### One-sided derivatives at the ends -/

section Edges
attribute [local irreducible] Jf mulC Th Th'

theorem edge_sub {f : ℝ → ℝ} {a D : ℝ} (h : HasDerivWithinAt f D (Iic a) a) :
    HasDerivWithinAt (fun t => f (a - t)) (-D) (Ici 0) 0 := by
  have h1 : HasDerivWithinAt (fun t : ℝ => a - t) (-1) (Ici 0) 0 := ((hasDerivAt_id' (0:ℝ)).const_sub a).hasDerivWithinAt
  have h2 : HasDerivWithinAt f D (Iic a) (a - 0) := by rwa [sub_zero]
  have h3 := h2.comp (h := fun t => a - t) 0 h1 fun t ht => by
    have : (0:ℝ) ≤ t := ht
    simpa using this
  rw [mul_neg, mul_one] at h3
  exact h3

theorem der_comb {f₁ f₂ f₃ f₄ : ℝ → ℝ} {a D₁ D₂ D₃ D₄ : ℝ} (σ : ℝ) {s : Set ℝ} (h₁ : HasDerivWithinAt f₁ D₁ s a)
    (h₂ : HasDerivWithinAt f₂ D₂ s a) (h₃ : HasDerivWithinAt f₃ D₃ s a) (h₄ : HasDerivWithinAt f₄ D₄ s a) :
    HasDerivWithinAt (fun t => f₁ t - f₂ t + σ * (f₃ t + f₄ t)) (D₁ - D₂ + σ * (D₃ + D₄)) s a :=
  (h₁.fun_sub h₂).fun_add ((h₃.fun_add h₄).const_mul σ)

/-- The derivative of the new function gS at t = 0. -/
theorem gS_deriv (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) :
    HasDerivAt (gS α H r x) (π * (2 * KK (row α r).A x - (row α r).σ * ((mulC (XUh α H r) 0 x).re +
      (mulC (XDh α H (r+1)) 0 x).re - 2 * (mulC (XVh α H r) (π * (row α r).d) x).re))) 0 := by
  have hπ := Real.pi_pos
  have h3 := (lt_of_succ h2).le
  obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h3
  have hd := hL.d_pos r h1 (lt_of_succ h2)
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  obtain ⟨dU, dV⟩ := decUV hL hr r h1 h3
  have hdA : |π * (row α r).d| < π * (row α r).A := by
    rw [abs_of_pos (mul_pos hπ hd)]; exact mul_lt_mul_of_pos_left (by linarith) hπ
  have b1 := (Th_deriv (den_pos hx (π * (row α r).A)))
  have b2 := Jf_deriv dV x hdA
  have a1 : HasDerivAt (fun t => Th x (π * (row α r).A - t)) (-Th' x (π * (row α r).A)) 0 :=
    HasDerivAt.comp_const_sub _ 0 (by rw [sub_zero]; exact b1)
  have a2 : HasDerivAt (fun t => Th x (π * (row α r).A + t)) (Th' x (π * (row α r).A)) 0 :=
    HasDerivAt.comp_const_add _ 0 (by rw [add_zero]; exact b1)
  have a3 := Jf_deriv dU x (y := 0) (by rw [abs_zero]; positivity)
  have a4 := Jf_deriv (decD hL hr (show 1 ≤ r+1 by omega) h2) x (y := 0) (by rw [abs_zero]; positivity)
  have a5 : HasDerivAt (fun t => Jf (XVh α H r) x (π * (row α r).d - t))
      (-(π * (mulC (XVh α H r) (π * (row α r).d) x).re)) 0 := HasDerivAt.comp_const_sub _ 0 (by rw [sub_zero]; exact b2)
  have a6 : HasDerivAt (fun t => Jf (XVh α H r) x (π * (row α r).d + t))
      (π * (mulC (XVh α H r) (π * (row α r).d) x).re) 0 := HasDerivAt.comp_const_add _ 0 (by rw [add_zero]; exact b2)
  have h := (a1.fun_sub a2).fun_sub (((((a3.fun_add a4).fun_add a5).fun_sub a6)).const_mul (row α r).σ)
  have e : gS α H r x = _ := funext fun t => gS_eq r x t
  rw [e]
  refine h.congr_deriv ?_
  rw [Th'_KK]; ring

/-- The derivatives of gC at t = 0 and of gV at t = πc_r, with the common value D of the two terms that agree. -/
theorem gC_deriv (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) : ∃ D : ℝ,
    HasDerivWithinAt (gC α H r x) (D + (row α r).σ * (π * (mulC (XDh α H (r+1)) 0 x).re -
      π * (mulC (XDh α H r) (π * (row α r).c) x).re)) (Ici 0) 0 ∧
    HasDerivWithinAt (gV α H r x) (D + (row α r).σ * (π * (mulC (XDh α H r) (π * (row α r).c) x).re -
      π * (mulC (XUh α H r) 0 x).re)) (Iic (π * (row α r).c)) (π * (row α r).c) ∧
    gV α H r x (π * (row α r).c) = gC α H r x 0 := by
  have hπ := Real.pi_pos
  have h3 := (lt_of_succ h2).le
  obtain ⟨hc, -, hA, -⟩ := row_data hL h1 h3
  have hd := hL.d_pos r h1 (lt_of_succ h2)
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  have dU := (decUV hL hr r h1 h3).1
  have eA : π * ((row α r).A + (row α r).c) - π * (row α r).c = π * (row α r).A := by ring
  have ed : π * (row α r).A - π * (row α r).c = π * (row α r).d := by unfold Step.d; ring
  have b1 := (Th_deriv (den_pos hx (π * (row α r).A)))
  have b2 : HasDerivAt (gaV α H r x) (deriv (gaV α H r x) (π * (row α r).d)) (π * (row α r).d) :=
    (ana_gaV hL hr hx r h1 h3 _ (mul_pos hπ hd) (mul_lt_mul_of_pos_left (by linarith) hπ)).differentiableAt.hasDerivAt
  have b3 := Jf_edge (decD hL hr h1 h3) (mul_pos hπ hc) x
  have b4 := Jf_deriv dU x (y := 0) (by rw [abs_zero]; positivity)
  have b5 := Jf_deriv (decD hL hr (show 1 ≤ r+1 by omega) h2) x (y := 0) (by rw [abs_zero]; positivity)
  refine ⟨-Th' x (π * (row α r).A) + deriv (gaV α H r x) (π * (row α r).d), ?_, ?_, ?_⟩
  · have a1 : HasDerivAt (fun t => Th x (π * (row α r).A - t)) (-Th' x (π * (row α r).A)) 0 :=
      HasDerivAt.comp_const_sub _ 0 (by rw [sub_zero]; exact b1)
    have a2 : HasDerivAt (fun t => gaV α H r x (π * (row α r).d - t)) (-deriv (gaV α H r x) (π * (row α r).d)) 0 :=
      HasDerivAt.comp_const_sub _ 0 (by rw [sub_zero]; exact b2)
    refine (der_comb (row α r).σ a1.hasDerivWithinAt a2.hasDerivWithinAt b5.hasDerivWithinAt (edge_sub b3)).congr_deriv ?_
    ring
  · have a1 : HasDerivAt (fun t => Th x (π * ((row α r).A + (row α r).c) - t)) (-Th' x (π * (row α r).A)) (π * (row α r).c) :=
      HasDerivAt.comp_const_sub _ _ (by rw [eA]; exact b1)
    have a2 : HasDerivAt (fun t => gaV α H r x (π * (row α r).A - t)) (-deriv (gaV α H r x) (π * (row α r).d))
      (π * (row α r).c) := HasDerivAt.comp_const_sub _ _ (by rw [ed]; exact b2)
    have a3 : HasDerivAt (fun t => Jf (XUh α H r) x (π * (row α r).c - t)) (-(π * (mulC (XUh α H r) 0 x).re))
      (π * (row α r).c) := HasDerivAt.comp_const_sub _ _ (by rw [sub_self]; exact b4)
    refine (der_comb (row α r).σ a1.hasDerivWithinAt a2.hasDerivWithinAt b3 a3.hasDerivWithinAt).congr_deriv ?_
    ring
  · unfold gV gC JU JD
    rw [eA, ed, sub_self, Jf_zero, Jf_zero, sub_zero, sub_zero, sub_zero, add_zero, zero_add]

end Edges

/-! ### Inversion at almost every point -/

/-- cosh(yκ) Φ(κ) is integrable for |y| ≤ b. -/
theorem dec_int {b : ℝ} {Φ : ℝ → ℂ} (h : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) :
    Integrable fun κ : ℝ => (Real.cosh (y * κ) : ℂ) * Φ κ := by
  have hc : Continuous fun κ : ℝ => ((Real.cosh (y * κ) : ℝ) : ℂ) := by fun_prop
  refine h.2.mono' (hc.aestronglyMeasurable.mul h.1) (Eventually.of_forall fun κ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Real.cosh_le_cosh, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hy.trans (le_abs_self b)) (abs_nonneg _)

theorem fext_comb {Φ₁ Φ₂ Φ₃ Φ₄ G : ℝ → ℂ} (h₁ : Integrable Φ₁) (h₂ : Integrable Φ₂) (h₃ : Integrable Φ₃)
    (h₄ : Integrable Φ₄) (a₁ a₂ a₃ a₄ : ℝ) (e : ∀ κ, G κ = a₁ * Φ₁ κ + a₂ * Φ₂ κ + a₃ * Φ₃ κ + a₄ * Φ₄ κ) :
    Integrable G ∧ ∀ x : ℝ, (fext G x).re = a₁ * (fext Φ₁ x).re + a₂ * (fext Φ₂ x).re + a₃ * (fext Φ₃ x).re +
      a₄ * (fext Φ₄ x).re := by
  have e' : G = fun κ => (a₁:ℂ) * Φ₁ κ + a₂ * Φ₂ κ + a₃ * Φ₃ κ + a₄ * Φ₄ κ := funext e
  refine ⟨?_, fun x => ?_⟩
  · rw [e']
    exact (((h₁.const_mul _).add (h₂.const_mul _)).add (h₃.const_mul _)).add (h₄.const_mul _)
  · have o₁ := (osc_bdd h₁ x).const_mul (a₁:ℂ)
    have o₂ := (osc_bdd h₂ x).const_mul (a₂:ℂ)
    have o₃ := (osc_bdd h₃ x).const_mul (a₃:ℂ)
    have o₄ := (osc_bdd h₄ x).const_mul (a₄:ℂ)
    have h : fext G x = a₁ * fext Φ₁ x + a₂ * fext Φ₂ x + a₃ * fext Φ₃ x + a₄ * fext Φ₄ x := by
      have h5 := integral_add ((o₁.add o₂).add o₃) o₄
      have h6 := integral_add (o₁.add o₂) o₃
      have h7 := integral_add o₁ o₂
      simp only [Pi.add_apply] at h5 h6 h7
      rw [h6, h7, integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul] at h5
      unfold fext
      have h8 : ∫ κ : ℝ, G κ * Complex.exp (-(κ * (x:ℂ) * Complex.I)) = ∫ κ : ℝ,
          ((a₁:ℂ) * (Φ₁ κ * Complex.exp (-(κ * x * Complex.I))) + a₂ * (Φ₂ κ * Complex.exp (-(κ * x * Complex.I))) +
            a₃ * (Φ₃ κ * Complex.exp (-(κ * x * Complex.I))) + a₄ * (Φ₄ κ * Complex.exp (-(κ * x * Complex.I)))) :=
        integral_congr_ae (Eventually.of_forall fun κ => by beta_reduce; rw [e]; ring)
      rw [h8, h5]; ring
    rw [h]
    simp only [Complex.add_re, Complex.re_ofReal_mul]

theorem mulC_fext (Φ : ℝ → ℂ) (y x : ℝ) : fext (fun κ => (Real.cosh (y * κ) : ℂ) * Φ κ) x = mulC Φ y x := rfl

/-- Fourier inversion for a function which is almost everywhere equal to a continuous one. -/
theorem inv_ae {f g : ℝ → ℝ} (hg : CI g) (e : f =ᵐ[volume] g) (hi : Integrable (ft f)) :
    ∀ᵐ x : ℝ, (fext (ft f) x).re = f x := by
  have h1 : ft f = ft g := funext fun κ => integral_congr_ae (by filter_upwards [e] with x hx; rw [hx])
  rw [h1] at hi ⊢
  filter_upwards [e] with x hx
  rw [fext_ft hg hi, hx, Complex.ofReal_re]

/-- 2 S_A - σ(X_u + X_{D_{r+1}} - 2 C_d X_v) = 2T, from (4.35) and S_{c+d} = S_c C_d + C_c S_d. -/
theorem T_row (hL : IsLen α Λ) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < Λ) :
    2 * (Sh (row α j).A k : ℂ) - (row α j).σ * (XU α k F j + XD α k F (j+1) - 2 * (Ch (row α j).d k * XV α k F j)) =
      2 * Tt α Λ k F j := by
  have hX := X_row hL k h0 h1 h2
  have i2 := (fUV_eq (hL.adm h1 h2.le) k h0 j h1 le_rfl).2
  have hσ : ((row α j).σ : ℂ) * (row α j).σ = 1 := by exact_mod_cast sg_sq α j
  have hC := Ch_ne (row α j).c k
  have hS : ((Sh (row α j).A k : ℝ) : ℂ) = Sh (row α j).c k * Ch (row α j).d k + Ch (row α j).c k * Sh (row α j).d k := by
    rw [show (row α j).A = (row α j).c + (row α j).d by unfold Step.d; ring]
    exact_mod_cast Sh_addition _ _ k
  have hD : (Ch (row α j).c k : ℂ) * XD α k F j = Ch (row α j).c k * (Ch (row α j).d k * Rb α k F j) -
      (row α j).σ * F j + Ch (row α j).c k * ((row α j).σ * Sh (row α j).d k) := by
    unfold XD fD; field_simp
  have hV : XV α k F j = Ch (row α j).c k * Rb α k F j - (row α j).σ * Sh (row α j).c k := by unfold XV; rw [i2]
  rw [hV, hS]
  linear_combination ((row α j).σ : ℂ) * hX - 2 * ((row α j).σ : ℂ) * hD + (2 * Tt α Λ k F j -
    2 * Ch (row α j).c k * Sh (row α j).d k - 2 * Ch (row α j).d k * Sh (row α j).c k) * hσ

theorem int_KK {A : ℝ} (h0 : 0 < A) (h1 : A < 1) : Integrable (ft (KK A)) := by
  have hA : |A| < 1 := by rwa [abs_of_pos h0]
  refine (Smooth.integrable_sech (mul_pos Real.pi_pos (sub_pos.2 h1))).mono'
    (ft_cont (ci_KK hA.le).int).aestronglyMeasurable (Eventually.of_forall fun κ => ?_)
  rw [ft_KK hA, Complex.norm_real, Real.norm_eq_abs]
  exact (Sh_ratio hA.le κ).trans (Ch_ratio h0.le h1.le κ)

section Inv
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hr : Reg Λ (Plane.holes Λ T ρ τ))
include hL C hr

local notation "ℋ" => Plane.holes Λ T ρ τ

theorem ci_T {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) ≤ Λ) : ∃ g : ℝ → ℝ, CI g ∧ T r =ᵐ[volume] g := by
  refine ⟨fun x => (if r = 1 then sP α x else 0) + KPt α Λ ℋ r x, ?_, C.eq r h1 h2⟩
  have h3 := ci_KP hL (h := fun i y => (row α i).σ * ℋ i y) (fun i hi hi' => (hr.ci i hi hi').smul _) h1 h2
  exact (CI.ite fun _ => (den_sP hL.pos).ci).add (h3.smul _)

theorem ci_ρ {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ) : ∃ g : ℝ → ℝ, CI g ∧ ρ r =ᵐ[volume] g := by
  obtain ⟨g, hg, e⟩ := ci_T hL C hr h1 h2.le
  refine ⟨fun x => g x + (-1) * ℋ r x, hg.add ((hr.ci r h1 h2.le).smul _), ?_⟩
  filter_upwards [e] with x hx
  unfold Plane.holes
  rw [← hx, ite_eq_right h2.ne]; ring

/-- (4.35) at the point x: 2 C_c X_{D_r} - X_{u_r} - X_{D_{r+1}} = 2σρ_r. -/
theorem ae_ρ {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) : ∀ᵐ x : ℝ, (row α r).σ * (2 * (mulC (XDh α ℋ r) (π * (row α r).c) x).re -
    (mulC (XUh α ℋ r) 0 x).re - (mulC (XDh α ℋ (r+1)) 0 x).re) = 2 * ρ r x := by
  have hπ := Real.pi_pos
  have h3 := lt_of_succ h2
  have hc := (row_data hL h1 h3.le).1
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  have dD := decD hL hr h1 h3.le
  have dD' := decD hL hr (show 1 ≤ r+1 by omega) h2
  have dU := (decUV hL hr r h1 h3.le).1
  have b0 : |(0:ℝ)| ≤ π * (row α r).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| ≤ π * (row α (r+1)).c := by rw [abs_zero]; positivity
  have b2 : |π * (row α r).c| ≤ π * (row α r).c := (abs_of_pos (mul_pos hπ hc)).le
  have hσ : ((row α r).σ : ℂ) * (row α r).σ = 1 := by exact_mod_cast sg_sq α r
  obtain ⟨g, hg, e⟩ := ci_ρ hL C hr h1 h3
  obtain ⟨hi, hx⟩ := fext_comb (G := ft (ρ r)) (dec_int dD b2) (dec_int dU b0) (dec_int dD' b1) (dec_int dU b0)
    (row α r).σ (-((row α r).σ / 2)) (-((row α r).σ / 2)) 0 fun κ => by
      have hJ := C.jump_row hL κ h1 h3
      change 2 * ((Real.cosh (π * (row α r).c * κ) : ℝ) : ℂ) * XDh α ℋ r κ - XUh α ℋ r κ -
        XDh α ℋ (r+1) κ = _ at hJ
      rw [zero_mul, Real.cosh_zero]
      push_cast at hJ ⊢
      linear_combination (-((row α r).σ : ℂ) / 2) * hJ - ft (ρ r) κ * hσ
  filter_upwards [inv_ae hg e hi] with x h
  have h4 := hx x
  rw [h, mulC_fext, mulC_fext, mulC_fext] at h4
  rw [h4]; ring

/-- The derivative of gS at t = 0 is 2πT_r(x). -/
theorem ae_T {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) : ∀ᵐ x : ℝ, 2 * KK (row α r).A x - (row α r).σ * ((mulC (XUh α ℋ r) 0 x).re +
    (mulC (XDh α ℋ (r+1)) 0 x).re - 2 * (mulC (XVh α ℋ r) (π * (row α r).d) x).re) = 2 * T r x := by
  have hπ := Real.pi_pos
  have h3 := lt_of_succ h2
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL h1 h3.le
  have hd := hL.d_pos r h1 h3
  have hA0 : 0 < (row α r).A := by linarith
  have hA' : |(row α r).A| < 1 := by rwa [abs_of_pos hA0]
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  have dD' := decD hL hr (show 1 ≤ r+1 by omega) h2
  obtain ⟨dU, dV⟩ := decUV hL hr r h1 h3.le
  have b0 : |(0:ℝ)| ≤ π * (row α r).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| ≤ π * (row α (r+1)).c := by rw [abs_zero]; positivity
  have b2 : |π * (row α r).d| ≤ π * (row α r).A := by
    rw [abs_of_pos (mul_pos hπ hd)]; exact mul_le_mul_of_nonneg_left (by linarith) hπ.le
  have iK := int_KK hA0 hA1
  obtain ⟨g, hg, e⟩ := ci_T hL C hr h1 h3.le
  obtain ⟨hi, hx⟩ := fext_comb (G := ft (T r)) iK (dec_int dU b0) (dec_int dD' b1) (dec_int dV b2)
    1 (-((row α r).σ / 2)) (-((row α r).σ / 2)) (row α r).σ fun κ => by
      have hJ := T_row hL κ (F := hh ℋ κ) (ite_eq_left rfl) h1 h3
      rw [show hh ℋ κ = Fh Λ T ρ τ κ from rfl, ← C.ft_T hL κ h1 h3.le] at hJ
      change 2 * (Sh (row α r).A κ : ℂ) - (row α r).σ * (XUh α ℋ r κ + XDh α ℋ (r+1) κ -
        2 * (((Real.cosh (π * (row α r).d * κ) : ℝ) : ℂ) * XVh α ℋ r κ)) = _ at hJ
      rw [zero_mul, Real.cosh_zero, ft_KK hA']
      push_cast at hJ ⊢
      linear_combination (-1 / 2 : ℂ) * hJ
  filter_upwards [inv_ae hg e hi] with x h
  have h4 := hx x
  rw [h, mulC_fext, mulC_fext, mulC_fext, fext_ft (ci_KK hA'.le) iK, Complex.ofReal_re] at h4
  rw [h4]; ring

end Inv

/-! ### Positivity -/

/-- The child of the new length D_r in row r+1: g(0) = 0 and g'(0) = 2πT_r(x) > 0. -/
theorem gS_pos (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r)
    (hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ) (hT : 0 < T r x)
    (e : 2 * KK (row α r).A x - (row α r).σ * ((mulC (XUh α H r) 0 x).re + (mulC (XDh α H (r+1)) 0 x).re -
      2 * (mulC (XVh α H r) (π * (row α r).d) x).re) = 2 * T r x)
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α (r+1)).c) → 0 ≤ gS α H r x t) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α (r+1)).c) → 0 < gS α H r x t := by
  have hπ := Real.pi_pos
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) hΛ).1
  have h2 := null_zeros (ana_gS hL hr hx h1 hΛ) fun h => by
    have h3 := (zero_edge (mul_pos hπ hc') (gS_deriv hL hr hx h1 hΛ).hasDerivWithinAt h).2
    rw [e] at h3
    exact absurd h3 (by positivity)
  filter_upwards [h2, hn] with t a b ht
  exact lt_of_le_of_ne (b ht) (a ht).symm

/-- The child of length v_r in row r+1: g(0) = gV_r(πc_r) and gV_r'(πc_r) - g'(0) = 2πρ_r(x) > 0. -/
theorem gC_pos (hL : IsLen α Λ) (hr : Reg Λ H) {x : ℝ} (hx : x ≠ 0) {r : ℕ} (h1 : 1 ≤ r)
    (hΛ : ((r+1:ℕ):ℕ∞) ≤ Λ) (hρ : 0 < ρ r x)
    (e : (row α r).σ * (2 * (mulC (XDh α H r) (π * (row α r).c) x).re -
      (mulC (XUh α H r) 0 x).re - (mulC (XDh α H (r+1)) 0 x).re) = 2 * ρ r x)
    (hV : ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α r).c) → 0 ≤ gV α H r x t)
    (hn : ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α (r+1)).c) → 0 ≤ gC α H r x t) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α (r+1)).c) → 0 < gC α H r x t := by
  have hπ := Real.pi_pos
  have hc := (row_data hL h1 (lt_of_succ hΛ).le).1
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) hΛ).1
  obtain ⟨D, d1, d2, d3⟩ := gC_deriv hL hr hx h1 hΛ
  have h2 := null_zeros (ana_gC hL hr hx h1 hΛ) fun h => by
    obtain ⟨h3, h4⟩ := zero_edge (mul_pos hπ hc') d1 h
    refine neg_edge (mul_pos hπ hc) d2 ?_ (d3.trans h3) hV
    have h5 : 0 < π * (2 * ρ r x) := by positivity
    rw [← e] at h5
    linarith
  filter_upwards [h2, hn] with t a b ht
  exact lt_of_le_of_ne (b ht) (a ht).symm

/-- **Step 2 for (5.3), Δ < 1.**  At almost every x the exponents of a_L and a_R are strictly negative at almost every
height when they are nonpositive in all rows up to R. -/
theorem gaps_pos (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (hr : Reg Λ (Plane.holes Λ T ρ τ))
    (hT : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < Λ → ∀ᵐ x : ℝ, 0 < T r x) (hρ : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) < Λ → ∀ᵐ x : ℝ, 0 < ρ r x) :
    ∀ᵐ x : ℝ, ∀ R : ℕ, 1 ≤ R → (R:ℕ∞) ≤ Λ →
      (∀ r, 1 ≤ r → r ≤ R → ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α r).c) →
        ((row α r).u ≠ 1 → 0 ≤ gU α (Plane.holes Λ T ρ τ) r x t) ∧ ((row α r).v ≠ 1 → 0 ≤ gV α (Plane.holes Λ T ρ τ) r x t)) →
      ∀ᵐ t : ℝ, t ∈ Ioo 0 (π * (row α R).c) →
        ((row α R).u ≠ 1 → 0 < gU α (Plane.holes Λ T ρ τ) R x t) ∧ ((row α R).v ≠ 1 → 0 < gV α (Plane.holes Λ T ρ τ) R x t) := by
  have h0 : ∀ᵐ x : ℝ, x ≠ 0 := by rw [ae_iff]; simp
  have hT' := ae_all_iff.2 fun r => eventually_imp_distrib_left.2 fun h : ((r+1+1:ℕ):ℕ∞) ≤ Λ =>
    ae_T hL C hr (Nat.succ_le_succ (Nat.zero_le r)) h
  have hρ' := ae_all_iff.2 fun r => eventually_imp_distrib_left.2 fun h : ((r+1+1:ℕ):ℕ∞) ≤ Λ =>
    ae_ρ hL C hr (Nat.succ_le_succ (Nat.zero_le r)) h
  have pT := ae_all_iff.2 fun r => eventually_imp_distrib_left.2 fun h : ((r+1+1:ℕ):ℕ∞) ≤ Λ =>
    hT (r+1) (Nat.succ_le_succ (Nat.zero_le r)) (lt_of_succ h)
  have pρ := ae_all_iff.2 fun r => eventually_imp_distrib_left.2 fun h : ((r+1+1:ℕ):ℕ∞) ≤ Λ =>
    hρ (r+1) (Nat.succ_le_succ (Nat.zero_le r)) (lt_of_succ h)
  filter_upwards [h0, hT', hρ', pT, pρ] with x hx eT eρ hT hρ R hR hΛ hn
  rcases hR.eq_or_lt with rfl | hR
  · exact Eventually.of_forall fun t _ => ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  obtain ⟨r, rfl⟩ : ∃ r, R = r + 1 + 1 := ⟨R - 2, by omega⟩
  have h1 : 1 ≤ r + 1 := by omega
  have hv := v_pos α (r+1)
  have hu := u_pos α (r+1) h1
  have n1 := hn (r+1) h1 (by omega)
  have n2 := hn (r+1+1) (by omega) le_rfl
  by_cases hs : (row α (r+1)).d < (row α (r+1)).c
  · obtain ⟨⟨r1, r2, -, -, -⟩, -⟩ := nxt_sw (H := Plane.holes Λ T ρ τ) (V := fun _ => 0) h1 hs
    obtain ⟨g1, g2⟩ := next_sw_g (H := Plane.holes Λ T ρ τ) h1 hs
    rw [g1, g2, r1, r2] at n2 ⊢
    have p1 := gS_pos hL hr hx h1 hΛ (hT r hΛ) (eT r hΛ) (by filter_upwards [n2] with t a ht using (a ht).2 (by omega))
    by_cases hv1 : (row α (r+1)).v = 1
    · filter_upwards [p1] with t a ht using ⟨fun h => absurd hv1 h, fun _ => a ht⟩
    · have p2 := gC_pos hL hr hx h1 hΛ (hρ r hΛ) (eρ r hΛ) (by filter_upwards [n1] with t a ht using (a ht).2 hv1)
        (by filter_upwards [n2] with t a ht using (a ht).1 hv1)
      filter_upwards [p1, p2] with t a b ht using ⟨fun _ => b ht, fun _ => a ht⟩
  · obtain ⟨⟨r1, r2, -, -, -⟩, -⟩ := nxt_not (H := Plane.holes Λ T ρ τ) (V := fun _ => 0) h1 hs
    obtain ⟨g1, g2⟩ := next_not_g (H := Plane.holes Λ T ρ τ) h1 hs
    rw [g1, g2, r1, r2] at n2 ⊢
    have p1 := gS_pos hL hr hx h1 hΛ (hT r hΛ) (eT r hΛ) (by filter_upwards [n2] with t a ht using (a ht).1 (by omega))
    by_cases hv1 : (row α (r+1)).v = 1
    · filter_upwards [p1] with t a ht using ⟨fun _ => a ht, fun h => absurd hv1 h⟩
    · have p2 := gC_pos hL hr hx h1 hΛ (hρ r hΛ) (eρ r hΛ) (by filter_upwards [n1] with t a ht using (a ht).2 hv1)
        (by filter_upwards [n2] with t a ht using (a ht).2 hv1)
      filter_upwards [p1, p2] with t a b ht using ⟨fun _ => a ht, fun _ => b ht⟩

/-! ### Measurability -/

theorem meas_sub {f : ℝ → ℝ → ℝ} (h : Measurable fun p : ℝ × ℝ => f p.1 p.2) (a : ℝ) :
    Measurable fun p : ℝ × ℝ => f p.1 (a - p.2) :=
  h.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, a - p.2))

theorem Th_meas : Measurable fun p : ℝ × ℝ => Th p.1 p.2 := by unfold Th; fun_prop

theorem JUV_meas (r : ℕ) : (Measurable fun p : ℝ × ℝ => JU α H r p.1 p.2) ∧
    Measurable fun p : ℝ × ℝ => JV α H r p.1 p.2 := by
  have h : Measurable (XUh α H r) ∧ Measurable (XVh α H r) := by
    rcases Nat.eq_zero_or_pos r with rfl | h1
    · exact ⟨measurable_const.add (measurable_const.mul (Exc.Sh_meas _)),
        measurable_const.sub (measurable_const.mul (Exc.Sh_meas _))⟩
    · exact Exc.XUV_meas α H r h1
  exact ⟨Exc.Jf_meas h.1, Exc.Jf_meas h.2⟩

theorem gaD_meas (r : ℕ) : Measurable fun p : ℝ × ℝ => gaD α H r p.1 p.2 :=
  (meas_sub Th_meas _).add (((meas_sub (JUV_meas r).1 _).sub (meas_sub (JUV_meas r).2 _)).const_mul _)

theorem gaUV_meas : ∀ r : ℕ, (Measurable fun p : ℝ × ℝ => gaU α H r p.1 p.2) ∧
    Measurable fun p : ℝ × ℝ => gaV α H r p.1 p.2
  | 0 => ⟨measurable_const, measurable_const⟩
  | 1 => ⟨measurable_const, measurable_const⟩
  | r+2 => by
    have h1 : 1 ≤ r + 1 := by omega
    have i2 := (gaUV_meas (r+1)).2
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · obtain ⟨-, -, -, ⟨e1, e2⟩, -⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, e1, e2]; exact ⟨i2, gaD_meas _⟩
    · obtain ⟨-, -, -, ⟨e1, e2⟩, -⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [show r + 2 = r + 1 + 1 from rfl, e1, e2]; exact ⟨gaD_meas _, i2⟩

/-- gU and gV are measurable functions of (x,t). -/
theorem gaps_meas (r : ℕ) : (Measurable fun p : ℝ × ℝ => gU α H r p.1 p.2) ∧
    Measurable fun p : ℝ × ℝ => gV α H r p.1 p.2 := by
  have hD : Measurable fun p : ℝ × ℝ => JD α H r p.1 p.2 := Exc.Jf_meas (Exc.XDh_meas α H r)
  exact ⟨((meas_sub Th_meas _).sub (meas_sub (gaUV_meas r).1 _)).sub ((hD.add (meas_sub (JUV_meas r).2 _)).const_mul _),
    ((meas_sub Th_meas _).sub (meas_sub (gaUV_meas r).2 _)).add ((hD.add (meas_sub (JUV_meas r).1 _)).const_mul _)⟩

#print axioms gaps_pos
#print axioms gaps_meas
end XXZ.AnnalsGibbs.TBA.Ang
end
