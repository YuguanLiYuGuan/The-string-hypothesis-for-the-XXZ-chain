import AnnalsGibbs.ClaudeTBAClo
import AnnalsGibbs.ClaudeTBAEqP
import AnnalsGibbs.ClaudeTBACauchyAx

/-!
The limit of the phase derivative in Section 6.1 (13b_precision.tex, the display before "Use C_c X_D - C_d X_v = ...").

By (3.15) the exponent of |Ψ_U| at height y above the midline is, for an ordinary row of the easy plane,
H_0 - H_u + I_u + I_{D+v} - I_v(x,y-σπd) - I_v(x,y+σπd), for the terminal pair H_0 - H_u + I_u - I_v and for Δ ≥ 1
H_0 - H_u + I_j + I_{j+2}, where H_0, H_u are the limits of the two edge factors.  Each of these functions of y vanishes at
y = 0 and has there the derivative -2πσT_j(x), the total density of the row.  This is the part of the argument that depends
only on the equations (4.1)-(4.4), (4.22), (4.28), (4.35) and (4.36).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {H T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The easy plane -/

/-- The exponent of |Ψ_U| for the ordinary row r.  The edges 0 and u_r are at the heights π + y ± σπA_r, and D_{r+1} = D_r + v_r. -/
def psO (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  Th x (y + π * ((row α r).σ * (row α r).A)) - Th x (y - π * ((row α r).σ * (row α r).A)) + JU α H r x y + JD α H (r+1) x y -
    JV α H r x (y - (row α r).σ * π * (row α r).d) - JV α H r x (y + (row α r).σ * π * (row α r).d)

/-- The exponent of |Ψ_U| for the terminal pair. -/
def psT (α : ℝ) (H : ℕ → ℝ → ℝ) (J : ℕ) (x y : ℝ) : ℝ :=
  Th x (y + π * ((row α J).σ * (row α J).c)) - Th x (y - π * ((row α J).σ * (row α J).c)) + JU α H J x y - JV α H J x y

theorem psO_zero (H : ℕ → ℝ → ℝ) (r : ℕ) (x : ℝ) : psO α H r x 0 = 0 := by
  unfold psO JU JV JD
  rw [zero_add, zero_sub, Th_even, zero_sub, zero_add, Jf_odd, Jf_zero, Jf_zero]; ring

theorem psT_zero (H : ℕ → ℝ → ℝ) (J : ℕ) (x : ℝ) : psT α H J x 0 = 0 := by
  unfold psT JU JV
  rw [zero_add, zero_sub, Th_even, Jf_zero, Jf_zero]; ring

theorem KK_odd (c x : ℝ) : KK (-c) x = -KK c x := by
  unfold KK
  rw [mul_neg, Real.sin_neg, Real.cos_neg, neg_div]

theorem sg_cases (α : ℝ) (r : ℕ) : (row α r).σ = 1 ∨ (row α r).σ = -1 := mul_self_eq_one_iff.1 (sg_sq α r)

theorem KK_sg (α : ℝ) (r : ℕ) (A x : ℝ) : KK ((row α r).σ * A) x = (row α r).σ * KK A x := by
  rcases sg_cases α r with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, KK_odd]

theorem mulC_neg (Φ : ℝ → ℂ) (y x : ℝ) : mulC Φ (-y) x = mulC Φ y x := by
  have h : ∀ κ : ℝ, Real.cosh (-y * κ) = Real.cosh (y * κ) := fun κ => by rw [neg_mul, Real.cosh_neg]
  unfold mulC
  simp only [h]

theorem mulC_sg (Φ : ℝ → ℂ) (α : ℝ) (r : ℕ) (d x : ℝ) : mulC Φ ((row α r).σ * π * d) x = mulC Φ (π * d) x := by
  rcases sg_cases α r with h | h <;> rw [h]
  · rw [one_mul]
  · rw [neg_one_mul, neg_mul, mulC_neg]

theorem edge_pair (x : ℝ) {a : ℝ} (ha : |π * a| < π) :
    HasDerivAt (fun y => Th x (y + π * a) - Th x (y - π * a)) (-(2 * π * KK a x)) 0 := by
  have h1 : HasDerivAt (Th x) (Th' x (π * a)) (0 + π * a) := by rw [zero_add]; exact Th_deriv (den_pos' ha x)
  have h2 : HasDerivAt (Th x) (Th' x (π * (-a))) (0 - π * a) := by
    rw [zero_sub, ← mul_neg]; exact Th_deriv (den_pos' (by rwa [mul_neg, abs_neg]) x)
  refine ((h1.comp_add_const 0 _).sub (h2.comp_sub_const 0 _)).congr_deriv ?_
  rw [Th'_KK, Th'_KK, KK_odd]; ring

theorem sg_abs' (α : ℝ) (r : ℕ) (a : ℝ) : |(row α r).σ * a| = |a| := by
  rcases sg_cases α r with h | h <;> rw [h]
  · rw [one_mul]
  · rw [neg_one_mul, abs_neg]

theorem psO_deriv (hL : IsLen α Λ) (hr : Reg Λ H) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) (x : ℝ) :
    HasDerivAt (psO α H r x) (-(π * (row α r).σ * (2 * KK (row α r).A x - (row α r).σ * ((mulC (XUh α H r) 0 x).re +
      (mulC (XDh α H (r+1)) 0 x).re - 2 * (mulC (XVh α H r) (π * (row α r).d) x).re)))) 0 := by
  have hπ := Real.pi_pos
  have h3 := lt_of_succ h2
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL h1 h3.le
  have hd := hL.d_pos r h1 h3
  have hA0 : 0 < (row α r).A := by linarith
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  have dD := decD hL hr (show 1 ≤ r+1 by omega) h2
  obtain ⟨dU, dV⟩ := decUV hL hr r h1 h3.le
  have b0 : |(0:ℝ)| < π * (row α r).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| < π * (row α (r+1)).c := by rw [abs_zero]; positivity
  have b2 : |(row α r).σ * π * (row α r).d| < π * (row α r).A := by
    rw [mul_assoc, sg_abs', abs_of_pos (by positivity)]; exact mul_lt_mul_of_pos_left (by linarith) hπ
  have e1 := edge_pair x (a := (row α r).σ * (row α r).A) (by
    rw [abs_mul, abs_of_pos hπ, sg_abs', abs_of_pos hA0]; nlinarith)
  have eU := Jf_deriv dU x b0
  have eD := Jf_deriv dD x b1
  have eV : HasDerivAt (Jf (XVh α H r) x) (π * (mulC (XVh α H r) ((row α r).σ * π * (row α r).d) x).re)
      (0 + (row α r).σ * π * (row α r).d) := by rw [zero_add]; exact Jf_deriv dV x b2
  have eV' : HasDerivAt (Jf (XVh α H r) x) (π * (mulC (XVh α H r) (-((row α r).σ * π * (row α r).d)) x).re)
      (0 - (row α r).σ * π * (row α r).d) := by rw [zero_sub]; exact Jf_deriv dV x (by rwa [abs_neg])
  have h := (((e1.add eU).add eD).sub (eV'.comp_sub_const 0 _)).sub (eV.comp_add_const 0 _)
  refine h.congr_deriv ?_
  rw [mulC_neg, mulC_sg, KK_sg]
  have hσ := sg_sq α r
  linear_combination (-(π * ((mulC (XUh α H r) 0 x).re + (mulC (XDh α H (r+1)) 0 x).re -
    2 * (mulC (XVh α H r) (π * (row α r).d) x).re))) * hσ

theorem psT_deriv (hJ : Complete α J) (hr : Reg J H) (x : ℝ) :
    HasDerivAt (psT α H J x) (-(π * (row α J).σ * (2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α H J) 0 x).re -
      (mulC (XVh α H J) 0 x).re)))) 0 := by
  have hπ := Real.pi_pos
  have hL := hJ.isLen
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.d_last] at hA; linarith
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  have b0 : |(0:ℝ)| < π * (row α J).c := by rw [abs_zero]; positivity
  have b1 : |(0:ℝ)| < π * (row α J).A := by rw [abs_zero, hA, hJ.d_last]; positivity
  have e1 := edge_pair x (a := (row α J).σ * (row α J).c) (by
    rw [abs_mul, abs_of_pos hπ, sg_abs', abs_of_pos hc]; nlinarith)
  refine ((e1.add (Jf_deriv dU x b0)).sub (Jf_deriv dV x b1)).congr_deriv ?_
  rw [KK_sg]
  linear_combination (-(π * ((mulC (XUh α H J) 0 x).re - (mulC (XVh α H J) 0 x).re))) * sg_sq α J

theorem comb_cont {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (h₄ : Continuous f₄) (σ : ℝ) :
    Continuous fun x => 2 * f₁ x - σ * (f₂ x + f₃ x - 2 * f₄ x) := by fun_prop

theorem comb_cont' {f₁ f₂ f₃ : ℝ → ℝ} (h₁ : Continuous f₁) (h₂ : Continuous f₂) (h₃ : Continuous f₃) (σ : ℝ) :
    Continuous fun x => 2 * f₁ x - σ * (f₂ x - f₃ x) := by fun_prop

theorem mulC_line {b : ℝ} {Φ : ℝ → ℂ} (h : Decay b Φ) {y : ℝ} (hy : |y| ≤ b) : Continuous fun x => (mulC Φ y x).re := by
  have h1 := (mulC_cont h).comp_continuous (f := fun x : ℝ => (x, y)) (by fun_prop) fun _ => hy
  exact Complex.continuous_re.comp h1

/-- **Ordinary rows, 0 < Δ < 1.**  -2σS_A + X_u + X_{D+v} - 2C_d X_v = -2σT_j at every point of the real line, for the solution of (4.22):
the exponent of |Ψ_U| has the derivative -2πσT_r(x) at y = 0. -/
theorem psi_ordinary (hL : IsLen α Λ) (b z : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : ((r+1:ℕ):ℕ∞) ≤ Λ) (x : ℝ) :
    psO α (hE Λ α b z) r x 0 = 0 ∧
      HasDerivAt (psO α (hE Λ α b z) r x) (-(2 * π * (row α r).σ * TE α b z r x)) 0 := by
  have hr := eq_reg hL b z
  have h3 := lt_of_succ h2
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL h1 h3.le
  have hd := hL.d_pos r h1 h3
  have hA0 : 0 < (row α r).A := by linarith
  have hπ := Real.pi_pos
  have hc' := (row_data hL (show 1 ≤ r+1 by omega) h2).1
  have dD := decD hL hr (show 1 ≤ r+1 by omega) h2
  obtain ⟨dU, dV⟩ := decUV hL hr r h1 h3.le
  have c1 : Continuous fun x => 2 * KK (row α r).A x - (row α r).σ * ((mulC (XUh α (hE Λ α b z) r) 0 x).re +
      (mulC (XDh α (hE Λ α b z) (r+1)) 0 x).re - 2 * (mulC (XVh α (hE Λ α b z) r) (π * (row α r).d) x).re) := by
    have k1 := (ci_KK (y := (row α r).A) (by rw [abs_of_pos hA0]; exact hA1.le)).cont
    have k2 := mulC_line dU (y := 0) (by rw [abs_zero]; positivity)
    have k3 := mulC_line dD (y := 0) (by rw [abs_zero]; positivity)
    have k4 := mulC_line dV (y := π * (row α r).d) (by
      rw [abs_of_pos (by positivity)]; exact mul_le_mul_of_nonneg_left (by linarith) hπ.le)
    exact comb_cont k1 k2 k3 k4 _
  have c2 : Continuous fun x => 2 * TE α b z r x := continuous_const.mul (tot α b z r).fn.continuous
  have e := congrFun ((c1.ae_eq_iff_eq volume c2).1 (ae_T hL (eqComp hL b z) hr h1 h2)) x
  beta_reduce at e
  refine ⟨psO_zero _ _ _, (psO_deriv hL hr h1 h2 x).congr_deriv ?_⟩
  rw [e]; ring

/-- **The terminal pair, 0 < Δ < 1.**  -2σS_c + X_u - X_v = -2σT at every point of the real line. -/
theorem psi_terminal (hJ : Complete α J) (b z : ℝ) (x : ℝ) :
    psT α (hE J α b z) J x 0 = 0 ∧
      HasDerivAt (psT α (hE J α b z) J x) (-(2 * π * (row α J).σ * TE α b z J x)) 0 := by
  have hL := hJ.isLen
  have hr := eq_reg hL b z
  have hπ := Real.pi_pos
  obtain ⟨hc, -, hA, hA1⟩ := row_data hL hJ.one_le le_rfl
  have hc1 : (row α J).c < 1 := by rw [hJ.d_last] at hA; linarith
  obtain ⟨dU, dV⟩ := decUV hL hr J hJ.one_le le_rfl
  have c1 : Continuous fun x => 2 * KK (row α J).c x - (row α J).σ * ((mulC (XUh α (hE J α b z) J) 0 x).re -
      (mulC (XVh α (hE J α b z) J) 0 x).re) := by
    have k1 := (ci_KK (y := (row α J).c) (by rw [abs_of_pos hc]; exact hc1.le)).cont
    have k2 := mulC_line dU (y := 0) (by rw [abs_zero]; positivity)
    have k3 := mulC_line dV (y := 0) (by rw [abs_zero, hA, hJ.d_last]; positivity)
    exact comb_cont' k1 k2 k3 _
  have c2 : Continuous fun x => 2 * TE α b z J x := continuous_const.mul (tot α b z J).fn.continuous
  have e := congrFun ((c1.ae_eq_iff_eq volume c2).1 (ae_last hJ (eqComp hL b z) hr)) x
  beta_reduce at e
  refine ⟨psT_zero _ _ _, (psT_deriv hJ hr x).congr_deriv ?_⟩
  rw [e]; ring

/-- C_c X_D - C_d X_v = σ(S_A - H_j), the identity used for ordinary rows. -/
theorem X_cross (hL : IsLen α Λ) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    (Ch (row α j).c k : ℂ) * XD α k F j - Ch (row α j).d k * XV α k F j = (row α j).σ * ((Sh (row α j).A k : ℝ) - F j) := by
  have i2 := (fUV_eq (hL.adm h1 h2) k h0 j h1 le_rfl).2
  have hC := Ch_ne (row α j).c k
  have hS : ((Sh (row α j).A k : ℝ) : ℂ) = Sh (row α j).c k * Ch (row α j).d k + Ch (row α j).c k * Sh (row α j).d k := by
    rw [show (row α j).A = (row α j).c + (row α j).d by unfold Step.d; ring]
    exact_mod_cast Sh_addition _ _ k
  have hD : (Ch (row α j).c k : ℂ) * XD α k F j = Ch (row α j).c k * (Ch (row α j).d k * Rb α k F j) -
      (row α j).σ * F j + Ch (row α j).c k * ((row α j).σ * Sh (row α j).d k) := by
    unfold XD fD; field_simp
  have hV : XV α k F j = Ch (row α j).c k * Rb α k F j - (row α j).σ * Sh (row α j).c k := by unfold XV; rw [i2]
  rw [hD, hV, hS]; ring

end XXZ.AnnalsGibbs.TBA.Ang

/-! ### Δ ≥ 1 -/

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- -2a_j + X_j + X_{j+2} = -2T_j for every competitor. -/
theorem X_psi {M : Model X μ} {H T : ℕ → X → ℝ} (C : Comp M.S H T) (n : ℕ) (x : X) :
    -2 * M.a (n+1) x + M.XAx H (n+1) x + M.XAx H (n+3) x = -2 * T (n+1) x := by
  have := M.XAx_jump C n x
  linarith

/-- The solution of (4.2), (4.3) as a competitor at every point. -/
theorem comp_solution (M : Model X μ) {b z : ℝ} {l T : ℕ → X → ℝ} (hl : NonlinearTBA μ M.S.s M.g b z l)
    (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) : Comp M.S (holes l T) T := by
  have C := M.equilibrium_comp z b
  have eT : ∀ n, T (n+1) = M.T z b (n+1) := fun n => funext fun x => (M.solution_eq hl hT (by omega) x).2
  have eH : ∀ n, holes l T (n+1) = M.H z b (n+1) := fun n => holes_eq hl hT n
  have h0 : T 1 = M.T z b 1 := eT 0
  have h1 : holes l T 2 = M.H z b 2 := eH 1
  exact {
    meas := fun n => by rw [eH]; exact C.meas n
    nonneg := fun n x => by rw [eH]; exact C.nonneg n x
    le := fun n x => by rw [eH, eT]; exact C.le n x
    int := fun n => by rw [eH]; exact C.int n
    mass := by simp only [eH]; exact C.mass
    first := fun x => by rw [h0, h1]; exact C.first x
    step := fun n x => by
      have h2 : T (n+2) = M.T z b (n+2) := eT (n+1)
      have h3 : holes l T (n+3) = M.H z b (n+3) := eH (n+2)
      rw [h2, h3, eH]; exact C.step n x }

/-- The exponent of |Ψ_U| for the row j when Δ ≥ 1: the edges 0 and j are at the heights y ± jt, and U is even in the height. -/
def psA {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ) (I : ℕ → X → ℝ → ℝ) (j : ℕ) (x : X) (y : ℝ) : ℝ :=
  h.U x (j * h.t - y) - h.U x (j * h.t + y) + I j x y + I (j+2) x y

theorem psA_deriv {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ) {H T : ℕ → X → ℝ} (C : Comp M.S H T) {I : ℕ → X → ℝ → ℝ}
    (h1 : ∀ x y, I 1 x y = 0) (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * M.XAx H (n+2) x) 0)
    (n : ℕ) (x : X) : psA h I (n+1) x 0 = 0 ∧ HasDerivAt (psA h I (n+1) x) (-(2 * π * T (n+1) x)) 0 := by
  have hj : 0 < ((n+1:ℕ):ℝ) * h.t := mul_pos (by positivity) h.t_pos
  have hU := h.U_deriv x hj
  have e1 : HasDerivAt (fun y => h.U x (((n+1:ℕ):ℝ) * h.t - y)) (-(π * h.A (((n+1:ℕ):ℝ) * h.t) x)) 0 := by
    have h2 : HasDerivAt (h.U x) (π * h.A (((n+1:ℕ):ℝ) * h.t) x) (((n+1:ℕ):ℝ) * h.t - 0) := by rwa [sub_zero]
    simpa using h2.comp_const_sub _ 0
  have e2 : HasDerivAt (fun y => h.U x (((n+1:ℕ):ℝ) * h.t + y)) (π * h.A (((n+1:ℕ):ℝ) * h.t) x) 0 := by
    have h2 : HasDerivAt (h.U x) (π * h.A (((n+1:ℕ):ℝ) * h.t) x) (((n+1:ℕ):ℝ) * h.t + 0) := by rwa [add_zero]
    exact h2.comp_const_add _ 0
  have e3 : I (n+1) x 0 = 0 ∧ HasDerivAt (I (n+1) x) (π * M.XAx H (n+1) x) 0 := by
    cases n with
    | zero =>
      refine ⟨h1 x 0, ?_⟩
      have e : I (0+1) x = fun _ => 0 := funext fun y => h1 x y
      rw [e, show M.XAx H (0+1) x = 0 from ite_eq_left le_rfl, mul_zero]
      exact hasDerivAt_const _ _
    | succ m => exact ⟨h0 m x, hd m x⟩
  refine ⟨?_, (((e1.sub e2).add e3.2).add (hd (n+1) x)).congr_deriv ?_⟩
  · change h.U x (((n+1:ℕ):ℝ) * h.t - 0) - h.U x (((n+1:ℕ):ℝ) * h.t + 0) + I (n+1) x 0 + I (n+1+2) x 0 = 0
    rw [e3.1, h0 (n+1) x, sub_zero, add_zero, add_zero, add_zero, sub_self]
  · have h3 := X_psi C n x
    rw [← h.A_row n]
    linear_combination π * h3

theorem ULine_even (x u : ℝ) : ULine x (-u) = ULine x u := by rw [ULine_eq, ULine_eq, neg_sq]

theorem UCirc_even (x : Circ) (u : ℝ) : UCirc x (-u) = UCirc x u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change UCirc (x : Circ) (-u) = UCirc (x : Circ) u
  rw [UCirc_coe, UCirc_coe, USin_eq, USin_eq, Real.cosh_neg]

/-- **Δ = 1.**  The exponent of |Ψ_U|, log|φ(x+i(y-j))| - log|φ(x+i(y+j))| + I_j + I_{j+2} with φ(w) = w/2, has the derivative
-2πT_j(x) at y = 0; it is zero there by `psA_deriv`.  The functions I_n are zero at y = 0 with the normal derivatives πX_n of
(3.16), (4.14). -/
theorem psi_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.log ‖((x:ℂ) + (y - (n+1:ℕ) : ℝ) * Complex.I) / 2‖ - Real.log ‖((x:ℂ) + (y + (n+1:ℕ) : ℝ) * Complex.I) / 2‖ +
      I (n+1) x y + I (n+3) x y) (-(2 * π * T (n+1) x)) 0 := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have hC := comp_solution lineModel hl hT
  have h2 := (psA_deriv lineHeights hC h1 h0 hd n x).2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change ULine x (y - (n+1:ℕ)) - ULine x (y + (n+1:ℕ)) + _ + _ = ULine x (((n+1:ℕ):ℝ) * 1 - y) - ULine x (((n+1:ℕ):ℝ) * 1 + y) + _ + _
  rw [mul_one, ← ULine_even x (y - _), neg_sub, add_comm y]

/-- **Δ > 1.**  The same on the circle, with φ(w) = sin(w/2) and t = arcosh Δ. -/
theorem psi_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (h0 : ∀ n x, I (n+2) x 0 = 0)
    (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => Real.log ‖Complex.sin (((x:ℂ) + (y - (n+1:ℕ) * Real.arcosh Δ : ℝ) * Complex.I) / 2)‖ -
      Real.log ‖Complex.sin (((x:ℂ) + (y + (n+1:ℕ) * Real.arcosh Δ : ℝ) * Complex.I) / 2)‖ + I (n+1) (x : Circ) y + I (n+3) (x : Circ) y)
      (-(2 * π * T (n+1) (x : Circ))) 0 := by
  have hC := comp_solution (circleModel Δ hΔ) hl hT
  have h2 := (psA_deriv (circHeights Δ hΔ) hC h1 h0 hd n (x : Circ)).2
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  change UCirc (x : Circ) (y - (n+1:ℕ) * Real.arcosh Δ) - UCirc (x : Circ) (y + (n+1:ℕ) * Real.arcosh Δ) + _ + _ =
    UCirc (x : Circ) (((n+1:ℕ):ℝ) * Real.arcosh Δ - y) - UCirc (x : Circ) (((n+1:ℕ):ℝ) * Real.arcosh Δ + y) + _ + _
  rw [← UCirc_even _ (y - _), neg_sub, add_comm y]

#print axioms X_psi
#print axioms psi_isotropic
#print axioms psi_easyAxis
#print axioms Ang.psi_ordinary
#print axioms Ang.psi_terminal
#print axioms Ang.X_cross
end XXZ.AnnalsGibbs.TBA.Axis
end
