import AnnalsGibbs.ClaudeTBATerm
import AnnalsGibbs.ClaudeTBAThmR
import Mathlib.Analysis.Analytic.Order

/-!
The right side of (5.24), (s/2) ∫ W(x) tanh(s(w̃-x)/2) dx with W = T - ρ₊ - ρ₋ in the terminal row and w̃ = w - iπ: it is real
analytic in b, holomorphic in w̃ on |Im w̃| < π/s, equal to the response of the terminal equation on the real line, and has the limits
∓ P_z at ±∞.  If a function has the regularity stated at the end of the proof of (5.24) and the Taylor coefficients (5.25) at
b = 0, then it is this one.  Hence Theorem A(i) at rational angles holds with (5.25) as input in place of (5.24).
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {J : ℕ}

/-- W = T - ρ₊ - ρ₋ in the terminal row. -/
def WE (α : ℝ) (J : ℕ) (b z x : ℝ) : ℝ := TE α b z J x - rhoE J α b z J x - tauE J α b z x

/-- The right side of (5.24) at w̃ = w - iπ. -/
def oddP (α : ℝ) (J : ℕ) (b z : ℝ) (w : ℂ) : ℂ :=
  ((per α J / 2 : ℝ) : ℂ) * ∫ x : ℝ, (WE α J b z x : ℂ) * Complex.tanh (per α J * (w - x) / 2)

theorem WE_eq (α : ℝ) (J : ℕ) (b z x : ℝ) : WE α J b z x =
    (tot α b z J).fn x * (1 - thp α z J (lE α b z J x) - thm α z J (lE α b z J x)) := by
  have h : thE J α b z J x = thp α z J (lE α b z J x) := ite_eq_left rfl
  simp only [WE, TE, rhoE, tauE, h, ENat.toNat_natCast]; ring

theorem WE_int (hL : IsLen α J) (b z : ℝ) : Integrable (WE α J b z) := by
  have C := eqComp hL b z
  have hJ : 1 ≤ J := (hL.last J rfl).1
  exact ((C.int_T J hJ le_rfl).sub (C.int_ρ J hJ le_rfl)).sub (C.int_τ J rfl)

theorem per_pos (α : ℝ) (J : ℕ) : 0 < per α J := by
  have h1 : 1 ≤ (row α J).v := v_pos α J
  have h2 : (1:ℝ) ≤ (row α J).v := by exact_mod_cast h1
  have h3 : (0:ℝ) ≤ (row α J).u := Nat.cast_nonneg _
  unfold per; linarith

/-! ### Analyticity in b -/

/-- On a finite table the solution is the analytic family of Lemma 4.5. -/
theorem sol_eq (hC : Complete α J) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ J) :
    dev α b z j = Sys.rowL j (hC.toAdm.W (b, z)) ∧ tot α b z j = Sys.rowL j (hC.toAdm.T (b, z)) := by
  have hL := hC.isLen
  have hP := planeSol hL.pos hL.le_half b z
  rw [← hL.eq_len] at hP
  have hs : PlaneSolAE α J b z (fun j x => lP0 α z j + (dev α b z j).fn x)
      (fun j x => (tot α b z j).fn x) (fun j x => (hole α b z j).fn x) := by
    refine ⟨fun i _ _ => ?_, fun i _ _ => LL.of_bdd _, fun i a b => Eventually.of_forall (hP.nl i a b),
      fun i a b => Eventually.of_forall (hP.lin i a b), fun i a b => Eventually.of_forall (hP.hole i a b)⟩
    have e : (fun x => lP0 α z i + (dev α b z i).fn x - lP0 α z i) = (dev α b z i).fn := funext fun x => add_sub_cancel_left _ _
    rw [e]; exact LL.of_bdd _
  obtain ⟨a1, a2, _⟩ := hC.unique hs h1 h3
  have eqv : ∀ {f g : BInt}, (∀ᵐ x, f.fn x = g.fn x) → f = g := fun {f g} h =>
    BInt.ext (DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume (map_continuous f.fn) (map_continuous g.fn)).1 h))
  refine ⟨eqv ?_, eqv a2⟩
  filter_upwards [a1] with x hx
  exact add_left_cancel hx

/-- W as an element of L¹ ∩ C_b: W = -2 sinh γ e^{l-h} T. -/
def WB (hC : Complete α J) (z b : ℝ) : BInt :=
  (-2 * Real.sinh ((row α J).gam z) * Real.exp (lP0 α z J - (row α J).refH z)) •
    mulE (expB (hC.toAdm.W (b, z) ⟨J-1, by have := hC.one_le; omega⟩ - hC.toAdm.Y (b, z) ⟨J-1, by have := hC.one_le; omega⟩))
      (hC.toAdm.T (b, z) ⟨J-1, by have := hC.one_le; omega⟩)

theorem WB_fn (hC : Complete α J) (z b x : ℝ) : (WB hC z b).fn x = WE α J b z x := by
  have hJ := hC.one_le
  obtain ⟨e1, e2⟩ := sol_eq hC b z hJ le_rfl
  rw [Sys.rowL_of _ hJ le_rfl] at e1 e2
  have h1 := (tableSys hC.toAdm).F_row ((tableSys hC.toAdm).sol_spec (z, ampl α b • Sys.e₁ J (srcE hC.pos))) ⟨J-1, by omega⟩ x
  have h2 : (hC.toAdm.Y (b, z) ⟨J-1, by omega⟩).fn x = phi (wt₁ α J z) (wt₂ α J z) ((dev α b z J).fn x) := by
    have e3 : min (J - 1 + 1) J = J := by omega
    rw [e1]
    have h4 : ∀ i, i = J → phi (wt₁ α i z) (wt₂ α i z) = phi (wt₁ α J z) (wt₂ α J z) := fun i hi => by rw [hi]
    exact h1.trans (congrFun (h4 _ e3) _)
  have h3 := hP_eq α z hJ (lE α b z J x)
  rw [show lE α b z J x - lP0 α z J = (dev α b z J).fn x by rw [lE_apply]; ring, ← h2] at h3
  have hd : (row α J).d = 0 := hC.d_last
  unfold hP at h3
  rw [ite_eq_left hd] at h3
  have hp : 0 < 1 + 2 * Real.cosh ((row α J).gam z) * Real.exp (lE α b z J x) + Real.exp (2 * lE α b z J x) := by
    have := Real.cosh_pos ((row α J).gam z)
    positivity
  have h5 : Real.exp (lE α b z J x) / (1 + 2 * Real.cosh ((row α J).gam z) * Real.exp (lE α b z J x) + Real.exp (2 * lE α b z J x)) =
      Real.exp (lP0 α z J - (row α J).refH z) * Real.exp ((dev α b z J).fn x - (hC.toAdm.Y (b, z) ⟨J-1, by omega⟩).fn x) := by
    have h6 := Real.exp_log hp
    rw [h3] at h6
    rw [← Real.exp_add, ← h6, ← Real.exp_sub, lE_apply]
    congr 1; ring
  rw [WE_eq]
  unfold thp thm
  rw [← terminal_odd, mul_div_assoc, h5]
  change (-2 * Real.sinh ((row α J).gam z) * Real.exp (lP0 α z J - (row α J).refH z)) * (mulE _ _).fn x = _
  rw [mulE_apply, expB_apply, ← e2]
  change _ * (Real.exp ((hC.toAdm.W (b, z) ⟨J-1, by omega⟩).fn x - (hC.toAdm.Y (b, z) ⟨J-1, by omega⟩).fn x) * _) = _
  rw [e1]
  ring

open scoped ContDiff in
theorem expB_contDiff : ContDiff ℝ ω expB := by
  unfold expB
  exact contDiff_const.add (BInt.incl.contDiff.comp ex_contDiff)

open scoped ContDiff in
theorem WB_contDiff (hC : Complete α J) (z : ℝ) : ContDiff ℝ ω (WB hC z) := by
  have hb : ContDiff ℝ ω fun b : ℝ => (b, z) := contDiff_id.prodMk contDiff_const
  have h1 := (hC.toAdm.W_contDiff ⟨J-1, by have := hC.one_le; omega⟩).comp hb
  have h2 := (hC.toAdm.T_contDiff ⟨J-1, by have := hC.one_le; omega⟩).comp hb
  have h3 : ContDiff ℝ ω fun b : ℝ => hC.toAdm.Y (b, z) ⟨J-1, by have := hC.one_le; omega⟩ :=
    (Sys.proj_contDiff _).comp (((tableSys hC.toAdm).dh_contDiff _).comp ((ampl_contDiff α).comp hb))
  exact (((mulE.contDiff.comp (expB_contDiff.comp (h1.sub h3))).clm_apply h2)).const_smul _

/-- f ↦ ∫ f g for a bounded measurable g. -/
theorem exists_functional {g : ℝ → ℂ} (hg : AEStronglyMeasurable g volume) {C : ℝ} (hC : ∀ x, ‖g x‖ ≤ C) :
    ∃ L : BInt →L[ℝ] ℂ, ∀ f : BInt, L f = ∫ x, (f.fn x : ℂ) * g x := by
  have hi : ∀ f : BInt, Integrable fun x => (f.fn x : ℂ) * g x := fun f =>
    f.integrable.ofReal.mul_bdd (c := C) hg (ae_of_all _ hC)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  refine ⟨LinearMap.mkContinuous
    { toFun := fun f => ∫ x, (f.fn x : ℂ) * g x
      map_add' := fun f f' => ?_
      map_smul' := fun c f => ?_ } C fun f => ?_, fun f => rfl⟩
  · rw [← integral_add (hi f) (hi f')]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (((f.fn x + f'.fn x : ℝ)) : ℂ) * g x = _
    push_cast; ring
  · change _ = (c : ℝ) • _
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (((c * f.fn x : ℝ)) : ℂ) * g x = c • _
    rw [Complex.real_smul]; push_cast; ring
  · change ‖∫ x, (f.fn x : ℂ) * g x‖ ≤ C * ‖f‖
    calc _ ≤ ∫ x, ‖(f.fn x : ℂ) * g x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ x, |f.fn x| * C := by
          refine integral_mono (hi f).norm (f.integrable.abs.mul_const C) fun x => ?_
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg _)
      _ = (∫ x, |f.fn x|) * C := integral_mul_const _ _
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_of_nonneg_left f.integral_abs_le hC0

theorem arg_eq (s : ℝ) (w : ℂ) (x : ℝ) :
    (s:ℂ) * (w - x) / 2 = ((s*(w.re-x)/2 : ℝ) : ℂ) + ((s*w.im/2 : ℝ) : ℂ) * Complex.I := by
  nth_rewrite 1 [← Complex.re_add_im w]
  push_cast; ring

theorem half_lt {s : ℝ} (hs : 0 < s) {y : ℝ} (hy : |y| < π / s) : |s * y / 2| < π / 2 := by
  rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
  have := (lt_div_iff₀ hs).1 hy
  linarith

theorem tanh_shift_cont {s : ℝ} (hs : 0 < s) {w : ℂ} (hw : |w.im| < π / s) :
    Continuous fun x : ℝ => Complex.tanh ((s:ℂ) * (w - x) / 2) := by
  have e : (fun x : ℝ => Complex.tanh ((s:ℂ) * (w - x) / 2)) = fun x : ℝ =>
      Complex.sinh ((s:ℂ) * (w - x) / 2) / Complex.cosh ((s:ℂ) * (w - x) / 2) := funext fun x => Complex.tanh_eq_sinh_div_cosh _
  rw [e]
  have c1 : Continuous fun x : ℝ => (s:ℂ) * (w - x) / 2 := by fun_prop
  refine (Complex.continuous_sinh.comp c1).div (Complex.continuous_cosh.comp c1) fun x hx => ?_
  have h6 : Complex.cosh ((s:ℂ) * (w - x) / 2) = 0 := hx
  have h2 := Ang.cosh_sq_norm (s*(w.re-x)/2) (s*w.im/2)
  rw [← arg_eq, h6, map_zero] at h2
  have h3 : 0 < Real.cos (s*w.im/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 (half_lt hs hw))
  have h4 := Real.one_le_cosh (2 * (s*(w.re-x)/2))
  have h5 := Real.cos_two_mul (s*w.im/2)
  nlinarith

/-- The right side of (5.24) is real analytic in b. -/
theorem oddP_analytic (hC : Complete α J) (z : ℝ) {w : ℂ} (hw : |w.im| < π / per α J) :
    AnalyticOnNhd ℝ (fun b => oddP α J b z w) univ := by
  have hs := per_pos α J
  obtain ⟨L, hL⟩ := exists_functional (g := fun x : ℝ => Complex.tanh ((per α J:ℂ) * (w - x) / 2))
    (tanh_shift_cont hs hw).aestronglyMeasurable (C := 1 / Real.cos (per α J * w.im / 2)) fun x => by
      rw [arg_eq]; exact Ang.tanh_bdd (half_lt hs hw) _
  have e : (fun b => oddP α J b z w) = fun b => ((per α J / 2 : ℝ) : ℂ) * L (WB hC z b) := by
    funext b
    rw [hL]
    unfold oddP
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [WB_fn]
  rw [e]
  exact (contDiff_const.mul (L.contDiff.comp (WB_contDiff hC z))).analyticOnNhd

/-! ### Holomorphy in w -/

theorem cosh_ge {s : ℝ} {w : ℂ} (hw : |s * w.im / 2| < π / 2) (x : ℝ) :
    Real.cos (s * w.im / 2) ≤ ‖Complex.cosh ((s:ℂ) * (w - x) / 2)‖ := by
  have h3 : 0 < Real.cos (s*w.im/2) := Real.cos_pos_of_mem_Ioo (abs_lt.1 hw)
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [arg_eq, ← Complex.normSq_eq_norm_sq, Ang.cosh_sq_norm, Real.cos_two_mul]
  linarith [Real.one_le_cosh (2 * (s*(w.re-x)/2))]

theorem tanh_deriv {s : ℝ} {w : ℂ} (x : ℝ) (h : Complex.cosh ((s:ℂ) * (w - x) / 2) ≠ 0) :
    HasDerivAt (fun w : ℂ => Complex.tanh ((s:ℂ) * (w - x) / 2)) ((s:ℂ)/2 / Complex.cosh ((s:ℂ) * (w - x) / 2) ^ 2) w := by
  have e : (fun w : ℂ => Complex.tanh ((s:ℂ) * (w - x) / 2)) = fun w : ℂ =>
      Complex.sinh ((s:ℂ) * (w - x) / 2) / Complex.cosh ((s:ℂ) * (w - x) / 2) := funext fun x => Complex.tanh_eq_sinh_div_cosh _
  have h1 : HasDerivAt (fun w : ℂ => (s:ℂ) * (w - x) / 2) ((s:ℂ)/2) w := by
    simpa using (((hasDerivAt_id w).sub_const (x:ℂ)).const_mul (s:ℂ)).div_const 2
  rw [e]
  convert (h1.csinh).div (h1.ccosh) h using 1
  have h2 := Complex.cosh_sq_sub_sinh_sq ((s:ℂ) * (w - x) / 2)
  rw [div_eq_div_iff (pow_ne_zero 2 h) (pow_ne_zero 2 h)]
  linear_combination (-(s:ℂ)/2 * Complex.cosh ((s:ℂ) * (w - x) / 2) ^ 2) * h2

theorem cosh_strip {s : ℝ} (hs : 0 < s) {Y : ℝ} (hY0 : 0 ≤ Y) (hY : Y < π / s) :
    0 < Real.cos (s * Y / 2) ∧ ∀ w : ℂ, |w.im| < Y → ∀ x : ℝ, Real.cos (s * Y / 2) ≤ ‖Complex.cosh ((s:ℂ) * (w - x) / 2)‖ := by
  have h1 := half_lt hs (show |Y| < π / s by rwa [abs_of_nonneg hY0])
  refine ⟨Real.cos_pos_of_mem_Ioo (abs_lt.1 h1), fun w hw x => le_trans ?_ (cosh_ge (half_lt hs (hw.trans hY)) x)⟩
  rw [← Real.cos_abs (s * w.im / 2)]
  refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
  · linarith [(abs_lt.1 h1).2, Real.pi_pos]
  · rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
    gcongr

theorem kernel_bound {s c : ℝ} (hs : 0 < s) (hc : 0 < c) {C : ℂ} (h : c ≤ ‖C‖) : ‖(s:ℂ)/2 / C ^ 2‖ ≤ s/2 / c ^ 2 := by
  rw [norm_div, norm_pow]
  have h1 : ‖(s:ℂ)/2‖ = s/2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]; norm_num
  rw [h1]
  gcongr

theorem div_cont {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) (a : ℂ) : Continuous fun x => a / f x := continuous_const.div hf h

theorem sq_cont {f : ℝ → ℂ} (hf : Continuous f) : Continuous fun x => f x ^ 2 := hf.pow 2

theorem sq_ne {f : ℝ → ℂ} (h : ∀ x, f x ≠ 0) : ∀ x, f x ^ 2 ≠ 0 := fun x => pow_ne_zero 2 (h x)

theorem div_sq_cont {f : ℝ → ℂ} (hf : Continuous f) (h : ∀ x, f x ≠ 0) (a : ℂ) : Continuous fun x => a / f x ^ 2 :=
  div_cont (sq_cont hf) (sq_ne h) a

/-- ∫ W K_w is holomorphic in w if K_w is holomorphic in w and K_w, ∂_w K_w are bounded and continuous in x. -/
theorem param_holo {W : ℝ → ℝ} (hW : Integrable W) {K K' : ℂ → ℝ → ℂ} {U : Set ℂ} (hU : IsOpen U) {C C' : ℝ}
    (hK : ∀ w ∈ U, Continuous (K w)) (hK' : ∀ w ∈ U, Continuous (K' w)) (hb : ∀ w ∈ U, ∀ x, ‖K w x‖ ≤ C)
    (hb' : ∀ w ∈ U, ∀ x, ‖K' w x‖ ≤ C') (hd : ∀ w ∈ U, ∀ x, HasDerivAt (fun w => K w x) (K' w x) w) {w₀ : ℂ} (hw₀ : w₀ ∈ U) :
    DifferentiableAt ℂ (fun w => ∫ x, (W x : ℂ) * K w x) w₀ := by
  have h1 : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (fun x : ℝ => (W x : ℂ) * K w x) volume := by
    filter_upwards [hU.mem_nhds hw₀] with w hw
    exact hW.ofReal.aestronglyMeasurable.mul (hK w hw).aestronglyMeasurable
  have h2 : Integrable (fun x : ℝ => (W x : ℂ) * K w₀ x) volume :=
    hW.ofReal.mul_bdd (c := C) (hK w₀ hw₀).aestronglyMeasurable (ae_of_all _ (hb w₀ hw₀))
  have h3 : AEStronglyMeasurable (fun x : ℝ => (W x : ℂ) * K' w₀ x) volume :=
    hW.ofReal.aestronglyMeasurable.mul (hK' w₀ hw₀).aestronglyMeasurable
  have h4 : ∀ᵐ x : ℝ, ∀ w ∈ U, ‖(W x : ℂ) * K' w x‖ ≤ |W x| * C' := ae_of_all _ fun x w hw => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb' w hw x) (abs_nonneg _)
  have h5 : Integrable (fun x => |W x| * C') volume := hW.abs.mul_const C'
  have h6 : ∀ᵐ x : ℝ, ∀ w ∈ U, HasDerivAt (fun w : ℂ => (W x : ℂ) * K w x) ((W x : ℂ) * K' w x) w := by
    refine ae_of_all _ fun x w hw => ?_
    exact HasDerivAt.const_mul (W x : ℂ) (hd w hw x)
  have h7 := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (μ := volume) (F := fun (w : ℂ) (x : ℝ) => (W x : ℂ) * K w x)
    (F' := fun (w : ℂ) (x : ℝ) => (W x : ℂ) * K' w x) (bound := fun x => |W x| * C') (hU.mem_nhds hw₀) h1 h2 h3 h4 h5 h6
  have h8 := h7.2
  exact h8.differentiableAt

/-- ∫ W(x) tanh(s(w-x)/2) dx is holomorphic on |Im w| < π/s. -/
theorem tanh_holo {s : ℝ} (hs : 0 < s) {W : ℝ → ℝ} (hW : Integrable W) :
    DifferentiableOn ℂ (fun w : ℂ => ∫ x : ℝ, (W x : ℂ) * Complex.tanh ((s:ℂ) * (w - x) / 2)) {w | |w.im| < π / s} := by
  intro w₀ hw₀
  obtain ⟨Y, hY1, hY2⟩ := exists_between (show |w₀.im| < π / s from hw₀)
  obtain ⟨hc, hge⟩ := cosh_strip hs ((abs_nonneg _).trans hY1.le) hY2
  have ho : IsOpen {w : ℂ | |w.im| < Y} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hne : ∀ w : ℂ, |w.im| < Y → ∀ x : ℝ, Complex.cosh ((s:ℂ) * (w - x) / 2) ≠ 0 := fun w hw x h0 => by
    have := hge w hw x
    rw [h0, norm_zero] at this
    linarith
  have c1 : ∀ w : ℂ, Continuous fun x : ℝ => Complex.cosh ((s:ℂ) * (w - x) / 2) := fun w =>
    Complex.continuous_cosh.comp (by fun_prop)
  have hcos : ∀ w : ℂ, |w.im| < Y → Real.cos (s * Y / 2) ≤ Real.cos (s * w.im / 2) := fun w hw => by
    have h1 := half_lt hs (show |Y| < π / s by rwa [abs_of_nonneg ((abs_nonneg _).trans hY1.le)])
    rw [← Real.cos_abs (s * w.im / 2)]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) ?_ ?_
    · linarith [(abs_lt.1 h1).2, Real.pi_pos]
    · rw [abs_div, abs_mul, abs_of_pos hs, abs_two]
      gcongr
  exact (param_holo (K := fun (w : ℂ) (x : ℝ) => Complex.tanh ((s:ℂ) * (w - x) / 2))
    (K' := fun (w : ℂ) (x : ℝ) => (s:ℂ)/2 / Complex.cosh ((s:ℂ) * (w - x) / 2) ^ 2) (C := 1 / Real.cos (s * Y / 2))
    (C' := s/2 / Real.cos (s * Y / 2) ^ 2) hW ho (fun w hw => tanh_shift_cont hs (lt_trans hw hY2))
    (fun w hw => div_sq_cont (c1 w) (hne w hw) _) (fun w hw x => by
      rw [arg_eq]
      exact (Ang.tanh_bdd (half_lt hs (lt_trans hw hY2)) _).trans (one_div_le_one_div_of_le hc (hcos w hw)))
    (fun w hw x => kernel_bound hs hc (hge w hw x)) (fun w hw x => tanh_deriv x (hne w hw x)) hY1).differentiableWithinAt

/-- The right side of (5.24) is holomorphic on |Im w̃| < π/s. -/
theorem oddP_holo (hL : IsLen α J) (b z : ℝ) : DifferentiableOn ℂ (oddP α J b z) {w | |w.im| < π / per α J} :=
  (tanh_holo (per_pos α J) (WE_int hL b z)).const_mul _

/-! ### Values on the real line -/

/-- On the real line (5.24) has real values. -/
theorem oddP_real (α : ℝ) (J : ℕ) (b z X : ℝ) : oddP α J b z X =
    ((per α J / 2 * ∫ x, WE α J b z x * Real.tanh (per α J * (X - x) / 2) : ℝ) : ℂ) := by
  unfold oddP
  rw [Complex.ofReal_mul, ← integral_complex_ofReal]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only
  push_cast
  rfl

/-- The right side of (5.24) on the real line is the response (s_α * δh_1)(0) of the terminal equation. -/
theorem oddP_response (h : Complete α J) (b z X : ℝ) {dl dh : ℕ → ℝ →ᵇ ℝ}
    (hs : ∀ j, 1 ≤ j → j ≤ J → (∀ x, dl j x = KP α J (fun i y => dh i y) j x) ∧
      ∀ x, dh j x = qP α z j (lE α b z j x) * dl j x + if j = J then Bst α J b z X x else 0) :
    oddP α J b z X = ((conv (sP α) (dh 1) 0 : ℝ) : ℂ) := by
  obtain ⟨dl₀, dh₀, _, h2, _, h4⟩ := terminal_response h b z X
  rw [(h2 dl dh hs 1 le_rfl h.one_le).2, h4, oddP_real]
  rfl

theorem WE_mass (hL : IsLen α J) (b : ℝ) {z p : ℝ} (hp : HasDerivAt (fun z => Pr α b z) p z) :
    per α J / 2 * ∫ x, WE α J b z x = -p := by
  have h1 := nuE_terminal hL b z
  rw [(hasDerivAt_Pr_z hL b z).unique hp] at h1
  have h2 : ∫ x, WE α J b z x = -∫ x, (tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [WE_eq]; ring
  unfold per
  rw [h2]
  linear_combination h1

theorem tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ => Real.exp (-(2*x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have h2 : Real.tanh = fun x : ℝ => (1 - Real.exp (-(2*x))) / (1 + Real.exp (-(2*x))) := funext fun x => by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, show -(2*x) = -x + -x by ring, Real.exp_add]
    have h3 := Real.exp_pos x
    have h4 := Real.exp_pos (-x)
    have h5 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [div_div_div_cancel_right₀ two_ne_zero, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (2 * Real.exp (-x)) * h5
  rw [h2]
  have h3 := (tendsto_const_nhds (x := (1:ℝ))).sub h1
  have h4 := (tendsto_const_nhds (x := (1:ℝ))).add h1
  have h5 : Tendsto (fun x : ℝ => (1 - Real.exp (-(2*x))) / (1 + Real.exp (-(2*x)))) atTop (𝓝 ((1 - 0) / (1 + 0))) :=
    h3.div h4 (by norm_num)
  simpa using h5

theorem tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h1 := (tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h1.congr fun x => ?_
  simp [Real.tanh_neg]

/-- The limits D(±∞) = ∓ P_z after (5.24). -/
theorem oddP_lim (hL : IsLen α J) (b : ℝ) {z p : ℝ} (hp : HasDerivAt (fun z => Pr α b z) p z) :
    Tendsto (fun X : ℝ => oddP α J b z X) atTop (𝓝 ((-p : ℝ) : ℂ)) ∧
      Tendsto (fun X : ℝ => oddP α J b z X) atBot (𝓝 ((p : ℝ) : ℂ)) := by
  have hs := per_pos α J
  have hW := WE_int hL b z
  have hm := WE_mass hL b hp
  have hb : ∀ X x : ℝ, ‖WE α J b z x * Real.tanh (per α J * (X - x) / 2)‖ ≤ |WE α J b z x| := fun X x => by
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one _).le
  have hc : ∀ X : ℝ, AEStronglyMeasurable (fun x => WE α J b z x * Real.tanh (per α J * (X - x) / 2)) volume := fun X =>
    hW.aestronglyMeasurable.mul (tanh_cont.comp (by fun_prop)).aestronglyMeasurable
  have key : ∀ {l : Filter ℝ} [l.IsCountablyGenerated] {c : ℝ}, (∀ x : ℝ, Tendsto (fun X : ℝ => Real.tanh (per α J * (X - x) / 2)) l (𝓝 c)) →
      Tendsto (fun X : ℝ => oddP α J b z X) l (𝓝 ((-p * c : ℝ) : ℂ)) := by
    intro l _ c ht
    have h1 : Tendsto (fun X => ∫ x, WE α J b z x * Real.tanh (per α J * (X - x) / 2)) l (𝓝 (∫ x, WE α J b z x * c)) :=
      tendsto_integral_filter_of_dominated_convergence (fun x => |WE α J b z x|) (Eventually.of_forall hc)
        (Eventually.of_forall fun X => ae_of_all _ (hb X)) hW.abs (ae_of_all _ fun x => (ht x).const_mul _)
    simp only [oddP_real]
    refine (Complex.continuous_ofReal.tendsto _).comp ?_
    have h2 := h1.const_mul (per α J / 2)
    rwa [integral_mul_const, ← mul_assoc, hm] at h2
  have hlin : ∀ x : ℝ, (fun X : ℝ => per α J * (X - x) / 2) = fun X => (per α J / 2) * (X + -x) := fun x => funext fun X => by ring
  constructor
  · have := key (l := atTop) (c := 1) fun x => tanh_atTop.comp (by
      rw [hlin]; exact (tendsto_atTop_add_const_right _ _ tendsto_id).const_mul_atTop (by positivity))
    rwa [mul_one] at this
  · have := key (l := atBot) (c := -1) fun x => tanh_atBot.comp (by
      rw [hlin]; exact (tendsto_atBot_add_const_right _ _ tendsto_id).const_mul_atBot (by positivity))
    rwa [mul_neg, mul_one, neg_neg] at this

/-! ### (5.24) from the Taylor coefficients at b = 0 -/

/-- Two real analytic functions with the same derivatives at 0 are equal. -/
theorem eq_of_taylor {f g : ℝ → ℂ} (hf : AnalyticOnNhd ℝ f univ) (hg : AnalyticOnNhd ℝ g univ)
    (h : ∀ n, iteratedDeriv n f 0 = iteratedDeriv n g 0) : f = g := by
  refine hf.eq_of_eventuallyEq hg (z₀ := 0) ?_
  have hf0 := hf 0 (mem_univ _)
  have hg0 := hg 0 (mem_univ _)
  have h1 : analyticOrderAt (f - g) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf0.sub hg0)).2 fun i _ => ?_
    rw [iteratedDeriv_sub hf0.contDiffAt hg0.contDiffAt, h i, sub_self]
  filter_upwards [analyticOrderAt_eq_top.1 h1] with x hx
  exact sub_eq_zero.1 hx

/-- The end of the proof of (5.24).  Let D(b, w̃) be real analytic in b for real w̃ = x₀ ≠ 0, holomorphic in w̃ on |Im w̃| < π/s on each side
of Re w̃ = 0, and let its derivatives in b at b = 0 be those of the response (s_α * δh_1)(0) of the terminal equation, which is (5.25).
Then (5.24) holds for all b and w̃. -/
theorem odd_of_taylor (h : Complete α J) (z : ℝ) {D : ℝ → ℂ → ℂ} {dl dh : ℝ → ℝ → ℕ → ℝ →ᵇ ℝ}
    (hs : ∀ b x₀ : ℝ, x₀ ≠ 0 → ∀ j, 1 ≤ j → j ≤ J → (∀ x, dl b x₀ j x = KP α J (fun i y => dh b x₀ i y) j x) ∧
      ∀ x, dh b x₀ j x = qP α z j (lE α b z j x) * dl b x₀ j x + if j = J then Bst α J b z x₀ x else 0)
    (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J})
    (h525 : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n, iteratedDeriv n (fun b => D b x₀) 0 =
      iteratedDeriv n (fun b => ((conv (sP α) (dh b x₀ 1) 0 : ℝ) : ℂ)) 0)
    (b : ℝ) {w : ℂ} (h0 : w.re ≠ 0) (h1 : |w.im| < π / per α J) : D b w = oddP α J b z w := by
  have hπ : 0 < π / per α J := div_pos Real.pi_pos (per_pos α J)
  -- on the real line
  have key : ∀ x₀ : ℝ, x₀ ≠ 0 → D b x₀ = oddP α J b z x₀ := fun x₀ hx => by
    have e1 : (fun b => ((conv (sP α) (dh b x₀ 1) 0 : ℝ) : ℂ)) = fun b => oddP α J b z x₀ := funext fun b =>
      (oddP_response h b z x₀ (hs b x₀ hx)).symm
    have h2 := h525 x₀ hx
    rw [e1] at h2
    have h3 := oddP_analytic h z (w := (x₀:ℂ)) (by rw [Complex.ofReal_im, abs_zero]; exact hπ)
    exact congrFun (eq_of_taylor (hb x₀ hx) h3 h2) b
  have hstrip : IsOpen {w : ℂ | |w.im| < π / per α J} := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hconv : Convex ℝ {w : ℂ | |w.im| < π / per α J} := by
    have e : {w : ℂ | |w.im| < π / per α J} = Complex.imLm ⁻¹' (Ioo (-(π / per α J)) (π / per α J)) := by
      ext w
      change |w.im| < π / per α J ↔ -(π / per α J) < w.im ∧ w.im < π / per α J
      exact abs_lt
    rw [e]; exact (convex_Ioo _ _).linear_preimage _
  -- on a half strip
  have half : ∀ (U : Set ℂ), IsOpen U → Convex ℝ U → (∀ w ∈ U, w.re ≠ 0 ∧ |w.im| < π / per α J) → ∀ x₁ : ℝ, (x₁ : ℂ) ∈ U →
      ∀ w ∈ U, D b w = oddP α J b z w := by
    intro U hU hUc hUs x₁ hx₁ w hwU
    have a1 : AnalyticOnNhd ℂ (D b) U := ((hw b).mono hUs).analyticOnNhd hU
    have a2 : AnalyticOnNhd ℂ (oddP α J b z) U := ((oddP_holo h.isLen b z).mono fun w hw => (hUs w hw).2).analyticOnNhd hU
    refine a1.eqOn_of_preconnected_of_frequently_eq a2 hUc.isPreconnected hx₁ ?_ hwU
    have h2 : Tendsto (fun n : ℕ => ((x₁ + 1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (x₁ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h3 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        have h4 := (tendsto_const_nhds (x := x₁)).add h3
        rw [add_zero] at h4
        exact (Complex.continuous_ofReal.tendsto _).comp h4
      · intro h5
        have h6 : x₁ + 1 / ((n:ℝ) + 1) = x₁ := Complex.ofReal_injective h5
        have : 0 < 1 / ((n:ℝ) + 1) := by positivity
        linarith
    refine h2.frequently (Eventually.frequently ?_)
    have h7 := (tendsto_nhdsWithin_iff.1 h2).1.eventually (hU.mem_nhds hx₁)
    filter_upwards [h7] with n hn
    refine key _ fun h8 => ?_
    have := (hUs _ hn).1
    rw [Complex.ofReal_re] at this
    exact this h8
  rcases lt_or_gt_of_ne h0 with h2 | h2
  · refine half ({w | |w.im| < π / per α J} ∩ {w | w.re < 0}) (hstrip.inter (isOpen_lt Complex.continuous_re continuous_const))
      (hconv.inter (convex_halfSpace_re_lt 0)) (fun w hw => ⟨hw.2.ne, hw.1⟩) (-1) ⟨?_, ?_⟩ w ⟨h1, h2⟩
    · change |((-1:ℝ):ℂ).im| < _; rw [Complex.ofReal_im, abs_zero]; exact hπ
    · change ((-1:ℝ):ℂ).re < 0; rw [Complex.ofReal_re]; norm_num
  · refine half ({w | |w.im| < π / per α J} ∩ {w | 0 < w.re}) (hstrip.inter (isOpen_lt continuous_const Complex.continuous_re))
      (hconv.inter (convex_halfSpace_re_gt 0)) (fun w hw => ⟨(ne_of_gt hw.2), hw.1⟩) 1 ⟨?_, ?_⟩ w ⟨h1, h2⟩
    · change |((1:ℝ):ℂ).im| < _; rw [Complex.ofReal_im, abs_zero]; exact hπ
    · change 0 < ((1:ℝ):ℂ).re; rw [Complex.ofReal_re]; norm_num

end XXZ.AnnalsGibbs.TBA.Plane

/-! ### Theorem A(i) at rational angles with (5.25) in place of (5.24) -/

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Seg
open scoped LogQuad ENNReal

variable {α : ℝ} {J : ℕ}

/-- U = ∂(ℋ + I_s) of (5.21) at w = x + i(π+y), with ∂ = ∂_x - i∂_y and ℋ(w) = log|φ(w)|. -/
def calU (I : ℝ → ℝ → ℝ) (x y : ℝ) : ℂ :=
  ((deriv (fun x' => Real.log ‖Complex.sinh (wL (x', π + y) / 2)‖ + I x' y) x : ℝ) : ℂ) -
    Complex.I * ((deriv (fun y' => Real.log ‖Complex.sinh (wL (x, π + y') / 2)‖ + I x y') y : ℝ) : ℂ)

theorem calP_odd (α : ℝ) (J : ℕ) (b z : ℝ) (I : ℝ → ℝ → ℝ) (x y : ℝ) :
    calP ((row α J).u + (row α J).v : ℕ) I (fun x => TE α b z J x - rhoE J α b z J x - tauE J α b z x) x y =
      (1/2 : ℂ) * (calU I x y - oddP α J b z (wL (x, y))) := by
  have e : ((((row α J).u + (row α J).v : ℕ) : ℝ)) = per α J := by unfold per; push_cast; rfl
  unfold calP calU oddP
  rw [e]
  rfl

theorem LimitDp_congr {t : ℝ} {Pc Pc' : ℝ → ℝ → ℂ} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {N : ℕ → ℝ}
    {Q : ∀ L, Ω L → ℂ → ℂ} (h : ∀ x y, |y| < t → x ≠ 0 → Pc x y = Pc' x y) (h1 : LimitDp α t Pc P N Q) : LimitDp α t Pc' P N Q := by
  intro K hK hKs ε hε
  refine (h1 K hK hKs ε hε).congr fun L => lintegral_congr fun ω => ?_
  congr 1
  unfold FailD
  ext p
  constructor
  · rintro ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    rwa [← h p.1 p.2 (hKs p h2).1 (hKs p h2).2]
  · rintro ⟨h2, h3⟩
    refine ⟨h2, ?_⟩
    rwa [h p.1 p.2 (hKs p h2).1 (hKs p h2).2]

theorem strip_width (hJ : Complete α J) : π * (row α J).c = π / per α J := by
  have h1 := (last_pair hJ).1
  have h2 : (row α J).A = (row α J).c := sub_eq_zero.1 hJ.d_last
  rw [← h2, h1]
  unfold per
  push_cast; ring

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- Theorem A(i) at rational angles 0 < α ≤ 1/2 from (3.15), (5.23) with 𝒫 = (U + μ_s - μ_0)/2 as in (5.21), and (5.25).
D(b, w̃) stands for μ_0 - μ_s at w = w̃ + iπ and the field z; `h525` is (5.25) with the response of the terminal equation on its right side. -/
theorem thmA_rational_taylor (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {D : ℝ → ℂ → ℂ}
    (h523 : LimitDp α (π * (row α J).c) (fun x y => (1/2 : ℂ) * (calU (I J) x y - D b (wL (x, y)))) P
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω))
    {dl dh : ℝ → ℝ → ℕ → BoundedContinuousFunction ℝ ℝ}
    (hs : ∀ b x₀ : ℝ, x₀ ≠ 0 → ∀ j, 1 ≤ j → j ≤ J → (∀ x, dl b x₀ j x = KP α J (fun i y => dh b x₀ i y) j x) ∧
      ∀ x, dh b x₀ j x = qP α z j (lE α b z j x) * dl b x₀ j x + if j = J then Bst α J b z x₀ x else 0)
    (hb : ∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ)
    (hw : ∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J})
    (h525 : ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n, iteratedDeriv n (fun b => D b x₀) 0 =
      iteratedDeriv n (fun b => ((Plane.conv (sP α) (dh b x₀ 1) 0 : ℝ) : ℂ)) 0) :
    (∑ j ∈ Finset.range J, ((row α (j+1)).u : ℝ) * ∫ x, rhoE J α b z (j+1) x) + ((row α J).v : ℝ) * ∫ x, tauE J α b z x = ν ∧
    (∀ i : Bool, ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α J (rhoE J α b z) (tauE J α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  refine thmA_rational P hJ hd hI hI0 hId e r hr hν h315 (LimitDp_congr (fun x y hy hx => ?_) h523)
  rw [calP_odd, odd_of_taylor hJ z hs hb hw h525 b (w := wL (x, y)) (by rw [wL_re]; exact hx) (by
    rw [strip_width hJ] at hy
    have : (wL (x, y)).im = y := by simp [wL]
    rwa [this])]

end XXZ.AnnalsGibbs.TBA.Ang

namespace XXZ.AnnalsGibbs.TBA.Plane
#print axioms oddP_analytic
#print axioms oddP_holo
#print axioms oddP_lim
#print axioms odd_of_taylor
#print axioms Ang.thmA_rational_taylor
end XXZ.AnnalsGibbs.TBA.Plane
end
