import AnnalsGibbs.ClaudeTBATayP2
import AnnalsGibbs.ClaudeTBAElimP

/-!
The elimination at a rational angle as a relation between bounded continuous functions (08_easyplane.tex:223-320).

For one pair the contributions R_j, B_j of the removed factors, as functions of the row and of the rapidity, are differentiable in
the displacement in the uniform norm, with the derivatives (4.30).  For a finite family of pairs the exact relations of
`elimination_plane` become x = 𝒦Φ(x) + Σ_ν S_ν(λ_ν) for x = δl, and δl → 0 uniformly as λ → 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction Metric
open scoped Topology Real Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane.Tay
open Src Taylor
open Column (LogLe log_div_self)

/-! ### The contributions of one pair in the uniform norm -/

section Pair
variable {α : ℝ} {J : ℕ}

theorem sites_lam (α : ℝ) (z : ℂ) (n : ℕ) (θ : ℝ) : Differentiable ℂ fun lam => sites α z lam n θ := by
  unfold sites Column.two
  exact ((Column.Qs_diff phiH_diff _).comp (by fun_prop)).mul ((Column.Qs_diff phiH_diff _).comp (by fun_prop))

theorem restR_lam (α : ℝ) (k j : ℕ) (z : ℂ) : Differentiable ℂ (restR α k j z) := by
  unfold restR
  split_ifs
  · exact (sites_lam _ _ _ _).mul (sites_lam _ _ _ _)
  · exact (sites_lam _ _ _ _).mul (sites_lam _ _ _ _)
  · exact differentiable_const _

theorem restB_lam (α : ℝ) (N : ℕ∞) (k j : ℕ) (z : ℂ) : Differentiable ℂ (restB α N k j z) := by
  unfold restB
  split_ifs
  · exact restR_lam _ _ _ _
  · exact sites_lam _ _ _ _
  · exact differentiable_const _

theorem restN_lam (α : ℝ) (k j : ℕ) (z : ℂ) : Differentiable ℂ (restN α k j z) := by
  unfold restN
  split_ifs
  · exact sites_lam _ _ _ _
  · exact sites_lam _ _ _ _
  · exact differentiable_const _

/-- The logarithm of a quotient of two scalar factors, divided by its value at λ = 0, is continuous in the rapidity, bounded by
one and holomorphic in λ for small λ. -/
theorem quot_good {P Q : ℂ → ℂ → ℂ} (hP : ScalS P) (hQ : ScalS Q) (p1 : ∀ a lam, Differentiable ℂ fun x => P (a - x) lam)
    (p2 : ∀ z, Differentiable ℂ (P z)) (q1 : ∀ a lam, Differentiable ℂ fun x => Q (a - x) lam)
    (q2 : ∀ z, Differentiable ℂ (Q z)) (x₀ : ℝ) : ∀ᶠ lam in 𝓝 (0:ℂ),
      (Continuous fun x : ℝ => Complex.log (P (x₀ - x) lam / Q (x₀ - x) lam / (P (x₀ - x) 0 / Q (x₀ - x) 0))) ∧
        ∀ x : ℝ, ‖Complex.log (P (x₀ - x) lam / Q (x₀ - x) lam / (P (x₀ - x) 0 / Q (x₀ - x) 0))‖ ≤ 1 ∧
          DifferentiableAt ℂ (fun l => Complex.log (P (x₀ - x) l / Q (x₀ - x) l / (P (x₀ - x) 0 / Q (x₀ - x) 0))) lam := by
  filter_upwards [hP.small (1/2) (by norm_num), hQ.small (1/2) (by norm_num)] with lam h1 h2
  have hP0 : ∀ x : ℝ, P (x₀ - x) 0 ≠ 0 := fun x => by have := hP.ne (x₀ - x); rwa [Complex.ofReal_sub] at this
  have hQ0 : ∀ x : ℝ, Q (x₀ - x) 0 ≠ 0 := fun x => by have := hQ.ne (x₀ - x); rwa [Complex.ofReal_sub] at this
  have hQl : ∀ x : ℝ, Q (x₀ - x) lam ≠ 0 := fun x h0 => by
    have h3 := (h2 (x₀ - x)).ne_zero
    rw [Complex.ofReal_sub, h0, zero_div] at h3
    exact h3 rfl
  have key : ∀ x : ℝ, LogLe (P (x₀ - x) lam / Q (x₀ - x) lam / (P (x₀ - x) 0 / Q (x₀ - x) 0)) 1 := fun x => by
    have h3 := (h1 (x₀ - x)).mul (h2 (x₀ - x)).inv
    rw [Complex.ofReal_sub] at h3
    rw [div_div_div_comm, div_eq_mul_inv]
    refine h3.mono ?_
    have := (Fus.wt_mono (by norm_num : (-1:ℝ) ≤ 0) ((x₀:ℂ) - x)).trans (Fus.wt_zero _).le
    linarith
  have cP : ∀ l, Continuous fun x : ℝ => P (x₀ - x) l := fun l => (p1 x₀ l).continuous.comp Complex.continuous_ofReal
  have cQ : ∀ l, Continuous fun x : ℝ => Q (x₀ - x) l := fun l => (q1 x₀ l).continuous.comp Complex.continuous_ofReal
  refine ⟨?_, fun x => ⟨(key x).log_le (by linarith [Real.pi_gt_three]), ?_⟩⟩
  · exact Continuous.clog (((cP _).div (cQ _) hQl).div ((cP _).div (cQ _) hQ0) fun x => div_ne_zero (hP0 x) (hQ0 x))
      fun x => (key x).slit le_rfl
  · exact ((((p2 _) lam).div ((q2 _) lam) (hQl x)).div_const _).clog ((key x).slit le_rfl)

/-- Differentiability in the uniform norm from holomorphy at every point and a common bound; the derivative is that at every
point. -/
theorem toB_deriv {f : ℂ → ℝ → ℂ} (h : ∀ᶠ lam in 𝓝 (0:ℂ), Continuous (f lam) ∧
    ∀ x, ‖f lam x‖ ≤ 1 ∧ DifferentiableAt ℂ (fun l => f l x) lam) {f' : ℝ → ℂ} (h' : ∀ x, HasDerivAt (fun l => f l x) (f' x) 0) :
    ∃ r : ℝ →ᵇ ℂ, HasDerivAt (fun lam => toB (f lam)) r 0 ∧ ∀ x, r x = f' x := by
  obtain ⟨r, hr, h1⟩ := Metric.eventually_nhds_iff_ball.1 h
  have h2 : DifferentiableAt ℂ (fun lam => toB (f lam)) 0 := differentiableAt_toB hr (fun z hz => (h1 z hz).1)
    (fun z hz x => ((h1 z hz).2 x).1) fun x z hz => ((h1 z hz).2 x).2.differentiableWithinAt
  refine ⟨_, h2.hasDerivAt, fun x => ?_⟩
  let A : (ℝ →ᵇ ℂ) →L[ℂ] ℂ := evalCLM ℂ x
  have h4 := HasFDerivAt.comp_hasDerivAt (l := A) (f := fun lam => toB (f lam)) (0:ℂ) A.hasFDerivAt h2.hasDerivAt
  have h3 : HasDerivAt (fun lam => toB (f lam) x) (deriv (fun lam => toB (f lam)) 0 x) 0 := h4
  refine h3.unique ((h' x).congr_of_eventuallyEq ?_)
  filter_upwards [h] with lam hl
  exact toB_apply hl.1 (fun x => (hl.2 x).1) x

/-- R_j of one pair, j = 1, …, J_*, as bounded continuous functions of the rapidity. -/
def RC (α : ℝ) (J k : ℕ) (x₀ : ℝ) (lam : ℂ) : TabC J := fun i => toB fun x : ℝ => Rj α k (i+1) (x₀ - x) lam

/-- B_j of one pair, j = 1, …, J_*, as bounded continuous functions of the rapidity. -/
def BC (α : ℝ) (J k : ℕ) (x₀ : ℝ) (lam : ℂ) : TabC J := fun i => toB fun x : ℝ => Bj α J k (i+1) (x₀ - x) lam

/-- The source (B - 𝒦R, (s_α * R_1)(0)) of one pair of dimension D_k centred at x₀ + iφ_{D_k} with the displacement λ. -/
def srcP (α : ℝ) (J k : ℕ) (x₀ : ℝ) (lam : ℂ) : TabC J × ℂ :=
  (BC α J k x₀ lam - KC α J (RC α J k x₀ lam), ellC α J (RC α J k x₀ lam))

variable (hC : Complete α J) {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ J) (x₀ : ℝ)
include hC hk1 hk2

/-- For small λ the functions R_j, B_j of one pair are continuous in the rapidity, bounded by one and holomorphic in λ. -/
theorem pair_good : ∀ᶠ lam in 𝓝 (0:ℂ), ∀ i : Fin J,
    ((Continuous fun x : ℝ => Rj α k (i+1) (x₀ - x) lam) ∧ ∀ x : ℝ, ‖Rj α k (i+1) (x₀ - x) lam‖ ≤ 1 ∧
      DifferentiableAt ℂ (fun l => Rj α k (i+1) (x₀ - x) l) lam) ∧
    ((Continuous fun x : ℝ => Bj α J k (i+1) (x₀ - x) lam) ∧ ∀ x : ℝ, ‖Bj α J k (i+1) (x₀ - x) lam‖ ≤ 1 ∧
      DifferentiableAt ℂ (fun l => Bj α J k (i+1) (x₀ - x) l) lam) := by
  have hL := hC.isLen
  have k2 : (k:ℕ∞) ≤ J := by exact_mod_cast hk2
  refine Filter.eventually_all.2 fun i => ?_
  have h1 : 1 ≤ (i:ℕ)+1 := by omega
  have h2 : (((i:ℕ)+1 : ℕ) : ℕ∞) ≤ J := by exact_mod_cast i.2
  have r1 := quot_good ScalS.one (ScalS.restR hL hk1 k2 h1 h2) (fun _ _ => differentiable_const _)
    (fun _ => differentiable_const _) (restR_diff k (i+1)) (restR_lam α k (i+1)) x₀
  have r2 := quot_good (ScalS.restN hL hk1 k2 (i+1)) (ScalS.restB hL hk1 k2 h1 h2) (restN_diff k (i+1)) (restN_lam α k (i+1))
    (restB_diff k (i+1)) (restB_lam α J k (i+1)) x₀
  filter_upwards [r1, r2] with lam h3 h4
  simp only [one_div] at h3
  exact ⟨h3, h4⟩

theorem RC_apply : ∀ᶠ lam in 𝓝 (0:ℂ), ∀ (i : Fin J) (x : ℝ), RC α J k x₀ lam i x = Rj α k (i+1) (x₀ - x) lam ∧
    BC α J k x₀ lam i x = Bj α J k (i+1) (x₀ - x) lam := by
  filter_upwards [pair_good hC hk1 hk2 x₀] with lam h i x
  exact ⟨toB_apply (h i).1.1 (fun x => ((h i).1.2 x).1) x, toB_apply (h i).2.1 (fun x => ((h i).2.2 x).1) x⟩

omit hC hk1 hk2 in
theorem RC_zero : RC α J k x₀ 0 = 0 ∧ BC α J k x₀ 0 = 0 := by
  have h0 : ∀ f : ℝ → ℂ, (∀ x, f x = 0) → toB f = 0 := fun f hf => by
    ext x; exact (toB_apply (C := 0) (by rw [funext hf]; exact continuous_const) (fun a => by rw [hf, norm_zero]) x).trans (hf x)
  exact ⟨funext fun i => h0 _ fun x => log_div_self _, funext fun i => h0 _ fun x => log_div_self _⟩

omit hC hk1 hk2 in
theorem srcP_zero : srcP α J k x₀ 0 = 0 := by
  unfold srcP
  rw [(RC_zero x₀).1, (RC_zero x₀).2, map_zero, map_zero, sub_zero]; rfl

/-- R and B are differentiable in the uniform norm with the derivatives iπ r' and iπ B'. -/
theorem hasDerivAt_RC : ∃ r b : TabC J, HasDerivAt (RC α J k x₀) r 0 ∧ HasDerivAt (BC α J k x₀) b 0 ∧
    ∀ i (x : ℝ), r i x = Complex.I * π * (rker α k (i+1) (x₀ - x) : ℝ) ∧
      b i x = Complex.I * π * (bker α k (i+1) (x₀ - x) : ℝ) := by
  have hL := hC.isLen
  have k2 : (k:ℕ∞) ≤ J := by exact_mod_cast hk2
  have h := pair_good hC hk1 hk2 x₀
  have h1 : ∀ i : Fin J, 1 ≤ (i:ℕ)+1 := fun i => by omega
  have h2 : ∀ i : Fin J, (((i:ℕ)+1 : ℕ) : ℕ∞) ≤ J := fun i => by exact_mod_cast i.2
  choose r r1 r2 using fun i : Fin J => toB_deriv (f := fun lam (x:ℝ) => Rj α k (i+1) (x₀ - x) lam)
    (h.mono fun lam hl => (hl i).1) fun x => by
      have := hasDerivAt_Rj hL hk1 k2 (h1 i) (h2 i) (x₀ - x); rw [Complex.ofReal_sub] at this; exact this
  choose b b1 b2 using fun i : Fin J => toB_deriv (f := fun lam (x:ℝ) => Bj α J k (i+1) (x₀ - x) lam)
    (h.mono fun lam hl => (hl i).2) fun x => by
      have := hasDerivAt_Bj hL hk1 k2 (h1 i) (h2 i) (x₀ - x); rw [Complex.ofReal_sub] at this; exact this
  exact ⟨r, b, hasDerivAt_pi.2 r1, hasDerivAt_pi.2 b1, fun i x => ⟨r2 i x, b2 i x⟩⟩

/-- **(4.30) in the uniform norm**: the source of one pair is differentiable at λ = 0, with the derivative iπ a^{(k)}(x₀ - ·) of
B - 𝒦R and iπ (s_α * r'_1)(x₀) of (s_α * R_1)(0). -/
theorem srcP_deriv : ∃ s, HasDerivAt (srcP α J k x₀) s 0 ∧ IsDir α J k x₀ s := by
  have hL := hC.isLen
  have k2 : (k:ℕ∞) ≤ J := by exact_mod_cast hk2
  obtain ⟨r, b, h1, h2, h3⟩ := hasDerivAt_RC hC hk1 hk2 x₀
  have h4 : HasDerivAt (fun lam => KC α J (RC α J k x₀ lam)) (KC α J r) 0 := (KC α J).hasFDerivAt.comp_hasDerivAt (0:ℂ) h1
  have h5 : HasDerivAt (fun lam => ellC α J (RC α J k x₀ lam)) (ellC α J r) 0 := (ellC α J).hasFDerivAt.comp_hasDerivAt (0:ℂ) h1
  refine ⟨(b - KC α J r, ellC α J r), (h2.sub h4).prodMk h5, ?_⟩
  -- r is iπ times a real table
  have hc : ∀ i : Fin J, CI (rker α k (i+1)) := fun i =>
    (ft_rker hL hk1 k2 (show 1 ≤ (i:ℕ)+1 by omega) (by exact_mod_cast i.2) 0).1
  let r₀ : TabC J := fun i => ofB (refl (hc i) x₀)
  have h6 : r = (Complex.I * π) • r₀ := by
    funext i
    ext x
    exact (h3 i x).1
  constructor
  · intro i x
    have hj1 : 1 ≤ (i:ℕ)+1 := by omega
    have hj2 : (i:ℕ)+1 ≤ J := i.2
    have h7 : KC α J r₀ i x = (KP α J (rker α k) (i+1) (x₀ - x) : ℝ) := by
      rw [KC_apply hL r₀ i (f := fun j y => ((rker α k j (x₀ - y) : ℝ) : ℂ)) (fun _ _ => rfl),
        KPc_real hC hj1 hj2 (fun j y => rker α k j (x₀ - y)), KP_refl]
    change b i x - KC α J r i x = _
    rw [h6, map_smul]
    change b i x - (Complex.I * π) * KC α J r₀ i x = _
    rw [h7, (h3 i x).2, source_kernel hL hk1 k2 hj1 (by exact_mod_cast hj2)]
    push_cast; ring
  · change ellC α J r = _
    have h8 : rowC 1 r₀ = ofB (refl (hc ⟨0, hC.one_le⟩) x₀) := rowC_of r₀ le_rfl hC.one_le
    rw [h6, map_smul, ellC_apply, h8, cvC_ofB]
    change (Complex.I * π) * ((cvB (sM α) (refl (hc ⟨0, hC.one_le⟩) x₀) 0 : ℝ) : ℂ) = _
    rw [← conv_sP hC.pos]
    have h9 : conv (sP α) (refl (hc ⟨0, hC.one_le⟩) x₀) 0 = conv (sP α) (rker α k 1) (x₀ - 0) :=
      conv_refl (sP_neg α) (rker α k 1) x₀ 0
    rw [h9, sub_zero]

end Pair

/-! ### The exact relations -/

/-- e^{h_j} at e^{l_j} = e^{l_j⁰} E, for complex E. -/
theorem ehP_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (E : ℂ) : ehP α z j ((Real.exp (lP0 α z j) : ℝ) * E) =
    (Real.exp ((row α j).refH z) : ℝ) * (1 - wt₁ α j z - wt₂ α j z + wt₁ α j z * E + wt₂ α j z * E ^ 2) := by
  have key : ∀ E : ℝ, 0 < E → (if (row α j).d = 0 then 1 + 2 * Real.cosh ((row α j).gam z) * (Real.exp (lP0 α z j) * E) +
      (Real.exp (lP0 α z j) * E) ^ 2 else 1 + Real.exp (lP0 α z j) * E) =
      Real.exp ((row α j).refH z) * (1 - wt₁ α j z - wt₂ α j z + wt₁ α j z * E + wt₂ α j z * E ^ 2) := by
    intro E hE
    have h := exp_shift α z hj (Real.log E)
    have e1 : Real.exp (lP0 α z j + Real.log E) = Real.exp (lP0 α z j) * E := by rw [Real.exp_add, Real.exp_log hE]
    have e2 : Real.exp (2 * (lP0 α z j + Real.log E)) = (Real.exp (lP0 α z j) * E) ^ 2 := by
      rw [two_mul, Real.exp_add, e1, pow_two]
    have e3 : den (wt₁ α j z) (wt₂ α j z) (Real.log E) =
        1 - wt₁ α j z - wt₂ α j z + wt₁ α j z * E + wt₂ α j z * E ^ 2 := by
      unfold den; rw [two_mul (Real.log E), Real.exp_add, Real.exp_log hE, pow_two]
    rw [e1, e2, e3] at h; exact h
  -- both sides are polynomials of degree two in E
  have k1 := key 1 one_pos
  have k2 := key 2 two_pos
  have k3 := key 3 three_pos
  clear key
  unfold ehP
  generalize Real.exp (lP0 α z j) = a at *
  generalize Real.exp ((row α j).refH z) = H at *
  generalize wt₁ α j z = w₁ at *
  generalize wt₂ α j z = w₂ at *
  generalize Real.cosh ((row α j).gam z) = κ at *
  by_cases hd : (row α j).d = 0
  · rw [ite_eq_left hd] at k1 k2 k3 ⊢
    have c1 := congrArg (fun r : ℝ => (r:ℂ)) k1
    have c2 := congrArg (fun r : ℝ => (r:ℂ)) k2
    have c3 := congrArg (fun r : ℝ => (r:ℂ)) k3
    push_cast at c1 c2 c3
    linear_combination ((E-2)*(E-3)/2) * c1 - ((E-1)*(E-3)) * c2 + ((E-1)*(E-2)/2) * c3
  · rw [ite_eq_right hd] at k1 k2 k3 ⊢
    have c1 := congrArg (fun r : ℝ => (r:ℂ)) k1
    have c2 := congrArg (fun r : ℝ => (r:ℂ)) k2
    have c3 := congrArg (fun r : ℝ => (r:ℂ)) k3
    push_cast at c1 c2 c3
    linear_combination ((E-2)*(E-3)/2) * c1 - ((E-1)*(E-3)) * c2 + ((E-1)*(E-2)/2) * c3

/-- δh_j is the function Φ of δl_j. -/
theorem gC_dl (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {q : ℂ} (hq : q ≠ 0) (hq' : ehP α z j q ≠ 0) :
    gC α z j (Complex.log q - (lP0 α z j : ℝ)) = Complex.log (ehP α z j q) - (hP α z j (lP0 α z j) : ℝ) := by
  have ha : ((Real.exp (lP0 α z j) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
  have e1 : Complex.exp (Complex.log q - (lP0 α z j : ℝ)) = q / (Real.exp (lP0 α z j) : ℝ) := by
    rw [Complex.exp_sub, Complex.exp_log hq, Complex.ofReal_exp]
  have h := ehP_shift α z hj (q / (Real.exp (lP0 α z j) : ℝ))
  rw [mul_div_cancel₀ _ ha] at h
  have hD : 1 - (wt₁ α j z : ℂ) - wt₂ α j z + wt₁ α j z * (q / (Real.exp (lP0 α z j) : ℝ)) +
      wt₂ α j z * (q / (Real.exp (lP0 α z j) : ℝ)) ^ 2 ≠ 0 := fun h0 => hq' (by rw [h, h0, mul_zero])
  unfold gC
  rw [two_mul, Complex.exp_add, e1, ← pow_two, h, Complex.log_ofReal_mul (Real.exp_pos _) hD, Real.log_exp, hP_zero α z hj,
    add_sub_cancel_left]

/-- s_c * f for a bounded continuous complex function. -/
theorem cvC_sM {c : ℝ} (hc : 0 < c) (f : ℝ →ᵇ ℂ) (x : ℝ) : cvC (sM c) f x = ∫ y : ℝ, (sP c (x - y) : ℂ) * f y := by
  have hi : Integrable fun y : ℝ => (sP c (x - y) : ℂ) * f y := by
    have h1 : Integrable fun y : ℝ => ((sP c (x - y) : ℝ) : ℂ) := ((integrable_sP hc).comp_sub_left x).ofReal
    exact h1.mul_bdd (c := ‖f‖) f.continuous.aestronglyMeasurable (Eventually.of_forall fun y => f.norm_coe_le_norm y)
  apply Complex.ext
  · have h1 : (cvC (sM c) f x).re = conv (sP c) (reB f) x := by rw [conv_sP hc, ← reB_cvC]; rfl
    have h2 := Complex.reCLM.integral_comp_comm hi
    refine h1.trans (Eq.trans ?_ h2)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change sP c (x - y) * (f y).re = ((sP c (x - y) : ℂ) * f y).re
    rw [Complex.re_ofReal_mul]
  · have h1 : (cvC (sM c) f x).im = conv (sP c) (imB f) x := by rw [conv_sP hc, ← imB_cvC]; rfl
    have h2 := Complex.imCLM.integral_comp_comm hi
    refine h1.trans (Eq.trans ?_ h2)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change sP c (x - y) * (f y).im = ((sP c (x - y) : ℂ) * f y).im
    rw [Complex.im_ofReal_mul]

section Elim
variable {ι : Type*} [Fintype ι] {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)}
  {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- The quotients e^{l_j} and e^{h_j} have no zero on the line for small displacements. -/
theorem row_ne (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J)
    {lam : ι → ℂ} (hl : lam ∈ U) (hG : Good α J k Tr lam) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    elP α J p k x₀ Tr j lam x ≠ 0 ∧ ehP α z j (elP α J p k x₀ Tr j lam x) ≠ 0 := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hI := h.inv j hJ
  have hc0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have hd0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have im : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have i0 : ∀ φ : ℝ, |((x:ℂ) + φ * Complex.I).im - φ| ≤ π * 0 := fun φ => by simp
  have a := (H.strip_exp h hk hl hG (Fit.dim hj hJ) (ip _ _ hc0)).2.1
  have b := (H.strip_exp h hk hl hG (Fit.dim hj hJ) (im _ _ hc0)).2.1
  have c := (H.strip_exp h hk hl hG (Fit.v h hj hJ) (ip _ _ hd0)).2.1
  have e := (H.strip_exp h hk hl hG (Fit.v h hj hJ) (im _ _ hd0)).2.1
  have f := (H.strip_exp h hk hl hG (Fit.u h hj hJ) (i0 (phU α j))).2.1
  obtain ⟨n1, n2, n3⟩ := hG.small.rows_ne (x₀ := x₀) hL hk hj hJ x
  constructor
  · unfold elP quoL
    refine mul_ne_zero ?_ (div_ne_zero n3 n2)
    rcases Nat.lt_or_eq_of_le hJ with h3 | h3
    · rw [ite_eq_left h3]
      exact div_ne_zero (mul_ne_zero f (H.strip_exp h hk hl hG (Fit.next h hj h3) (i0 _)).2.1) (mul_ne_zero c e)
    · rw [ite_eq_right (by omega)]
      have hd : (row α j).d = 0 := by rw [h3]; exact (hL.last J rfl).2
      rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at c
      have he : epsS α p k ≠ 0 := fun h0 => by
        have h4 := epsS_sq (α := α) (p := p) (k := k)
        rw [h0] at h4; norm_num at h4
      exact mul_ne_zero he (div_ne_zero f c)
  · rw [H.eh_eq hL hk hp hl hj hJ c e n1]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero a b) (mul_ne_zero c e)) (inv_ne_zero n1)

/-- The functions G_l tend to zero uniformly in their closed strips as λ → 0. -/
theorem GD_small (H : FusionP α J p z k x₀ U T Tr) (h : Adm α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ (D : ℕ) (φ b : ℝ), Fit α J D φ b → ∀ y : ℂ, |y.im - φ| ≤ π * b → ‖Column.GD Tr D lam y‖ ≤ ε := by
  have hδ : 0 < min (ε * (2/3)) (1/2) := lt_min (by positivity) (by norm_num)
  filter_upwards [H.nhds, H.near h hk hδ] with lam hl hn D φ b hF y hy
  rcases hF with rfl | ⟨i, h1, h2, rfl, rfl, h3⟩
  · rw [H.GD_one hl, norm_zero]; exact hε.le
  · have h4 := hn i h1 h2 y (hy.trans (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le))
    have w1 : Fus.wt (-1) y ≤ 1 := (Fus.wt_mono (by norm_num) _).trans (Fus.wt_zero _).le
    have h5 := h4.trans (mul_le_of_le_one_right hδ.le w1)
    have h6 := LogLe.of_near h5 (min_le_right _ _)
    have h7 := min_le_left (ε * (2/3)) (1/2)
    have h8 := min_le_right (ε * (2/3)) (1/2)
    exact (h6.log_le (by linarith [Real.pi_gt_three])).trans (by linarith)

/-- The sums of the contributions of the pairs. -/
theorem sum_apply (hC : Complete α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ (i : Fin J) (x : ℝ),
    (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) i x = sumR α k x₀ (i+1) lam x ∧
      (∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) i x = sumB α J k x₀ (i+1) lam x := by
  have h1 : ∀ ν, ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ (i : Fin J) (x : ℝ),
      RC α J (k ν) (x₀ ν) (lam ν) i x = Rj α (k ν) (i+1) (x₀ ν - x) (lam ν) ∧
        BC α J (k ν) (x₀ ν) (lam ν) i x = Bj α J (k ν) (i+1) (x₀ ν - x) (lam ν) := fun ν =>
    ((continuous_apply ν).tendsto' (0 : ι → ℂ) 0 rfl).eventually (RC_apply hC (hk ν).1 (hk ν).2 (x₀ ν))
  filter_upwards [Filter.eventually_all.2 h1] with lam hl i x
  let A : TabC J →L[ℂ] ℂ := (evalCLM ℂ x).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin J => (ℝ →ᵇ ℂ)) i)
  constructor
  · change A (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν _ => (hl ν i x).1
  · change A (∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun ν _ => (hl ν i x).2

theorem sumB_tendsto (hC : Complete α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) :
    Tendsto (fun lam : ι → ℂ => ∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) (𝓝 0) (𝓝 0) := by
  have h1 : Tendsto (fun lam : ι → ℂ => ∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) (𝓝 0) (𝓝 (∑ _ν : ι, 0)) := by
    refine tendsto_finsetSum _ fun ν _ => ?_
    obtain ⟨r, b, -, h2, -⟩ := hasDerivAt_RC hC (hk ν).1 (hk ν).2 (x₀ ν)
    have h3 := h2.continuousAt.tendsto
    rw [(RC_zero (α := α) (J := J) (k := k ν) (x₀ ν)).2] at h3
    exact h3.comp ((continuous_apply ν).tendsto' (0 : ι → ℂ) 0 rfl)
  simpa using h1

/-- δl_j, j = 1, …, J_*, as bounded continuous functions of the rapidity. -/
def XC (α : ℝ) (J p : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (lam : ι → ℂ) : TabC J :=
  fun i => toB fun x : ℝ => dlP α J p z k x₀ Tr (i+1) lam x

theorem XC_apply {lam : ι → ℂ} (E : ElimP α J p z k x₀ T Tr lam) (i : Fin J) (x : ℝ) :
    XC α J p z k x₀ Tr lam i x = dlP α J p z k x₀ Tr (i+1) lam x := by
  have h1 : 1 ≤ (i:ℕ)+1 := by omega
  refine toB_apply (C := 3/2 + ∑ ν, Real.exp (|x₀ ν|/2)) (E.cont _ h1 i.2).2.1 (fun y => ?_) x
  refine ((E.decay _ h1 i.2 y).2.1).trans (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_))
  have := abs_nonneg y; linarith

/-- δl → 0 uniformly in the rapidity as λ → 0. -/
theorem XC_tendsto (H : FusionP α J p z k x₀ U T Tr) (hC : Complete α J) (hp : dimD α J * α = p)
    (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : Tendsto (XC α J p z k x₀ Tr) (𝓝 0) (𝓝 0) := by
  have hL := hC.isLen
  have h := hC.toAdm
  refine squeeze_zero_norm' (a := fun lam => ‖XC α J p z k x₀ Tr lam‖) (Eventually.of_forall fun _ => le_rfl) ?_
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [elimination_plane H hL hp hk, GD_small H h hk (ε := ε/8) (by positivity), sum_apply (x₀ := x₀) hC hk,
    (sumB_tendsto (x₀ := x₀) hC hk).eventually (Metric.closedBall_mem_nhds 0 (show 0 < ε/4 by positivity))] with lam E hG hS hB
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (show 0 ≤ 3*ε/4 by positivity)).2 fun i => ?_) (by linarith)
  refine norm_toB_le (by positivity) fun x => ?_
  have h1 : 1 ≤ (i:ℕ)+1 := by omega
  have h2 : (i:ℕ)+1 ≤ J := i.2
  have hI := h.inv _ h2
  have hd0 : 0 ≤ π * (row α (i+1)).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have im : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have i0 : ∀ φ : ℝ, |((x:ℂ) + φ * Complex.I).im - φ| ≤ π * 0 := fun φ => by simp
  have b1 : ‖sumB α J k x₀ (i+1) lam x‖ ≤ ε/4 := by
    rw [← (hS i x).2]
    exact (((∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) i).norm_coe_le_norm x).trans
      ((norm_le_pi_norm _ i).trans (mem_closedBall_zero_iff.1 hB))
  have g1 := hG _ _ _ (Fit.u h h1 h2) _ (i0 (phU α (i+1)))
  have g2 := hG _ _ _ (Fit.v h h1 h2) _ (ip _ _ hd0)
  have g3 := hG _ _ _ (Fit.v h h1 h2) _ (im _ _ hd0)
  rcases Nat.lt_or_eq_of_le h2 with h3 | h3
  · have g4 := hG _ _ _ (Fit.next h h1 h3) _ (i0 (phD α (i+1) + phV α (i+1) - π))
    rw [← sub_add_cancel (dlP α J p z k x₀ Tr (i+1) lam x) (sumB α J k x₀ (i+1) lam x), E.level _ h1 h3 x]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans
      (add_le_add (norm_add_le _ _) (norm_add_le _ _))) b1).trans ?_)
    linarith
  · have hd : (row α (i+1)).d = 0 := by rw [h3]; exact (hL.last J rfl).2
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at g2
    have hl : ∀ m, m = J → dlP α J p z k x₀ Tr m lam x - sumB α J k x₀ m lam x =
        Column.GD Tr (row α m).u lam (x + phU α m * Complex.I) - Column.GD Tr (row α m).v lam (x + phV α m * Complex.I) := by
      rintro _ rfl; exact E.last x
    rw [← sub_add_cancel (dlP α J p z k x₀ Tr (i+1) lam x) (sumB α J k x₀ (i+1) lam x), hl _ h3]
    refine (norm_add_le _ _).trans ((add_le_add (norm_sub_le _ _) b1).trans ?_)
    linarith

/-- Φ(δl) = δh. -/
theorem PhiC_XC (H : FusionP α J p z k x₀ U T Tr) (hC : Complete α J) (hp : dimD α J * α = p)
    (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ (i : Fin J) (x : ℝ),
      PhiC α z J (XC α J p z k x₀ Tr lam) i x = dhP α J p z k x₀ Tr (i+1) lam x := by
  have hL := hC.isLen
  obtain ⟨r, hr, -, h2⟩ := PhiC_spec α z J
  filter_upwards [elimination_plane H hL hp hk, H.good hL hk,
    (XC_tendsto H hC hp hk).eventually (Metric.ball_mem_nhds _ hr)] with lam E hG hB i x
  have h1 : 1 ≤ (i:ℕ)+1 := by omega
  obtain ⟨n1, n2⟩ := row_ne H hL hp hk hG.1 hG.2 h1 i.2 x
  rw [h2 _ (mem_ball_zero_iff.1 hB), XC_apply E]
  exact gC_dl α z h1 n1 n2

/-- **The exact relations of the elimination at a rational angle as relations between bounded continuous functions**
(08_easyplane.tex:223-243): near zero displacement δl = 𝒦δh + B - 𝒦R with δh = Φ(δl), δl → 0 uniformly in the rapidity as λ → 0,
and log Λ = log(2 cosh(z/2)) + (s_α * (δh_1 - R_1))(0).  The source of each pair depends only on its displacement and is
differentiable at zero with the derivative (4.30). -/
theorem family_plane (H : FusionP α J p z k x₀ U T Tr) (hC : Complete α J) (hp : dimD α J * α = p)
    (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : Family α J z k x₀ (fun lam => Complex.log (LamP α k x₀ Tr lam)) (XC α J p z k x₀ Tr)
      fun ν => srcP α J (k ν) (x₀ ν) := by
  have hL := hC.isLen
  refine ⟨XC_tendsto H hC hp hk, ?_, ?_, fun ν => srcP_zero _, fun ν => srcP_deriv hC (hk ν).1 (hk ν).2 (x₀ ν)⟩
  · filter_upwards [elimination_plane H hL hp hk, PhiC_XC H hC hp hk, sum_apply (x₀ := x₀) hC hk] with lam E hP hS
    have e : ∑ ν, (srcP α J (k ν) (x₀ ν) (lam ν)).1 =
        ∑ ν, BC α J (k ν) (x₀ ν) (lam ν) - KC α J (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) := by
      rw [map_sum, ← Finset.sum_sub_distrib]; rfl
    rw [e]
    funext i
    ext x
    have h1 : 1 ≤ (i:ℕ)+1 := by omega
    have k1 := KC_apply hL (PhiC α z J (XC α J p z k x₀ Tr lam)) i (f := fun j y => dhP α J p z k x₀ Tr j lam y) hP x
    have k2 := KC_apply hL (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) i (f := fun j y => sumR α k x₀ j lam y) (fun l y => (hS l y).1) x
    change _ = KC α J (PhiC α z J (XC α J p z k x₀ Tr lam)) i x +
      ((∑ ν, BC α J (k ν) (x₀ ν) (lam ν)) i x - KC α J (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) i x)
    rw [XC_apply E, k1, k2, (hS i x).2, E.elim _ h1 i.2 x]
    ring
  · filter_upwards [elimination_plane H hL hp hk, PhiC_XC H hC hp hk, sum_apply (x₀ := x₀) hC hk, H.good hL hk]
      with lam E hP hS hG
    have e : ∑ ν, (srcP α J (k ν) (x₀ ν) (lam ν)).2 = ellC α J (∑ ν, RC α J (k ν) (x₀ ν) (lam ν)) := by
      rw [map_sum]; rfl
    have h3 : Column.GD Tr 2 lam 0 = Complex.log (LamP α k x₀ Tr lam / LamP α k x₀ Tr 0) := by
      rw [H.Lam_ratio hL hk]; rfl
    rw [e, H.log_Lam hL hk hG.1 hG.2, h3, E.value, add_sub_assoc, ← map_sub, ellC_apply, cvC_sM hC.pos]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [rowC_of _ le_rfl hC.one_le]
    congr 1
    exact (congrArg₂ (· - ·) (hP ⟨0, hC.one_le⟩ y) (hS ⟨0, hC.one_le⟩ y).1).symm

end Elim

#print axioms srcP_deriv
#print axioms gC_dl
#print axioms XC_tendsto
#print axioms family_plane
end XXZ.AnnalsGibbs.TBA.Plane.Tay
end
