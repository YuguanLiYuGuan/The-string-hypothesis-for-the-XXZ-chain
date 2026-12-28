import AnnalsGibbs.ClaudeTBATiePV

/-!
Strict comparison of the edges for Δ < 1, also at a tie (13b_precision.tex:90-188).

Let 0 < α ≤ 1/2, a = πα, let V be the potential of the measure (1.6) at the solution of the TBA equations, and for an edge of
height θ put 𝓛_θ(x) = log|sinh((x+iθ)/2)| - V(x+i(θ-a)) - V(x+i(θ+a)).

1. An exact formula.  Let A_q, c_q, d_q = A_q - c_q be the numbers of row q and t = πc_q.  For 0 ≤ y ≤ t and almost every x
  𝓛_{π+πA_q-y} - 𝓛_{π+πA_q+y} = π [K_y * (H_{q-1} + W) + Σ_{q<i<s} (K_{t-M_i+m_i} - K_{t-M_i-m_i}) * ρ_i],
where H_0 = δ_0, K_y ≥ 0 is the kernel of the strip of half width t with the transform sinh(yk)/(k cosh(tk)), s is the first
row with A_s = d_q, M_i ≥ m_i are the numbers y and π(A_q-A_i), and W ≥ 0 is H_s, or T_s + ρ_s - τ if s is the last row with the
opposite orientation (`Tie.edge_run`).  At the last row the difference is πK_y * H_{q-1} (`Tie.edge_last`).  The formula follows
from (5.28) for the lengths u_q, v_q, u_q+v_q and the recursion of the rows by Fourier inversion.  All terms are nonnegative, so
that the difference is at least 4πc_q sin(y/2c_q) P_q(x) with P_q = s_{c_q} * H_{q-1} (`Tie.edge_ge`).  The end y = πc_q is
included.  It is the tie of the edges ±t_u of the row before with the edges ±g', g' = t_u + 2va, so that the comparison at a tie
needs no separate argument.

2. Comparison along an orbit.  With the arithmetic of the rows, induction on the number of steps between two edges gives: if no
edge of a finite interval of an orbit is closer to π than the edge k₀, then k₀ is stronger than every edge farther from π, with
the lower bound of the row to which the distance of that edge belongs (`Tie.EdgeRel.orbit`, `Tie.closest_ae`, `Tie.tie_ae`).

3. All points.  If α is rational or z ≠ 0, V is continuous.  For irrational α and every z the differences 𝒟 of V are continuous
away from the height π.  Hence the inequalities hold at every point.  As H_j = T_j - ρ_j > 0 and P_q > 0 at equilibrium, they are
strict, and uniform on compact sets.

4. Normal derivatives.  Both sides of the formula of 1 are odd in y, and its derivative at y = 0 is 2πT_q, because (4.22) for the
rows q, …, s gives 2T_q = κ_0 * (H_{q-1} + W) + 2 Σ_{q<i<s} κ_{π(A_i-d_q)} * ρ_i, where κ_y = ∂_y K_y (`Tie.mass_fun`).

Main results: `tie_easyPlane` (α rational or z ≠ 0), `tie_irrational` (α irrational, every z), `row_easyPlane` (the edges of one
row at every point), `tie_normal` and `tie_normal_irrational` (the normal derivatives 2πT_U and 2πT_Z at a tie).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg Species Raw

variable {α : ℝ} {Λ : ℕ∞} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-! ### The exponents of the edges -/

/-- 𝓛_θ(x) = log|φ(x+iθ)| - V(x+i(θ-a)) - V(x+i(θ+a)) for an edge of height θ (13b_precision.tex:91-94), φ(w) = sinh(w/2),
a = πα. -/
def edgePl (α : ℝ) (V : Circ → ℝ → ℝ) (θ x : ℝ) : ℝ :=
  Real.log ‖Complex.sinh (((x:ℂ) + θ * Complex.I) / 2)‖ - V ((θ - π*α : ℝ) : Circ) x - V ((θ + π*α : ℝ) : Circ) x

/-- B(x,y) = min(𝓛_{g'+y}, 𝓛_{-g'+y}) - max(𝓛_{t+y}, 𝓛_{-t+y}) at row r (13b_precision.tex:130-133), where t = t_u and
g' = t + 2va; for r = 0 these are t = 0 and g' = 2a. -/
def edgeB (α : ℝ) (V : Circ → ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  min (edgePl α V (tU α r + 2 * (row α r).v * (π*α) + y) x) (edgePl α V (-(tU α r + 2 * (row α r).v * (π*α)) + y) x) -
    max (edgePl α V (tU α r + y) x) (edgePl α V (-tU α r + y) x)

/-- The difference 𝓛_{θ+2ka} - 𝓛_θ written with the differences 𝒟(x,ϑ) = V(x+i(ϑ-a)) - V(x+i(ϑ+a)) of the potential of the
strings with the densities ρ_j (13b_precision.tex:95-97, 13_matching.tex:5-7). -/
def edgeDiff (α : ℝ) (ρ : ℕ → ℝ → ℝ) (θ : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Real.log ‖Complex.sinh (((x:ℂ) + (θ + 2 * k * (π*α) : ℝ) * Complex.I) / 2)‖ -
    Real.log ‖Complex.sinh (((x:ℂ) + θ * Complex.I) / 2)‖ +
      ∑ j ∈ Finset.range k, (Dc α ρ (θ + 2 * j * (π*α) - π) x + Dc α ρ (θ + 2 * (j+1 : ℕ) * (π*α) - π) x)

/-- B(x,y) written with differences from the edge -g' + y, whose heights after v, u+v and u+2v steps are -t+y, t+y and g'+y. -/
def diffB (α : ℝ) (D : ℝ → ℕ → ℝ → ℝ) (r : ℕ) (x y : ℝ) : ℝ :=
  min (D (-(tU α r + 2 * (row α r).v * (π*α)) + y) ((row α r).u + 2 * (row α r).v) x) 0 -
    max (D (-(tU α r + 2 * (row α r).v * (π*α)) + y) (row α r).v x)
      (D (-(tU α r + 2 * (row α r).v * (π*α)) + y) ((row α r).u + (row α r).v) x)

/-- P_q = s_{c_q} * H_{q-1} with H_0 = δ_0, so that P_1 = s_α: the function in the lower bounds at row q. -/
def tieP (α : ℝ) (H : ℕ → ℝ → ℝ) (q : ℕ) (x : ℝ) : ℝ := if q = 1 then sP α x else Plane.conv (sP (row α q).c) (H (q-1)) x

namespace Tie

/-! ### The kernels K_y for |y| ≤ t -/

section Kernel
variable {t y : ℝ}

theorem cosh_gt {x : ℝ} (ht : 0 < t) (hx : x ≠ 0) : 1 < Real.cosh (π / (2*t) * x) :=
  Real.one_lt_cosh.2 (mul_ne_zero (by positivity) hx)

/-- The arguments of the logarithms of K_y are positive for x ≠ 0. -/
theorem KiL_args (ht : 0 < t) (y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    0 < Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y) ∧ 0 < Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) := by
  have h1 := cosh_gt ht hx
  have h2 := Real.neg_one_le_sin (π / (2*t) * y)
  have h3 := Real.sin_le_one (π / (2*t) * y)
  constructor <;> linarith

theorem KiL_cont_y (ht : 0 < t) {x : ℝ} (hx : x ≠ 0) : Continuous fun y => KiL t y x := by
  have h := fun y => KiL_args ht y hx
  have hs : Continuous fun y : ℝ => Real.sin (π / (2*t) * y) := by fun_prop
  exact (((continuous_const.add hs).log fun y => (h y).1.ne').sub
    ((continuous_const.sub hs).log fun y => (h y).2.ne')).div_const _

/-- K_y increases with y ∈ [-t,t]. -/
theorem KiL_mono (ht : 0 < t) {y y' : ℝ} (h0 : -t ≤ y) (h1 : y ≤ y') (h2 : y' ≤ t) {x : ℝ} (hx : x ≠ 0) :
    KiL t y x ≤ KiL t y' x := by
  have e : π / (2*t) * t = π / 2 := by field_simp
  have hc : 0 < π / (2*t) := by positivity
  have hs : Real.sin (π / (2*t) * y) ≤ Real.sin (π / (2*t) * y') := by
    refine Real.sin_le_sin_of_le_of_le_pi_div_two ?_ ?_ (mul_le_mul_of_nonneg_left h1 hc.le)
    · have := mul_le_mul_of_nonneg_left h0 hc.le
      rw [mul_neg, e] at this; linarith
    · have := mul_le_mul_of_nonneg_left h2 hc.le
      rw [e] at this; exact this
  have a1 := KiL_args ht y hx
  have a2 := KiL_args ht y' hx
  unfold KiL
  have l1 := Real.log_le_log a1.1 (show _ ≤ Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y') by linarith)
  have l2 := Real.log_le_log a2.2 (show _ ≤ Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) by linarith)
  have hπ := Real.pi_pos
  gcongr

/-- K_y ≥ (4t/π) sin(πy/2t) s for 0 ≤ y ≤ t, the end y = t included. -/
theorem KiL_ge (ht : 0 < t) (h0 : 0 ≤ y) (hy : y ≤ t) {x : ℝ} (hx : x ≠ 0) :
    4 * t / π * Real.sin (π / (2*t) * y) * sLine t x ≤ KiL t y x := by
  have hch := cosh_gt ht hx
  have hch0 : 0 < Real.cosh (π / (2*t) * x) := by linarith
  have hs0 : 0 ≤ Real.sin (π / (2*t) * y) := by
    refine Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
    calc π / (2*t) * y ≤ π / (2*t) * t := by gcongr
      _ = π / 2 := by field_simp
      _ ≤ π := by linarith [Real.pi_pos]
  obtain ⟨v, hv⟩ : ∃ v, v = Real.sin (π / (2*t) * y) / Real.cosh (π / (2*t) * x) := ⟨_, rfl⟩
  have v0 : 0 ≤ v := by rw [hv]; positivity
  have v1 : v < 1 := by rw [hv, div_lt_one hch0]; linarith [Real.sin_le_one (π / (2*t) * y)]
  have hK : KiL t y x = (Real.log (1 + v) - Real.log (1 - v)) / (2 * π) := by
    unfold KiL
    have e1 : Real.cosh (π / (2*t) * x) + Real.sin (π / (2*t) * y) = Real.cosh (π / (2*t) * x) * (1 + v) := by
      rw [hv]; field_simp
    have e2 : Real.cosh (π / (2*t) * x) - Real.sin (π / (2*t) * y) = Real.cosh (π / (2*t) * x) * (1 - v) := by
      rw [hv]; field_simp
    rw [e1, e2, Real.log_mul hch0.ne' (by linarith), Real.log_mul hch0.ne' (by linarith)]
    ring
  have hsv : 4 * t / π * Real.sin (π / (2*t) * y) * sLine t x = 2 * v / (2 * π) := by
    unfold sLine; rw [hv]; field_simp
  have b1 := (log_ratio_bounds v0 v1).1
  have hπ := Real.pi_pos
  rw [hsv, hK]; gcongr

theorem kL_meas (ht : 0 < t) : Measurable fun p : ℝ × ℝ => kL t p.2 p.1 := by
  simp only [kL_formula ht]
  fun_prop

theorem kL_mass (ht : 0 < t) (hy : |y| < t) : ∫ x, kL t y x = 1 := by
  have h := fourier_kL ht hy 0
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, mul_zero, Real.cosh_zero, div_one, Complex.ofReal_one] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

/-- κ is integrable over the strip 0 < y' < y. -/
theorem kL_prod (ht : 0 < t) (hy : y ≤ t) :
    Integrable (fun p : ℝ × ℝ => kL t p.2 p.1) ((volume : Measure ℝ).prod (volume.restrict (Ioo 0 y))) := by
  have hm := (kL_meas ht).aestronglyMeasurable (μ := (volume : Measure ℝ).prod (volume.restrict (Ioo 0 y)))
  have hlt : ∀ η ∈ Ioo 0 y, |η| < t := fun η hη => by rw [abs_of_pos hη.1]; exact hη.2.trans_le hy
  refine (integrable_prod_iff' hm).2 ⟨?_, ?_⟩
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun η hη => integrable_kL ht (hlt η hη))
  · refine (integrable_const (1:ℝ)).congr ((ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun η hη => ?_))
    have h1 : ∫ x, ‖kL t η x‖ = ∫ x, kL t η x :=
      integral_congr_ae (Eventually.of_forall fun x => Real.norm_of_nonneg (kL_pos ht (hlt η hη) x).le)
    beta_reduce
    rw [h1, kL_mass ht (hlt η hη)]

/-- K_y is the integral of κ over 0 < y' < y, for 0 ≤ y ≤ t and x ≠ 0. -/
theorem KiL_eq_int (ht : 0 < t) (h0 : 0 ≤ y) (hy : y ≤ t) {x : ℝ} (hx : x ≠ 0) : ∫ η in Ioo 0 y, kL t η x = KiL t y x := by
  have hc : Continuous fun η : ℝ => kL t η x := by
    simp only [kL_formula ht]
    have h1 : 0 < Real.sinh (π / (2*t) * x) ^ 2 := by
      refine sq_pos_of_ne_zero ?_
      rw [Ne, Real.sinh_eq_zero]
      exact mul_ne_zero (by positivity) hx
    have h3 : Continuous fun η : ℝ => Real.cos (π / (2*t) * η) * Real.cosh (π / (2*t) * x) := by fun_prop
    have h4 : Continuous fun η : ℝ => 2 * t * (Real.sinh (π / (2*t) * x) ^ 2 + Real.cos (π / (2*t) * η) ^ 2) := by fun_prop
    exact h3.div h4 fun η => by have h2 := sq_nonneg (Real.cos (π / (2*t) * η)); exact (by positivity : (0:ℝ) < _).ne'
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0 (KiL_cont_y ht hx).continuousOn
    (fun η hη => hasDerivAt_KiL ht (by rw [abs_of_pos hη.1]; exact hη.2.trans_le hy) x) (hc.intervalIntegrable 0 y)
  rw [KiL_zero, sub_zero, intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo] at h1
  exact h1

theorem cosh_int {k : ℝ} (hk : k ≠ 0) (h0 : 0 ≤ y) : ∫ η in Ioo 0 y, Real.cosh (η * k) = Real.sinh (y * k) / k := by
  have h1 : ∀ η : ℝ, HasDerivAt (fun η : ℝ => Real.sinh (η * k) / k) (Real.cosh (η * k)) η := fun η => by
    have h2 := (((hasDerivAt_id η).mul_const k).sinh).div_const k
    refine h2.congr_deriv ?_
    simp only [id, one_mul]
    field_simp
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := y) (fun η _ => h1 η)
    ((by fun_prop : Continuous fun η : ℝ => Real.cosh (η * k)).intervalIntegrable 0 y)
  rw [intervalIntegral.integral_of_le h0, integral_Ioc_eq_integral_Ioo, zero_mul, Real.sinh_zero, zero_div, sub_zero] at h2
  exact h2

/-- K_y is integrable for 0 ≤ y ≤ t with the transform sinh(yk)/(k cosh(tk)). -/
theorem KiL_ft0 (ht : 0 < t) (h0 : 0 ≤ y) (hy : y ≤ t) : Integrable (KiL t y) ∧ ∀ k : ℝ, k ≠ 0 →
    Plane.ft (KiL t y) k = ((Real.sinh (y * k) / (k * Real.cosh (t * k)) : ℝ) : ℂ) := by
  have hP := kL_prod ht hy
  have hae : ∀ᵐ x : ℝ, ∫ η in Ioo 0 y, kL t η x = KiL t y x := by
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx using KiL_eq_int ht h0 hy hx
  refine ⟨hP.integral_prod_left.congr hae, fun k hk => ?_⟩
  have h1 : Integrable (Function.uncurry fun (x η : ℝ) => Complex.exp (k * x * Complex.I) * (kL t η x : ℂ))
      ((volume : Measure ℝ).prod (volume.restrict (Ioo 0 y))) := by
    have hc : Continuous fun p : ℝ × ℝ => Complex.exp (k * p.1 * Complex.I) := by fun_prop
    refine (hP.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) hc.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [show (k * p.1 * Complex.I : ℂ) = ((k * p.1 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have h2 := integral_integral_swap h1
  unfold Plane.ft
  have e1 : ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (KiL t y x : ℂ) =
      ∫ x : ℝ, ∫ η in Ioo 0 y, Complex.exp (k * x * Complex.I) * (kL t η x : ℂ) := by
    refine integral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [integral_const_mul, integral_complex_ofReal, hx]
  rw [e1, h2]
  have e2 : ∫ η in Ioo 0 y, ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (kL t η x : ℂ) =
      ∫ η in Ioo 0 y, ((Real.cosh (η * k) * (Real.cosh (t * k))⁻¹ : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun η hη => ?_
    rw [fourier_kL ht (by rw [abs_of_pos hη.1]; exact hη.2.trans_le hy) k, div_eq_mul_inv]
  rw [e2, integral_complex_ofReal, integral_mul_const, cosh_int hk h0]
  congr 1
  field_simp

theorem KiL_ft (ht : 0 < t) (hy : |y| ≤ t) : Integrable (KiL t y) ∧ ∀ k : ℝ, k ≠ 0 →
    Plane.ft (KiL t y) k = ((Real.sinh (y * k) / (k * Real.cosh (t * k)) : ℝ) : ℂ) := by
  rcases le_total 0 y with h | h
  · exact KiL_ft0 ht h (by rwa [abs_of_nonneg h] at hy)
  · obtain ⟨h1, h2⟩ := KiL_ft0 ht (y := -y) (by linarith) (by rwa [abs_of_nonpos h] at hy)
    have e : KiL t y = fun x => -1 * KiL t (-y) x := by funext x; rw [KiL_odd]; ring
    refine ⟨by rw [e]; exact h1.const_mul _, fun k hk => ?_⟩
    rw [e, ft_smul, h2 k hk, neg_mul, Real.sinh_neg]
    push_cast; ring

end Kernel

/-! ### The rows below an ordinary row -/

/-- The run below an ordinary row q: s is the first row with A_s = d_q.  The rows between q and s have c = d_q and the opposite
orientation.  Row s has the orientation of row q, with X_u = X_{D_q}, or it is the terminal row with the opposite orientation,
with X_v = X_{D_q}. -/
structure Run (α : ℝ) (Λ : ℕ∞) (q s : ℕ) : Prop where
  lt : q < s
  le : (s:ℕ∞) ≤ Λ
  A_eq : (row α s).A = (row α q).d
  mid : ∀ i, q < i → i < s → (row α i).c = (row α q).d ∧ (row α i).σ = -(row α q).σ
  fin : ((row α s).σ = (row α q).σ ∧ ∀ (k : ℝ) (F : ℕ → ℂ), XU α k F s = XD α k F q) ∨
    (Λ = s ∧ (row α s).σ = -(row α q).σ ∧ ∀ (k : ℝ) (F : ℕ → ℂ), XV α k F s = XD α k F q)

theorem row_next (α : ℝ) {i : ℕ} (h : 1 ≤ i) : row α (i+1) = (row α i).next := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  rfl

theorem run_aux (hL : IsLen α Λ) {q : ℕ} (h1 : 1 ≤ q) : ∀ (n i : ℕ), (row α i).A ≤ n * (row α q).d → q < i → (i:ℕ∞) ≤ Λ →
    (row α i).c = (row α q).d → (row α i).σ = -(row α q).σ → (∀ (k : ℝ) (F : ℕ → ℂ), XV α k F i = XD α k F q) →
    (∀ i', q < i' → i' < i → (row α i').c = (row α q).d ∧ (row α i').σ = -(row α q).σ) → ∃ s, Run α Λ q s
  | 0, i, hA, hi, hiΛ, _, _, _, _ => by
    have h3 := (hL.adm (by omega : 1 ≤ i) hiΛ).inv i le_rfl
    have h4 := h3.c_pos
    have h5 := h3.c_le
    rw [Nat.cast_zero, zero_mul] at hA
    linarith
  | n+1, i, hA, hi, hiΛ, hc, hσ, hX, hm => by
    have hi1 : 1 ≤ i := by omega
    rcases hiΛ.lt_or_eq with hlt | heq
    · by_cases hs : (row α i).d < (row α i).c
      · have e := row_next α hi1
        rw [Step.next_sw _ hs] at e
        refine ⟨i+1, by omega, Order.add_one_le_of_lt hlt, by rw [e]; exact hc, fun i' h3 h4 => ?_, Or.inl ⟨?_, fun k F => ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
          · exact hm i' h3 h5
          · exact ⟨hc, hσ⟩
        · rw [e]; change -(row α i).σ = _; rw [hσ, neg_neg]
        · have h5 := X_next k F hi1 (α := α)
          rw [ite_eq_left hs] at h5
          exact (Prod.ext_iff.1 h5).1.trans (hX k F)
      · have e := row_next α hi1
        rw [Step.next_not _ hs] at e
        refine run_aux hL h1 n (i+1) ?_ (by omega) (Order.add_one_le_of_lt hlt) (by rw [e]; exact hc) (by rw [e]; exact hσ)
          (fun k F => ?_) (fun i' h3 h4 => ?_)
        · rw [e]; change (row α i).d ≤ _
          have h6 : (row α i).d = (row α i).A - (row α q).d := by unfold Step.d; rw [hc]; rfl
          rw [h6]; push_cast at hA; linarith
        · have h5 := X_next k F hi1 (α := α)
          rw [ite_eq_right hs] at h5
          exact (Prod.ext_iff.1 h5).2.trans (hX k F)
        · rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
          · exact hm i' h3 h5
          · exact ⟨hc, hσ⟩
    · refine ⟨i, hi, hiΛ, ?_, hm, Or.inr ⟨heq.symm, hσ, hX⟩⟩
      have h6 := (hL.last i heq.symm).2
      rw [← hc]; exact sub_eq_zero.1 h6

/-- Below every ordinary row there is such a run. -/
theorem run_exists (hL : IsLen α Λ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) < Λ) : ∃ s, Run α Λ q s := by
  have hd := hL.d_pos q h1 h2
  have h3 : ((q+1:ℕ):ℕ∞) ≤ Λ := Order.add_one_le_of_lt h2
  have e := row_next α h1
  by_cases hs : (row α q).d < (row α q).c
  · obtain ⟨n, hn⟩ := exists_nat_gt ((row α q).c / (row α q).d)
    rw [Step.next_sw _ hs] at e
    refine run_aux hL h1 n (q+1) ?_ (by omega) h3 (by rw [e]) (by rw [e]) (fun k F => ?_) (fun i' h4 h5 => by omega)
    · rw [e]; exact ((div_lt_iff₀ hd).1 hn).le
    · have h5 := X_next k F h1 (α := α)
      rw [ite_eq_left hs] at h5
      exact (Prod.ext_iff.1 h5).2
  · rw [Step.next_not _ hs] at e
    refine ⟨q+1, by omega, h3, by rw [e], fun i' h4 h5 => by omega, Or.inl ⟨by rw [e], fun k F => ?_⟩⟩
    have h5 := X_next k F h1 (α := α)
    rw [ite_eq_right hs] at h5
    exact (Prod.ext_iff.1 h5).1

/-! ### The combination along a run -/

theorem comb_succ (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (k x : ℝ) {r : ℕ} (h1 : 1 ≤ r) (h2 : (r:ℕ∞) < Λ) :
    comb α (Fh Λ T ρ τ k) k x (r+1) = comb α (Fh Λ T ρ τ k) k x r +
      2 * ((((row α r).σ * Real.sinh (k * (x - π * (row α r).A)) : ℝ) : ℂ) * Plane.ft (ρ r) k) := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  rw [C.comb_eq hL k x (n+1) (Order.add_one_le_of_lt h2), C.comb_eq hL k x n h2.le, Finset.sum_range_succ]
  ring

theorem comb_Ico (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (k x : ℝ) {r j : ℕ} (h1 : 1 ≤ r) (hj : r ≤ j)
    (h2 : (j:ℕ∞) ≤ Λ) :
    comb α (Fh Λ T ρ τ k) k x j = comb α (Fh Λ T ρ τ k) k x r +
      2 * ∑ i ∈ Finset.Ico r j, (((row α i).σ * Real.sinh (k * (x - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h3 := lt_of_succ h2
    rw [comb_succ hL C k x (h1.trans hj) h3, ih h3.le, Finset.sum_Ico_succ_top hj]
    ring

/-- The derivative of `comb` in s, divided by k. -/
def combC (α : ℝ) (F : ℕ → ℂ) (k s : ℝ) (r : ℕ) : ℂ :=
  Real.cosh (k * (s - π * (row α r).A)) * XU α k F r + Real.cosh (k * (s - π * (row α r).c)) * XV α k F r -
    Real.cosh (k * (s - π * ((row α r).A + (row α r).c))) * XD α k F r

theorem sinh_two (k x a : ℝ) (hk : k ≠ 0) :
    Real.sinh (k * (x + 1/k - a)) - Real.sinh (k * (x - 1/k - a)) = 2 * Real.sinh 1 * Real.cosh (k * (x - a)) := by
  rw [show k * (x + 1/k - a) = k * (x - a) + 1 by field_simp; ring, show k * (x - 1/k - a) = k * (x - a) - 1 by field_simp; ring,
    Real.sinh_add, Real.sinh_sub]
  ring

theorem combC_of (F : ℕ → ℂ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) (r : ℕ) :
    comb α F k (x + 1/k) r - comb α F k (x - 1/k) r = 2 * Real.sinh 1 * combC α F k x r := by
  have h1 := congrArg (Complex.ofReal) (sinh_two k x (π * (row α r).A) hk)
  have h2 := congrArg (Complex.ofReal) (sinh_two k x (π * (row α r).c) hk)
  have h3 := congrArg (Complex.ofReal) (sinh_two k x (π * ((row α r).A + (row α r).c)) hk)
  simp only [Complex.ofReal_sub (Real.sinh _), Complex.ofReal_mul (2 * Real.sinh 1), Complex.ofReal_mul 2 (Real.sinh 1),
    Complex.ofReal_ofNat] at h1 h2 h3
  unfold comb combC
  linear_combination XU α k F r * h1 + XV α k F r * h2 - XD α k F r * h3

theorem combC_Ico (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} (hk : k ≠ 0) (x : ℝ) {r j : ℕ} (h1 : 1 ≤ r)
    (hj : r ≤ j)
    (h2 : (j:ℕ∞) ≤ Λ) :
    combC α (Fh Λ T ρ τ k) k x j = combC α (Fh Λ T ρ τ k) k x r +
      2 * ∑ i ∈ Finset.Ico r j, (((row α i).σ * Real.cosh (k * (x - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k := by
  have hs : (2 * Real.sinh 1 : ℂ) ≠ 0 := by
    have : (0:ℝ) < Real.sinh 1 := Real.sinh_pos_iff.2 one_pos
    exact mul_ne_zero two_ne_zero (by exact_mod_cast this.ne')
  refine mul_left_cancel₀ hs ?_
  rw [mul_add, ← combC_of _ hk, ← combC_of _ hk, comb_Ico hL C k _ h1 hj h2, comb_Ico hL C k _ h1 hj h2]
  have e : ∑ i ∈ Finset.Ico r j, (((row α i).σ * Real.sinh (k * (x + 1/k - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k -
      ∑ i ∈ Finset.Ico r j, (((row α i).σ * Real.sinh (k * (x - 1/k - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k =
      2 * Real.sinh 1 *
        ∑ i ∈ Finset.Ico r j, (((row α i).σ * Real.cosh (k * (x - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h3 := congrArg (Complex.ofReal) (sinh_two k x (π * (row α i).A) hk)
    push_cast at h3 ⊢
    linear_combination ((row α i).σ : ℂ) * Plane.ft (ρ i) k * h3
  linear_combination 2 * e

/-! ### The transform of T_q -/

/-- The third source of a run: H_s if row s has the orientation of row q, and T_s + ρ_s - τ at the terminal row otherwise. -/
def srcW (α : ℝ) (Λ : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (q s : ℕ) (x : ℝ) : ℝ :=
  if (row α s).σ = (row α q).σ then Plane.holes Λ T ρ τ s x else T s x + ρ s x - τ x

theorem sg_ne (α : ℝ) (q : ℕ) : -(row α q).σ ≠ (row α q).σ := by
  rcases sg_cases α q with h | h <;> rw [h] <;> norm_num

theorem srcW_int (C : Plane.Competitor α Λ T ρ τ) {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) : Integrable (srcW α Λ T ρ τ q s) := by
  have hs : 1 ≤ s := h1.trans h.lt.le
  rcases h.fin with ⟨h3, _⟩ | ⟨h3, h4, _⟩
  · have e : srcW α Λ T ρ τ q s = Plane.holes Λ T ρ τ s := by funext x; exact ite_eq_left h3
    rw [e]; exact C.int_H hs h.le
  · have e : srcW α Λ T ρ τ q s = fun x => T s x + ρ s x - τ x := by
      funext x; exact ite_eq_right (by rw [h4]; exact sg_ne α q)
    rw [e]; exact ((C.int_T s hs h.le).add (C.int_ρ s hs h.le)).sub (C.int_τ s h3.symm)

theorem srcW_nonneg (C : Plane.Competitor α Λ T ρ τ) {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) :
    ∀ᵐ x, 0 ≤ srcW α Λ T ρ τ q s x := by
  have hs : 1 ≤ s := h1.trans h.lt.le
  rcases h.fin with ⟨h3, _⟩ | ⟨h3, h4, _⟩
  · filter_upwards [C.H_nonneg hs h.le] with x hx
    unfold srcW; rw [ite_eq_left h3]; exact hx
  · filter_upwards [C.ρ_mem s hs h.le, C.τ_mem s h3.symm] with x hx hy
    unfold srcW; rw [ite_eq_right (by rw [h4]; exact sg_ne α q)]
    linarith [hx.1, hy.2]

theorem Ch_even (c k : ℝ) : Ch (-c) k = Ch c k := by
  unfold Ch; rw [show π * -c * k = -(π * c * k) by ring, Real.cosh_neg]

theorem X_cross' (hL : IsLen α Λ) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    (Ch (row α j).c k : ℂ) * XD α k F j - Ch (row α j).d k * XV α k F j = (row α j).σ * ((Sh (row α j).A k : ℝ) - F j) :=
  X_cross hL k h0 h1 h2

/-- C_c X_u - C_A X_v = σ(S_{A+c} - H_{j-1}). -/
theorem X_cross_u (hL : IsLen α Λ) (k : ℝ) {F : ℕ → ℂ} (h0 : F 0 = 1) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) :
    (Ch (row α j).c k : ℂ) * XU α k F j - Ch (row α j).A k * XV α k F j =
      (row α j).σ * ((Sh ((row α j).A + (row α j).c) k : ℝ) - F (j-1)) := by
  obtain ⟨e1, e2⟩ := fUV_eq (hL.adm h1 h2) k h0 j h1 le_rfl
  have e3 := congrArg (Complex.ofReal) (Sh_addition (row α j).A (row α j).c k)
  have hC := Ch_ne (row α j).c k
  unfold XU XV
  rw [e1, e2, e3]
  push_cast
  field_simp
  ring

/-- The value of `combC` of the last row of a run at πA_s. -/
theorem combC_last (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) (k : ℝ) {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) :
    combC α (Fh Λ T ρ τ k) k (π * (row α s).A) s =
      XD α k (Fh Λ T ρ τ k) q - (row α q).σ * ((Sh (row α q).d k : ℝ) - Plane.ft (srcW α Λ T ρ τ q s) k) := by
  have hs : 1 ≤ s := h1.trans h.lt.le
  have h0 : Fh Λ T ρ τ k 0 = 1 := rfl
  have hX := X_cross' hL k h0 hs h.le
  have e1 : combC α (Fh Λ T ρ τ k) k (π * (row α s).A) s = XU α k (Fh Λ T ρ τ k) s -
      (row α s).σ * ((Sh (row α s).A k : ℝ) - Fh Λ T ρ τ k s) := by
    have a1 : Real.cosh (k * (π * (row α s).A - π * (row α s).A)) = 1 := by rw [sub_self, mul_zero, Real.cosh_zero]
    have a2 : Real.cosh (k * (π * (row α s).A - π * (row α s).c)) = Ch (row α s).d k := by
      unfold Ch Step.d; congr 1; ring
    have a3 : Real.cosh (k * (π * (row α s).A - π * ((row α s).A + (row α s).c))) = Ch (row α s).c k := by
      unfold Ch; rw [← Real.cosh_neg]; congr 1; ring
    unfold combC
    rw [a1, a2, a3, Complex.ofReal_one]
    linear_combination -hX
  rw [e1, h.A_eq]
  rcases h.fin with ⟨h3, h4⟩ | ⟨h3, h4, h5⟩
  · have e : srcW α Λ T ρ τ q s = Plane.holes Λ T ρ τ s := by funext x; exact ite_eq_left h3
    rw [e, h4, h3, Fh_of Λ T ρ τ k hs]
  · subst h3
    have hc : Complete α s := hL.complete
    have e : srcW α (s:ℕ∞) T ρ τ q s = fun x => T s x + ρ s x - τ x := by
      funext x; exact ite_eq_right (by rw [h4]; exact sg_ne α q)
    have iT := C.int_T s hs h.le
    have iρ := C.int_ρ s hs h.le
    have iτ := C.int_τ s rfl
    have e2 : Plane.ft (srcW α (s:ℕ∞) T ρ τ q s) k = Plane.ft (T s) k + Plane.ft (ρ s) k - Plane.ft τ k := by
      have e3 : srcW α (s:ℕ∞) T ρ τ q s = fun x => (T s x + ρ s x) + (-1) * τ x := by rw [e]; funext x; ring
      have i1 : Integrable fun x => T s x + ρ s x := iT.add iρ
      rw [e3, Plane.ft_add i1 (iτ.const_mul (-1)), Plane.ft_add iT iρ, Plane.ft_smul]
      push_cast; ring
    have hj := C.jump_last hc k
    have hh := ft_holes_last hc C k
    have hd : (row α s).d = 0 := hc.d_last
    rw [hd, show Ch 0 k = 1 by unfold Ch; simp, Complex.ofReal_one, one_mul, h.A_eq, Fh_of _ T ρ τ k hs] at hX
    rw [Fh_of _ T ρ τ k hs, e2, h4]
    rw [h4] at hX hj
    rw [← h5 k]
    push_cast at hX hj ⊢
    linear_combination 2 * hX - hj + ((row α q).σ : ℂ) * hh

/-- **The mass of row q.**  2C_{c_q} T̂_q = Ĥ_{q-1} + Ŵ + 2 Σ_{q<i<s} ρ̂_i C_{A_i-d_q}, H_0 = δ_0, for the run q < s below an
ordinary row. -/
theorem mass_run (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} (hk : k ≠ 0) {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) :
    2 * (Ch (row α q).c k : ℂ) * (Fh Λ T ρ τ k q + Plane.ft (ρ q) k) = Fh Λ T ρ τ k (q-1) + Plane.ft (srcW α Λ T ρ τ q s) k +
      2 * ∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k := by
  have h2 : (q:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h.lt.le) h.le
  have h0 : Fh Λ T ρ τ k 0 = 1 := rfl
  have hD := X_cross' hL k h0 h1 h2
  have hU := X_cross_u hL k h0 h1 h2
  have hI := combC_Ico hL C hk (π * (row α s).A) h1 h.lt.le h.le
  rw [combC_last hL C k h h1, ← Finset.sum_Ioo_add_eq_sum_Ico h.lt, h.A_eq] at hI
  -- the values of the hyperbolic cosines at x = πd
  have a1 : Real.cosh (k * (π * (row α q).d - π * (row α q).A)) = Ch (row α q).c k := by
    unfold Ch Step.d; rw [← Real.cosh_neg]; congr 1; ring
  have a2 : Real.cosh (k * (π * (row α q).d - π * (row α q).c)) =
      2 * Ch (row α q).c k * Ch (row α q).d k - Ch (row α q).A k := by
    have e1 : Ch (row α q).A k = Real.cosh (π * (row α q).c * k + π * (row α q).d * k) := by
      unfold Ch Step.d; congr 1; ring
    rw [e1, Real.cosh_add, show k * (π * (row α q).d - π * (row α q).c) = -(π * (row α q).c * k - π * (row α q).d * k) by ring,
      Real.cosh_neg, Real.cosh_sub]
    unfold Ch; ring
  have a3 : Real.cosh (k * (π * (row α q).d - π * ((row α q).A + (row α q).c))) = 2 * Ch (row α q).c k ^ 2 - 1 := by
    rw [show k * (π * (row α q).d - π * ((row α q).A + (row α q).c)) = -(2 * (π * (row α q).c * k)) by unfold Step.d; ring,
      Real.cosh_neg, Real.cosh_two_mul]
    unfold Ch
    have := Real.cosh_sq (π * (row α q).c * k)
    linarith
  have hS1 : (Sh ((row α q).A + (row α q).c) k : ℂ) =
      Sh (row α q).A k * Ch (row α q).c k + Ch (row α q).A k * Sh (row α q).c k := by
    exact_mod_cast Sh_addition (row α q).A (row α q).c k
  have hS2 : (Sh (row α q).d k : ℂ) = Sh (row α q).A k * Ch (row α q).c k - Ch (row α q).A k * Sh (row α q).c k := by
    have e1 := Sh_addition (row α q).A (-(row α q).c) k
    have e2 : Sh (-(row α q).c) k = -Sh (row α q).c k := by
      unfold Sh; split_ifs
      · rfl
      · rw [show π * -(row α q).c * k = -(π * (row α q).c * k) by ring, Real.sinh_neg, neg_div]
    rw [Ch_even, e2] at e1
    have e3 : (row α q).A + -(row α q).c = (row α q).d := by unfold Step.d; ring
    rw [e3] at e1
    rw [e1]; push_cast; ring
  have hσ : ((row α q).σ : ℂ) * (row α q).σ = 1 := by exact_mod_cast sg_sq α q
  have hsum :
      ∑ i ∈ Finset.Ioo q s, (((row α i).σ * Real.cosh (k * (π * (row α q).d - π * (row α i).A)) : ℝ) : ℂ) * Plane.ft (ρ i) k =
      -((row α q).σ : ℂ) * ∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
    rw [(h.mid i h5 h6).2, show k * (π * (row α q).d - π * (row α i).A) = -(k * (π * ((row α i).A - (row α q).d))) by ring,
      Real.cosh_neg]
    push_cast; ring
  rw [hsum, a1] at hI
  unfold combC at hI
  rw [a1, a2, a3] at hI
  generalize ∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k = B at hI ⊢
  generalize Plane.ft (srcW α Λ T ρ τ q s) k = W at hI ⊢
  generalize XD α k (Fh Λ T ρ τ k) q = D at *
  generalize XU α k (Fh Λ T ρ τ k) q = U at *
  generalize XV α k (Fh Λ T ρ τ k) q = V at *
  generalize Fh Λ T ρ τ k q = H at *
  generalize Fh Λ T ρ τ k (q-1) = H' at *
  generalize Plane.ft (ρ q) k = R at *
  push_cast at hI hD hU
  rw [hS2] at hI
  rw [hS1] at hU
  generalize ((row α q).σ : ℂ) = σ at *
  generalize (Ch (row α q).c k : ℂ) = c at *
  generalize (Ch (row α q).A k : ℂ) = a at *
  generalize (Ch (row α q).d k : ℂ) = d at *
  generalize (Sh (row α q).A k : ℂ) = sa at *
  generalize (Sh (row α q).c k : ℂ) = sc at *
  linear_combination (-σ) * hI + 2 * c * σ * hD - σ * hU + (H' + W + 2 * B - 2 * c * (H + R)) * hσ

/-! ### The transform of the edges at πA_q ± y -/

/-- The sum over the run below q at the offset x of row j. -/
theorem min_sum (hL : IsLen α Λ) (k : ℝ) (R : ℕ → ℂ) {q s j : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {x : ℝ} (h3 : q < j) (h4 : j ≤ s)
    (h5 : π * (row α j).A ≤ x) (h6 : x ≤ π * (row α (j-1)).A) :
    ∑ i ∈ Finset.Ico q s, (((row α i).σ * Real.sinh (k * min (x - π * (row α i).A) 0) : ℝ) : ℂ) * R i =
      ∑ i ∈ Finset.Ico q j, (((row α i).σ * Real.sinh (k * (x - π * (row α i).A)) : ℝ) : ℂ) * R i := by
  have hπ := Real.pi_pos
  have hj1 : 1 ≤ j := by omega
  rw [← Finset.sum_Ico_consecutive _ h3.le h4]
  have e1 : ∑ i ∈ Finset.Ico j s, (((row α i).σ * Real.sinh (k * min (x - π * (row α i).A) 0) : ℝ) : ℂ) * R i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 hi
    have h10 : (row α i).A ≤ (row α j).A := by
      rcases h8.eq_or_lt with rfl | h8
      · exact le_rfl
      · exact (hL.A_strict hj1 h8 (le_trans (by exact_mod_cast h9.le) h.le)).le
    have h11 := mul_le_mul_of_nonneg_left h10 hπ.le
    rw [min_eq_right (by linarith), mul_zero, Real.sinh_zero, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [e1, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨h8, h9⟩ := Finset.mem_Ico.1 hi
  have h10 : (row α (j-1)).A ≤ (row α i).A := by
    rcases (show i ≤ j - 1 by omega).eq_or_lt with rfl | h8'
    · exact le_rfl
    · exact (hL.A_strict (h1.trans h8) h8' (le_trans (by exact_mod_cast (by omega : j - 1 ≤ s)) h.le)).le
  have h11 := mul_le_mul_of_nonneg_left h10 hπ.le
  rw [min_eq_left (by linarith)]

theorem below_row (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} {S : ℝ → ℂ} (hS : SF α Λ k (Fh Λ T ρ τ k) S)
    {q s j : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {x : ℝ} (h3 : q < j) (h4 : j ≤ s) (h5 : π * (row α j).A ≤ x)
    (h6 : x ≤ π * (row α (j-1)).A) :
    S (x - π*α) - S (x + π*α) = -(comb α (Fh Λ T ρ τ k) k x q +
      2 * ∑ i ∈ Finset.Ico q s, (((row α i).σ * Real.sinh (k * min (x - π * (row α i).A) 0) : ℝ) : ℂ) * Plane.ft (ρ i) k) := by
  have h7 : (j:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h4) h.le
  have hj1 : 1 ≤ j := by omega
  have hA := A_pred α (r := j-1) (by omega)
  rw [show j - 1 + 1 = j by omega] at hA
  rw [hS.cmb j hj1 h7 x h5 (by rw [hA]; exact h6), comb_Ico hL C k x h1 h3.le h7, min_sum hL k _ h h1 h3 h4 h5 h6]

/-- S(s-a) - S(s+a) for s = πA_q - y, 0 ≤ y ≤ πc_q, below an ordinary row q. -/
theorem below_run (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} {S : ℝ → ℂ} (hS : SF α Λ k (Fh Λ T ρ τ k) S)
    {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {x : ℝ} (hx1 : π * (row α q).d ≤ x) (hx2 : x ≤ π * (row α q).A) :
    S (x - π*α) - S (x + π*α) = -(comb α (Fh Λ T ρ τ k) k x q +
      2 * ∑ i ∈ Finset.Ico q s, (((row α i).σ * Real.sinh (k * min (x - π * (row α i).A) 0) : ℝ) : ℂ) * Plane.ft (ρ i) k) := by
  -- the row of x
  have ex : ∀ n, q + n + 1 ≤ s → π * (row α (q+n+1)).A ≤ x → S (x - π*α) - S (x + π*α) = -(comb α (Fh Λ T ρ τ k) k x q +
      2 * ∑ i ∈ Finset.Ico q s, (((row α i).σ * Real.sinh (k * min (x - π * (row α i).A) 0) : ℝ) : ℂ) * Plane.ft (ρ i) k) := by
    intro n
    induction n with
    | zero => exact fun h3 h4 => below_row hL C hS h h1 (j := q+0+1) (by omega) h3 h4 (by
        rw [show q + 0 + 1 - 1 = q by omega]; exact hx2)
    | succ n ih =>
      intro h3 h4
      rcases le_total (π * (row α (q+n+1)).A) x with h5 | h5
      · exact ih (by omega) h5
      · exact below_row hL C hS h h1 (j := q+(n+1)+1) (by omega) h3 h4 (by
          rw [show q + (n+1) + 1 - 1 = q + n + 1 by omega]; exact h5)
  have h3 := h.lt
  refine ex (s - q - 1) (by omega) ?_
  rw [show q + (s - q - 1) + 1 = s by omega, h.A_eq]; exact hx1

/-- The transform of 𝓛_{π+πA_q-y} - 𝓛_{π+πA_q+y} without the factor π/k: the term of log|sinh| and the four values of S. -/
def phE (α k : ℝ) (F : ℕ → ℂ) (S : ℝ → ℂ) (q : ℕ) (y : ℝ) : ℂ :=
  2 * Sh (row α q).A k * Real.sinh (k * y) - (row α q).σ * (2 * Real.sinh (k * y) * XU α k F q -
    (S (π * (row α q).A - y - π*α) - S (π * (row α q).A - y + π*α)) +
      (S (π * (row α q).A + y - π*α) - S (π * (row α q).A + y + π*α)))

/-- comb_q(πA+y) - comb_q(πA-y). -/
theorem comb_diff (F : ℕ → ℂ) (k : ℝ) (q : ℕ) (y : ℝ) :
    comb α F k (π * (row α q).A + y) q - comb α F k (π * (row α q).A - y) q = 2 * Real.sinh (k * y) *
      (XU α k F q + Ch (row α q).d k * XV α k F q - Ch (row α q).c k * XD α k F q) := by
  have e : ∀ b, Real.sinh (k * (π * b + y)) - Real.sinh (k * (π * b - y)) = 2 * Real.sinh (k * y) * Ch b k := fun b => by
    unfold Ch
    rw [show k * (π * b + y) = π * b * k + k * y by ring, show k * (π * b - y) = π * b * k - k * y by ring, Real.sinh_add,
      Real.sinh_sub]
    ring
  have h1 := congrArg Complex.ofReal (e 0)
  have h2 := congrArg Complex.ofReal (e (row α q).d)
  have h3 := congrArg Complex.ofReal (e (-(row α q).c))
  rw [Ch_even] at h3
  rw [show Ch 0 k = 1 by unfold Ch; simp] at h1
  unfold comb
  rw [show k * (π * (row α q).A + y - π * (row α q).A) = k * (π * 0 + y) by ring,
    show k * (π * (row α q).A - y - π * (row α q).A) = k * (π * 0 - y) by ring,
    show k * (π * (row α q).A + y - π * (row α q).c) = k * (π * (row α q).d + y) by unfold Step.d; ring,
    show k * (π * (row α q).A - y - π * (row α q).c) = k * (π * (row α q).d - y) by unfold Step.d; ring,
    show k * (π * (row α q).A + y - π * ((row α q).A + (row α q).c)) = k * (π * -(row α q).c + y) by ring,
    show k * (π * (row α q).A - y - π * ((row α q).A + (row α q).c)) = k * (π * -(row α q).c - y) by ring]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_ofNat] at h1 h2 h3
  linear_combination XU α k F q * h1 + XV α k F q * h2 - XD α k F q * h3

/-- The transform of E_q below an ordinary row: 2 T̂_q sinh(ky) - 2 Σ_{q<i<s} ρ̂_i sinh(k max(y-y_i,0)), y_i = π(A_q-A_i). -/
theorem phE_run (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} {S : ℝ → ℂ} (hS : SF α Λ k (Fh Λ T ρ τ k) S)
    {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α q).c) :
    phE α k (Fh Λ T ρ τ k) S q y = 2 * (Fh Λ T ρ τ k q + Plane.ft (ρ q) k) * Real.sinh (k * y) -
      2 * ∑ i ∈ Finset.Ioo q s, (Real.sinh (k * max (y - π * ((row α q).A - (row α i).A)) 0) : ℂ) * Plane.ft (ρ i) k := by
  have hπ := Real.pi_pos
  have h2 : (q:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h.lt.le) h.le
  have hF0 : Fh Λ T ρ τ k 0 = 1 := rfl
  have hD := X_cross' hL k hF0 h1 h2
  have hc := hL.c_pos h1 h2
  have e1 := below_run hL C hS h h1 (x := π * (row α q).A - y) (by unfold Step.d; linarith) (by linarith)
  have e2 := hS.cmb q h1 h2 (π * (row α q).A + y) (by linarith) (by linarith)
  have e3 := comb_diff (α := α) (Fh Λ T ρ τ k) k q y
  have hσ : ((row α q).σ : ℂ) * (row α q).σ = 1 := by exact_mod_cast sg_sq α q
  have hsum : ∑ i ∈ Finset.Ico q s, (((row α i).σ * Real.sinh (k * min (π * (row α q).A - y - π * (row α i).A) 0) : ℝ) : ℂ) *
      Plane.ft (ρ i) k = -((row α q).σ : ℂ) * Real.sinh (k * y) * Plane.ft (ρ q) k + ((row α q).σ : ℂ) *
        ∑ i ∈ Finset.Ioo q s, (Real.sinh (k * max (y - π * ((row α q).A - (row α i).A)) 0) : ℂ) * Plane.ft (ρ i) k := by
    rw [← Finset.sum_Ioo_add_eq_sum_Ico h.lt, Finset.mul_sum, add_comm]
    congr 1
    · rw [show π * (row α q).A - y - π * (row α q).A = -y by ring, min_eq_left (by linarith), mul_neg, Real.sinh_neg]
      push_cast; ring
    · refine Finset.sum_congr rfl fun i hi => ?_
      obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
      rw [(h.mid i h5 h6).2, show min (π * (row α q).A - y - π * (row α i).A) 0 =
        -max (y - π * ((row α q).A - (row α i).A)) 0 by
          rw [← min_neg_neg, neg_zero]; congr 1; ring, mul_neg, Real.sinh_neg]
      push_cast; ring
  unfold phE
  rw [e1, e2, hsum]
  linear_combination ((row α q).σ : ℂ) * e3 - 2 * Real.sinh (k * y) * (row α q).σ * hD +
    (2 * Real.sinh (k * y) * (Plane.ft (ρ q) k + Fh Λ T ρ τ k q - (Sh (row α q).A k : ℝ)) -
      2 * ∑ i ∈ Finset.Ioo q s, (Real.sinh (k * max (y - π * ((row α q).A - (row α i).A)) 0) : ℂ) * Plane.ft (ρ i) k) * hσ

/-- The transform of E_J at the terminal row: 2 T̂_J sinh(ky), and 2C_{c_J} T̂_J = Ĥ_{J-1}. -/
theorem phE_last (h : Complete α J) (C : Plane.Competitor α J T ρ τ) {k : ℝ} {S : ℝ → ℂ}
    (hS : SF α (J:ℕ∞) k (Fh J T ρ τ k) S) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α J).c) :
    phE α k (Fh J T ρ τ k) S J y = 2 * Plane.ft (T J) k * Real.sinh (k * y) ∧
      2 * (Ch (row α J).c k : ℂ) * Plane.ft (T J) k = Fh J T ρ τ k (J-1) := by
  have hπ := Real.pi_pos
  have hL := h.isLen
  have h1 := h.one_le
  have hF0 : Fh J T ρ τ k 0 = 1 := rfl
  have hcA : (row α J).c = (row α J).A := h.c_eq
  have hc := hL.c_pos h1 le_rfl
  have hπc := mul_pos hπ hc
  have hσ : ((row α J).σ : ℂ) * (row α J).σ = 1 := by exact_mod_cast sg_sq α J
  obtain ⟨t1, t2⟩ := C.jump_terminal h rfl k
  have hU := X_cross_u hL k hF0 h1 le_rfl
  have hS2 := congrArg Complex.ofReal (Sh_addition (row α J).A (row α J).c k)
  rw [← hcA] at hU hS2
  push_cast at hS2 hU
  rw [hS2] at hU
  refine ⟨?_, ?_⟩
  · have e1 : S (π * (row α J).A - y - π*α) - S (π * (row α J).A - y + π*α) =
        -(Real.sinh (k * (π * (row α J).A - y)) * XD α k (Fh J T ρ τ k) J) := by
      have h3 := hS.d hL h1 le_rfl (y := π * (row α J).A - y) (by
        rw [abs_of_nonneg (by rw [← hcA]; linarith)]; rw [← hcA]; linarith)
      rw [h.d_last, mul_zero, sub_zero, add_zero] at h3
      exact h3
    have e2 := hS.cmb J h1 le_rfl (π * (row α J).A + y) (by linarith) (by linarith)
    have e3 := comb_diff (α := α) (Fh J T ρ τ k) k J y
    have e4 : comb α (Fh J T ρ τ k) k (π * (row α J).A + y) J =
        Real.sinh (k * y) * (XU α k (Fh J T ρ τ k) J + XV α k (Fh J T ρ τ k) J) +
        Real.sinh (k * (π * (row α J).A - y)) * XD α k (Fh J T ρ τ k) J := by
      unfold comb
      rw [hcA, show k * (π * (row α J).A + y - π * (row α J).A) = k * y by ring,
        show k * (π * (row α J).A + y - π * ((row α J).A + (row α J).A)) = -(k * (π * (row α J).A - y)) by ring, Real.sinh_neg]
      push_cast; ring
    unfold phE
    rw [e1, e2, e4, ← hcA]
    linear_combination Real.sinh (k * y) * (row α J).σ * (t1 + t2) -
      2 * Real.sinh (k * y) * (Sh (row α J).c k - Plane.ft (T J) k) * hσ
  · linear_combination (-(row α J).σ : ℂ) * hU - Ch (row α J).c k * (row α J).σ * (t1 + t2) +
      (Fh J T ρ τ k (J-1) - 2 * Ch (row α J).c k * Plane.ft (T J) k) * hσ

/-- sinh(ky) cosh(k(t-y')) - sinh(k max(y-y',0)) cosh(kt) = ½ (sinh(k(t-M+m)) - sinh(k(t-M-m))), where M and m are the larger
and the smaller one of y and y'. -/
theorem src_trig (k t y y' : ℝ) :
    Real.sinh (k * y) * Real.cosh (k * (t - y')) - Real.sinh (k * max (y - y') 0) * Real.cosh (k * t) =
    (Real.sinh (k * (t - max y y' + min y y')) - Real.sinh (k * (t - max y y' - min y y'))) / 2 := by
  rcases le_total y y' with h | h
  · rw [max_eq_right (by linarith : y - y' ≤ 0), max_eq_right h, min_eq_left h, mul_zero, Real.sinh_zero,
      show k * (t - y' + y) = k * y + k * (t - y') by ring, show k * (t - y' - y) = -(k * y - k * (t - y')) by ring,
      Real.sinh_neg,
      Real.sinh_add, Real.sinh_sub]
    ring
  · rw [max_eq_left (by linarith : 0 ≤ y - y'), max_eq_left h, min_eq_right h,
      show k * (t - y + y') = k * t - k * y + k * y' by ring, show k * (t - y - y') = k * t - k * y - k * y' by ring,
      show k * (t - y') = k * t - k * y' by ring, show k * (y - y') = k * y - k * y' by ring]
    have e1 : Real.sinh (k * t - k * y + k * y') - Real.sinh (k * t - k * y - k * y') =
        2 * Real.cosh (k * t - k * y) * Real.sinh (k * y') := by
      rw [Real.sinh_add, Real.sinh_sub (k * t - k * y)]; ring
    rw [e1, Real.cosh_sub (k*t) (k*y'), Real.cosh_sub (k*t) (k*y), Real.sinh_sub (k*y) (k*y')]
    ring

/-! ### The exact formula -/

/-- The transform of K_y. -/
def Kh (t y k : ℝ) : ℝ := Real.sinh (y * k) / (k * Real.cosh (t * k))

/-- The kernel K_{t-M+m} - K_{t-M-m} with M = max(y,y'), m = min(y,y'). -/
def Ksrc (t y y' x : ℝ) : ℝ := KiL t (t - max y y' + min y y') x - KiL t (t - max y y' - min y y') x

/-- The transform of E_q(·,y) is that of K_y * (H_{q-1} + W) + Σ_{q<i<s} (K_{t-M+m} - K_{t-M-m}) * ρ_i, times π. -/
theorem src_run (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {k : ℝ} (hk : k ≠ 0) {S : ℝ → ℂ}
    (hS : SF α Λ k (Fh Λ T ρ τ k) S) {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α q).c) :
    ((π / k : ℝ) : ℂ) * phE α k (Fh Λ T ρ τ k) S q y = π * (Kh (π * (row α q).c) y k *
      (Fh Λ T ρ τ k (q-1) + Plane.ft (srcW α Λ T ρ τ q s) k) + ∑ i ∈ Finset.Ioo q s,
        ((Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) +
            min y (π * ((row α q).A - (row α i).A))) k -
          Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) -
            min y (π * ((row α q).A - (row α i).A))) k : ℝ) : ℂ) * Plane.ft (ρ i) k) := by
  have hm := mass_run hL C hk h h1
  have hC : (Real.cosh (π * (row α q).c * k) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [phE_run hL C hS h h1 h0 hy]
  have e1 : ∀ i, ((Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) +
      min y (π * ((row α q).A - (row α i).A))) k -
        Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) -
          min y (π * ((row α q).A - (row α i).A))) k : ℝ) : ℂ) * Plane.ft (ρ i) k =
            (2 * Real.sinh (k * y) / (k * Real.cosh (π * (row α q).c * k)) : ℂ) *
              ((Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k) -
              (2 / k : ℂ) * ((Real.sinh (k * max (y - π * ((row α q).A - (row α i).A)) 0) : ℂ) * Plane.ft (ρ i) k) := fun i => by
    have h2 := congrArg Complex.ofReal (src_trig k (π * (row α q).c) y (π * ((row α q).A - (row α i).A)))
    rw [show k * (π * (row α q).c - π * ((row α q).A - (row α i).A)) = k * (π * ((row α i).A - (row α q).d)) by
      unfold Step.d; ring] at h2
    unfold Kh
    simp only [mul_comm _ k] at hC ⊢
    push_cast at h2 hC ⊢
    generalize Complex.cosh (↑k * (↑π * ↑(row α q).c)) = Q at h2 hC ⊢
    generalize Complex.cosh (↑k * (↑π * (↑(row α i).A - ↑(row α q).d))) = Q' at h2 ⊢
    field_simp
    linear_combination -2 * Plane.ft (ρ i) k * h2
  rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  generalize ∑ i ∈ Finset.Ioo q s, (Real.sinh (k * max (y - π * ((row α q).A - (row α i).A)) 0) : ℂ) * Plane.ft (ρ i) k = B at *
  generalize ∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k = D at *
  unfold Ch at hm
  unfold Kh
  rw [mul_comm y k]
  push_cast at hm hC ⊢
  generalize Complex.cosh (↑π * ↑(row α q).c * ↑k) = Q at hm hC ⊢
  field_simp
  linear_combination (Complex.sinh (k * y)) * hm

theorem src_last (h : Complete α J) (C : Plane.Competitor α J T ρ τ) {k : ℝ} (hk : k ≠ 0) {S : ℝ → ℂ}
    (hS : SF α (J:ℕ∞) k (Fh J T ρ τ k) S) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α J).c) :
    ((π / k : ℝ) : ℂ) * phE α k (Fh J T ρ τ k) S J y = π * (Kh (π * (row α J).c) y k * Fh J T ρ τ k (J-1)) := by
  obtain ⟨e1, e2⟩ := phE_last h C hS h0 hy
  have hC : (Real.cosh (π * (row α J).c * k) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  rw [e1, ← e2]
  unfold Kh Ch
  rw [mul_comm y k]
  push_cast at hC ⊢
  generalize Complex.cosh (↑π * ↑(row α J).c * ↑k) = Q at hC ⊢
  field_simp

/-! ### The edges as functions -/

/-- The exponent 𝓛_b(x) = log|φ(x+ib)| - V(x+i(b-a)) - V(x+i(b+a)) at the height b = π + s. -/
def LP (α : ℝ) (μ : Measure Cyl) (s x : ℝ) : ℝ := Th x s - VP μ (s - π*α) x - VP μ (s + π*α) x

theorem ft_sub' {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    Plane.ft (fun x => f x - g x) k = Plane.ft f k - Plane.ft g k := by
  have e : (fun x => f x - g x) = fun x => f x + (-1) * g x := by funext x; ring
  rw [e, Plane.ft_add hf (hg.const_mul (-1)), Plane.ft_smul]
  push_cast; ring

theorem conv_integrable {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) : Integrable (Plane.conv f g) := by
  have h := hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  refine h.congr (Eventually.of_forall fun x => ?_)
  unfold Plane.conv convolution
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [ContinuousLinearMap.mul_apply']; ring)

/-- The transform of log|sinh((x+i(π+s₁))/2)| - log|sinh((x+i(π+s₂))/2)|. -/
theorem Th_ft {s₁ s₂ : ℝ} (h₁ : |s₁| ≤ π) (h₂ : |s₂| ≤ π) : Integrable (fun x => Th x s₁ - Th x s₂) ∧ ∀ k : ℝ, k ≠ 0 →
    Plane.ft (fun x => Th x s₁ - Th x s₂) k =
      ((-(π/k) * ((Real.cosh (k * s₁) - Real.cosh (k * s₂)) / Real.sinh (π * k)) : ℝ) : ℂ) := by
  have e : (fun x => Th x s₁ - Th x s₂) = fun x => ell ((π+s₁ : ℝ) : Circ) x - ell ((π+s₂ : ℝ) : Circ) x := by
    funext x; unfold ell; rw [Th_eq, Th_eq]; ring
  rw [e]
  refine ⟨(LineS.ell_int_x _).sub (LineS.ell_int_x _), fun k hk => ?_⟩
  rw [ft_sub' (LineS.ell_int_x _) (LineS.ell_int_x _), LineS.ell_ft hk, EC_pi h₁, EC_pi h₂]
  push_cast; ring

section Edges
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
include hL C

theorem LP_ft {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α q).c) :
    Integrable (fun x => LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x) ∧
      ∀ k : ℝ, k ≠ 0 →
        Plane.ft (fun x => LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x) k =
          ((π / k : ℝ) : ℂ) * phE α k (Fh Λ T ρ τ k) (fun s => SS k (mC (cylT α Λ ρ τ)) ((π + s : ℝ) : Circ)) q y := by
  have hπ := Real.pi_pos
  have hI := (hL.adm h1 h2).inv q le_rfl
  have hc := mul_pos hπ hI.c_pos
  have hcA := mul_le_mul_of_nonneg_left hI.c_le hπ.le
  have hA1 : π * (row α q).A + π * (row α q).c ≤ π := by
    have h3 := hL.A_le h1 h2
    obtain ⟨n, rfl⟩ : ∃ n, q = n + 1 := ⟨q - 1, by omega⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · change π * (1 - α) + π * α ≤ π; linarith
    · have h4 := A_pred α (r := n) hn
      have h5 := hL.A_le hn (le_trans (by exact_mod_cast Nat.le_succ n) h2)
      have h6 : (row α n).A ≤ 1 := by linarith [hL.pos]
      have h7 := mul_le_mul_of_nonneg_left h6 hπ.le
      rw [← h4, mul_add, mul_one] at h7
      exact h7
  obtain ⟨i1, f1⟩ := Th_ft (s₁ := π * (row α q).A - y) (s₂ := π * (row α q).A + y)
    (by rw [abs_of_nonneg (by linarith)]; linarith) (by rw [abs_of_nonneg (by linarith)]; linarith)
  obtain ⟨i2, f2⟩ := VP_ft hL C (π * (row α q).A + y - π*α) (π * (row α q).A - y - π*α)
  obtain ⟨i3, f3⟩ := VP_ft hL C (π * (row α q).A + y + π*α) (π * (row α q).A - y + π*α)
  have e : (fun x => LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x) = fun x =>
      ((Th x (π * (row α q).A - y) - Th x (π * (row α q).A + y)) +
        (VP (cylT α Λ ρ τ) (π * (row α q).A + y - π*α) x - VP (cylT α Λ ρ τ) (π * (row α q).A - y - π*α) x)) +
          (VP (cylT α Λ ρ τ) (π * (row α q).A + y + π*α) x - VP (cylT α Λ ρ τ) (π * (row α q).A - y + π*α) x) := by
    funext x; unfold LP; ring
  rw [e]
  have i12 : Integrable fun x => (Th x (π * (row α q).A - y) - Th x (π * (row α q).A + y)) +
      (VP (cylT α Λ ρ τ) (π * (row α q).A + y - π*α) x - VP (cylT α Λ ρ τ) (π * (row α q).A - y - π*α) x) := i1.add i2
  refine ⟨i12.add i3, fun k hk => ?_⟩
  have hF := (sF_strings (q := k) hL C hk).four hL h1 h2 (y := y) (by rw [abs_of_nonneg h0]; exact hy)
  rw [Plane.ft_add i12 i3, Plane.ft_add i1 i2, f1 k hk, f2 k hk, f3 k hk]
  have e2 : (Real.cosh (k * (π * (row α q).A - y)) - Real.cosh (k * (π * (row α q).A + y))) / Real.sinh (π * k) =
      -(2 * Sh (row α q).A k * Real.sinh (k * y)) := by
    unfold Sh
    rw [ite_eq_right hk, show k * (π * (row α q).A - y) = π * (row α q).A * k - k * y by ring,
      show k * (π * (row α q).A + y) = π * (row α q).A * k + k * y by ring, Real.cosh_sub, Real.cosh_add]
    ring
  rw [e2]
  unfold phE
  beta_reduce at hF ⊢
  push_cast at hF ⊢
  linear_combination (π / k : ℂ) * hF

/-- **The exact formula below an ordinary row.**  For 0 ≤ y ≤ t = πc_q and almost every x,
𝓛_{π+πA_q-y} - 𝓛_{π+πA_q+y} = π [K_y * (H_{q-1} + W) + Σ_{q<i<s} (K_{t-M_i+m_i} - K_{t-M_i-m_i}) * ρ_i], where H_0 = δ_0,
M_i ≥ m_i are the numbers y and π(A_q-A_i), and every term is nonnegative. -/
theorem edge_run {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α q).c) :
    ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x =
      π * ((if q = 1 then KiL (π * (row α q).c) y x else Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x) +
        Plane.conv (KiL (π * (row α q).c) y) (srcW α Λ T ρ τ q s) x +
          ∑ i ∈ Finset.Ioo q s, Plane.conv (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) (ρ i) x) := by
  have hπ := Real.pi_pos
  have h2 : (q:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h.lt.le) h.le
  have hc := mul_pos hπ (hL.c_pos h1 h2)
  obtain ⟨i1, f1⟩ := LP_ft hL C h1 h2 h0 hy
  obtain ⟨iK, fK⟩ := KiL_ft hc (y := y) (by rwa [abs_of_nonneg h0])
  -- the kernels of the run
  have hs : ∀ i ∈ Finset.Ioo q s, Integrable (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) ∧ ∀ k : ℝ, k ≠ 0 →
      Plane.ft (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) k =
        ((Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) +
            min y (π * ((row α q).A - (row α i).A))) k -
          Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) -
            min y (π * ((row α q).A - (row α i).A))) k : ℝ) : ℂ) := fun i hi => by
    obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
    have a1 := hL.A_strict h1 h5 (le_trans (by exact_mod_cast h6.le) h.le)
    have a2 := hL.A_strict (h1.trans h5.le) h6 h.le
    rw [h.A_eq] at a2
    have a3 : 0 ≤ π * ((row α q).A - (row α i).A) := mul_nonneg hπ.le (by linarith)
    have a4 : π * ((row α q).A - (row α i).A) ≤ π * (row α q).c :=
      mul_le_mul_of_nonneg_left (by unfold Step.d at a2; linarith) hπ.le
    have b1 : max y (π * ((row α q).A - (row α i).A)) ≤ π * (row α q).c := max_le hy a4
    have b2 : 0 ≤ min y (π * ((row α q).A - (row α i).A)) := le_min h0 a3
    have b3 : min y (π * ((row α q).A - (row α i).A)) ≤ max y (π * ((row α q).A - (row α i).A)) := min_le_max
    obtain ⟨j1, g1⟩ := KiL_ft hc
      (y := π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) + min y (π * ((row α q).A - (row α i).A)))
      (abs_le.2 ⟨by linarith, by linarith⟩)
    obtain ⟨j2, g2⟩ := KiL_ft hc
      (y := π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) - min y (π * ((row α q).A - (row α i).A)))
      (abs_le.2 ⟨by linarith, by linarith⟩)
    refine ⟨j1.sub j2, fun k hk => ?_⟩
    have g3 := ft_sub' j1 j2 k
    rw [g1 k hk, g2 k hk, ← Complex.ofReal_sub] at g3
    exact g3
  have hρ : ∀ i ∈ Finset.Ioo q s, Integrable (ρ i) := fun i hi => by
    obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
    exact C.int_ρ i (h1.trans h5.le) (le_trans (by exact_mod_cast h6.le) h.le)
  have iW := srcW_int C h h1
  have hH : 1 ≤ q - 1 → Integrable (Plane.holes Λ T ρ τ (q-1)) := fun h3 =>
    C.int_H h3 (le_trans (by exact_mod_cast Nat.sub_le q 1) h2)
  -- the first source
  have i2 : Integrable (fun x => if q = 1 then KiL (π * (row α q).c) y x else
      Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x) ∧ ∀ k : ℝ, k ≠ 0 →
        Plane.ft (fun x => if q = 1 then KiL (π * (row α q).c) y x else
          Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x) k =
            Kh (π * (row α q).c) y k * Fh Λ T ρ τ k (q-1) := by
    by_cases hq : q = 1
    · simp only [ite_eq_left hq]
      refine ⟨iK, fun k hk => ?_⟩
      rw [fK k hk, hq]
      unfold Kh Fh
      simp
    · simp only [ite_eq_right hq]
      have h3 := hH (by omega)
      refine ⟨conv_integrable iK h3, fun k hk => ?_⟩
      rw [Plane.ft_conv iK h3, fK k hk, Fh_of Λ T ρ τ k (by omega)]
      rfl
  have i3 := conv_integrable iK iW
  have i4 : ∀ i ∈ Finset.Ioo q s, Integrable (Plane.conv (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) (ρ i)) :=
    fun i hi => conv_integrable (hs i hi).1 (hρ i hi)
  have i5 : Integrable fun x => ∑ i ∈ Finset.Ioo q s,
      Plane.conv (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) (ρ i) x := integrable_finsetSum _ i4
  have i23 : Integrable fun x => (if q = 1 then KiL (π * (row α q).c) y x else
      Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x) +
        Plane.conv (KiL (π * (row α q).c) y) (srcW α Λ T ρ τ q s) x := i2.1.add i3
  refine ae_of_ft i1 ((i23.add i5).const_mul π) fun k hk => ?_
  rw [f1 k hk, src_run hL C hk (sF_strings (q := k) hL C hk) h h1 h0 hy, Plane.ft_smul]
  have g5 := Plane.ft_add i23 i5 k
  have g4 := Plane.ft_add i2.1 i3 k
  rw [Plane.ft_sum _ i4 k] at g5
  refine congrArg _ (Eq.trans ?_ g5.symm)
  rw [g4, i2.2 k hk, Plane.ft_conv iK iW, fK k hk]
  have g6 : ∑ i ∈ Finset.Ioo q s, Plane.ft (Plane.conv (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) (ρ i)) k =
      ∑ i ∈ Finset.Ioo q s, ((Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) +
            min y (π * ((row α q).A - (row α i).A))) k -
          Kh (π * (row α q).c) (π * (row α q).c - max y (π * ((row α q).A - (row α i).A)) -
            min y (π * ((row α q).A - (row α i).A))) k : ℝ) : ℂ) * Plane.ft (ρ i) k := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Plane.ft_conv (hs i hi).1 (hρ i hi), (hs i hi).2 k hk]
  rw [g6, mul_add]
  rfl

/-- **The exact formula at the terminal row.**  𝓛_{π+πA_J-y} - 𝓛_{π+πA_J+y} = π K_y * H_{J-1} for 0 ≤ y ≤ πc_J and almost
every x. -/
theorem edge_last {q : ℕ} (h : (q:ℕ∞) = Λ) {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ π * (row α q).c) :
    ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x =
      π * (if q = 1 then KiL (π * (row α q).c) y x else Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x) := by
  subst h
  have hπ := Real.pi_pos
  have hJ : Complete α q := hL.complete
  have h1 := hJ.one_le
  have hc := mul_pos hπ (hL.c_pos h1 le_rfl)
  obtain ⟨i1, f1⟩ := LP_ft hL C h1 le_rfl h0 hy
  obtain ⟨iK, fK⟩ := KiL_ft hc (y := y) (by rwa [abs_of_nonneg h0])
  have i2 : Integrable (fun x => if q = 1 then KiL (π * (row α q).c) y x else
      Plane.conv (KiL (π * (row α q).c) y) (Plane.holes (q:ℕ∞) T ρ τ (q-1)) x) ∧ ∀ k : ℝ, k ≠ 0 →
        Plane.ft (fun x => if q = 1 then KiL (π * (row α q).c) y x else
          Plane.conv (KiL (π * (row α q).c) y) (Plane.holes (q:ℕ∞) T ρ τ (q-1)) x) k =
            Kh (π * (row α q).c) y k * Fh q T ρ τ k (q-1) := by
    by_cases hq : q = 1
    · simp only [ite_eq_left hq]
      refine ⟨iK, fun k hk => ?_⟩
      rw [fK k hk, hq]
      unfold Kh Fh
      simp
    · simp only [ite_eq_right hq]
      have h3 : Integrable (Plane.holes (q:ℕ∞) T ρ τ (q-1)) := C.int_H (by omega) (by exact_mod_cast Nat.sub_le q 1)
      refine ⟨conv_integrable iK h3, fun k hk => ?_⟩
      rw [Plane.ft_conv iK h3, fK k hk, Fh_of _ T ρ τ k (by omega)]
      rfl
  refine ae_of_ft i1 (i2.1.const_mul π) fun k hk => ?_
  rw [f1 k hk, src_last hJ C hk (sF_strings (q := k) hL C hk) h0 hy, Plane.ft_smul, i2.2 k hk]

end Edges

/-! ### The lower bound -/

theorem conv_nonneg_of {k f : ℝ → ℝ} (hk : ∀ x, x ≠ 0 → 0 ≤ k x) (hf : ∀ᵐ x, 0 ≤ f x) (x : ℝ) : 0 ≤ Plane.conv k f x := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hf, Measure.ae_ne volume x] with u hu hx
  exact mul_nonneg (hk _ (sub_ne_zero.2 hx.symm)) hu

theorem conv_mono_of {k k' f : ℝ → ℝ} (ik : Integrable k) (ik' : Integrable k') (jf : Integrable f) (hk : ∀ x, x ≠ 0 → k x ≤ k' x)
    (hf : ∀ᵐ x, 0 ≤ f x) : ∀ᵐ x, Plane.conv k f x ≤ Plane.conv k' f x := by
  have h1 := jf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) ik
  have h2 := jf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) ik'
  filter_upwards [h1, h2] with x h3 h4
  have e : ∀ g : ℝ → ℝ, (fun u => (ContinuousLinearMap.mul ℝ ℝ) (f u) (g (x - u))) = fun u => g (x - u) * f u := fun g => by
    funext u; rw [ContinuousLinearMap.mul_apply', mul_comm]
  have h5 : Integrable fun u => k (x - u) * f u := by rw [← e]; exact h3
  have h6 : Integrable fun u => k' (x - u) * f u := by rw [← e]; exact h4
  refine integral_mono_ae h5 h6 ?_
  filter_upwards [hf, Measure.ae_ne volume x] with u hu hx
  exact mul_le_mul_of_nonneg_right (hk _ (sub_ne_zero.2 hx.symm)) hu

/-- K_y ≥ (4t/π) sin(πy/2t) s, convolved with H_{q-1}. -/
theorem first_ge (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {y : ℝ} (h0 : 0 ≤ y)
    (hy : y ≤ π * (row α q).c) : ∀ᵐ x : ℝ, 4 * (row α q).c * Real.sin (y / (2 * (row α q).c)) * tieP α (Plane.holes Λ T ρ τ) q x ≤
      if q = 1 then KiL (π * (row α q).c) y x else Plane.conv (KiL (π * (row α q).c) y) (Plane.holes Λ T ρ τ (q-1)) x := by
  have hπ := Real.pi_pos
  have hc0 := hL.c_pos h1 h2
  have hc := mul_pos hπ hc0
  have hK : ∀ x : ℝ, x ≠ 0 → 4 * (row α q).c * Real.sin (y / (2 * (row α q).c)) * sP (row α q).c x ≤ KiL (π * (row α q).c) y x :=
    fun x hx => by
      have h3 := KiL_ge hc h0 hy hx
      rw [show 4 * (π * (row α q).c) / π = 4 * (row α q).c by field_simp,
        show π / (2 * (π * (row α q).c)) * y = y / (2 * (row α q).c) by field_simp, ← sP_eq hc0] at h3
      exact h3
  by_cases hq : q = 1
  · filter_upwards [Measure.ae_ne volume (0:ℝ)] with x hx
    unfold tieP
    rw [ite_eq_left hq, ite_eq_left hq]
    have h3 := hK x hx
    rw [hq] at h3 ⊢
    exact h3
  · have iK := (KiL_ft hc (y := y) (by rwa [abs_of_nonneg h0])).1
    have h3 : 1 ≤ q - 1 := by omega
    have h4 : ((q-1:ℕ):ℕ∞) ≤ Λ := le_trans (by exact_mod_cast Nat.sub_le q 1) h2
    filter_upwards [conv_mono_of ((den_sP hc0).int.const_mul (4 * (row α q).c * Real.sin (y / (2 * (row α q).c)))) iK
      (C.int_H h3 h4) hK
      (C.H_nonneg h3 h4)] with x hx
    unfold tieP
    rw [ite_eq_right hq, ite_eq_right hq]
    refine le_trans (le_of_eq ?_) hx
    unfold Plane.conv
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only; ring)

/-- **The strict comparison of the two edges π + πA_q ± y of every row.**  For 0 ≤ y ≤ πc_q and almost every x,
𝓛_{π+πA_q-y}(x) ≥ 𝓛_{π+πA_q+y}(x) + 4πc_q sin(y/(2c_q)) P_q(x). -/
theorem edge_ge (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {y : ℝ} (h0 : 0 ≤ y)
    (hy : y ≤ π * (row α q).c) : ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x +
      4 * π * (row α q).c * Real.sin (y / (2 * (row α q).c)) * tieP α (Plane.holes Λ T ρ τ) q x ≤
        LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x := by
  have hπ := Real.pi_pos
  have hc := mul_pos hπ (hL.c_pos h1 h2)
  have hF := first_ge hL C h1 h2 h0 hy
  rcases h2.lt_or_eq with hlt | heq
  · obtain ⟨s, h⟩ := run_exists hL h1 hlt
    have hW : ∀ x : ℝ, 0 ≤ Plane.conv (KiL (π * (row α q).c) y) (srcW α Λ T ρ τ q s) x := by
      refine conv_nonneg_of (fun x hx => ?_) (srcW_nonneg C h h1)
      have h3 := KiL_mono hc (show -(π * (row α q).c) ≤ 0 by linarith) h0 hy hx
      rwa [KiL_zero] at h3
    have hR : ∀ i ∈ Finset.Ioo q s, ∀ x : ℝ,
        0 ≤ Plane.conv (Ksrc (π * (row α q).c) y (π * ((row α q).A - (row α i).A))) (ρ i) x := fun i hi => by
      obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
      have h7 : (i:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h6.le) h.le
      have a1 := hL.A_strict h1 h5 h7
      have a2 := hL.A_strict (h1.trans h5.le) h6 h.le
      rw [h.A_eq] at a2
      have a3 : 0 ≤ π * ((row α q).A - (row α i).A) := mul_nonneg hπ.le (by linarith)
      have a4 : π * ((row α q).A - (row α i).A) ≤ π * (row α q).c :=
        mul_le_mul_of_nonneg_left (by unfold Step.d at a2; linarith) hπ.le
      have b1 : max y (π * ((row α q).A - (row α i).A)) ≤ π * (row α q).c := max_le hy a4
      have b2 : 0 ≤ min y (π * ((row α q).A - (row α i).A)) := le_min h0 a3
      have b3 : min y (π * ((row α q).A - (row α i).A)) ≤ max y (π * ((row α q).A - (row α i).A)) := min_le_max
      refine conv_nonneg_of (fun x hx => ?_) ((C.ρ_mem i (h1.trans h5.le) h7).mono fun x hx => hx.1)
      exact sub_nonneg.2 (KiL_mono hc (by linarith) (by linarith) (by linarith) hx)
    filter_upwards [hF, edge_run hL C h h1 h0 hy] with x hx hE
    have h3 := Finset.sum_nonneg fun i hi => hR i hi x
    have h4 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add hx (hW x)) h3) hπ.le
    rw [← hE] at h4
    linarith
  · filter_upwards [hF, edge_last hL C heq h0 hy] with x hx hE
    have h4 := mul_le_mul_of_nonneg_left hx hπ.le
    rw [← hE] at h4
    linarith

/-! ### Comparison along an orbit -/

/-- The distance of the height π + πp from π modulo 2π, in units of π. -/
def nd (p : ℝ) : ℝ := dpi (π + π * p) / π

theorem nd_of {w : ℝ} (hw : |w| ≤ 1) (n : ℤ) : nd (w + 2 * n) = |w| := by
  have hπ := Real.pi_pos
  have h := abs_le.1 hw
  unfold nd
  rw [div_eq_iff hπ.ne']
  rcases le_total w 0 with h0 | h0
  · rw [show π + π * (w + 2 * n) = π * (1 + w) + 2 * π * n by ring, dpi_eq (by rw [abs_of_nonneg (by linarith)]; linarith),
      abs_of_nonneg (by linarith : 0 ≤ 1 + w), abs_of_nonpos h0]
    ring
  · rw [show π + π * (w + 2 * n) = π * (w - 1) + 2 * π * (n + 1 : ℤ) by push_cast; ring,
      dpi_eq (by rw [abs_of_nonpos (by linarith)]; linarith), abs_of_nonpos (by linarith : w - 1 ≤ 0), abs_of_nonneg h0]
    ring

theorem nd_rep (p : ℝ) : ∃ (w : ℝ) (n : ℤ), |w| ≤ 1 ∧ p = w + 2 * n := by
  refine ⟨p - 2 * round (p/2), round (p/2), ?_, by ring⟩
  have h := abs_sub_round (p/2)
  rw [show p - 2 * (round (p/2) : ℝ) = 2 * (p/2 - round (p/2)) by ring, abs_mul, abs_two]
  linarith

/-- Two relations between edges at the offsets πp from π: W p p' stands for 𝓛_p ≤ 𝓛_{p'}, S for a strict comparison with a margin.
The last field is the comparison of the edges πA_q ± y of one row. -/
structure EdgeRel (α : ℝ) (Λ : ℕ∞) (W S : ℝ → ℝ → Prop) : Prop where
  refl : ∀ p, W p p
  trans : ∀ {p q r}, W p q → W q r → W p r
  neg : ∀ p, W p (-p)
  weak : ∀ {p q}, S p q → W p q
  strict : ∀ {p q r}, S p q → W q r → S p r
  one : ∀ q : ℕ, 1 ≤ q → (q:ℕ∞) ≤ Λ → ∀ p, (row α q).A < p → p ≤ (row α q).A + (row α q).c → S p (2 * (row α q).A - p)

/-- For 0 < k < u_q a residue D of σkα lies outside (-c_q, A_q+c_q). -/
theorem gap_u {q : ℕ} (hI : (row α q).Inv) {k : ℕ} (h0 : 0 < k) (h1 : k < (row α q).u) {D : ℝ}
    (h : ∃ n : ℤ, D + (row α q).σ * k * α = n) : (row α q).A + (row α q).c ≤ D ∨ D ≤ -(row α q).c := by
  obtain ⟨a, e, h2, h3⟩ := (lattice hI (k:ℤ) D).1 (by simpa using h)
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  have hv := hI.v_pos
  have hv' : (1:ℤ) ≤ (row α q).v := by exact_mod_cast hv
  have hu' : (k:ℤ) < (row α q).u := by exact_mod_cast h1
  have hk' : (0:ℤ) < k := by exact_mod_cast h0
  rcases le_or_gt a 0 with ha | ha
  · right
    have he : 1 ≤ e := by
      by_contra hcon
      have : e ≤ 0 := by omega
      nlinarith [mul_nonneg (neg_nonneg.2 ha) (show (0:ℤ) ≤ (row α q).u by omega),
        mul_nonneg (neg_nonneg.2 this) (show (0:ℤ) ≤ (row α q).v by omega)]
    have ha' : (a:ℝ) ≤ 0 := by exact_mod_cast ha
    have he' : (1:ℝ) ≤ e := by exact_mod_cast he
    rw [h3]; nlinarith
  · left
    have he : e ≤ -1 := by
      by_contra hcon
      have : 0 ≤ e := by omega
      nlinarith [mul_nonneg (show 0 ≤ a - 1 by omega) (show (0:ℤ) ≤ (row α q).u by omega),
        mul_nonneg this (show (0:ℤ) ≤ (row α q).v by omega)]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have he' : (e:ℝ) ≤ -1 := by exact_mod_cast he
    rw [h3]; nlinarith

/-- For 0 < k < v_q a residue D of σkα lies outside (-(A_q+c_q), A_q). -/
theorem gap_v {q : ℕ} (hI : (row α q).Inv) {k : ℕ} (h0 : 0 < k) (h1 : k < (row α q).v) {D : ℝ}
    (h : ∃ n : ℤ, D + (row α q).σ * k * α = n) : (row α q).A ≤ D ∨ D ≤ -((row α q).A + (row α q).c) := by
  obtain ⟨a, e, h2, h3⟩ := (lattice hI (k:ℤ) D).1 (by simpa using h)
  have hc := hI.c_pos
  have hA := hc.trans_le hI.c_le
  have hv' : (k:ℤ) < (row α q).v := by exact_mod_cast h1
  have hk' : (0:ℤ) < k := by exact_mod_cast h0
  have hu' : (0:ℤ) ≤ (row α q).u := by positivity
  rcases le_or_gt e 0 with he | he
  · left
    have ha : 1 ≤ a := by
      by_contra hcon
      have : a ≤ 0 := by omega
      nlinarith [mul_nonneg (neg_nonneg.2 this) hu', mul_nonneg (neg_nonneg.2 he) (show (0:ℤ) ≤ (row α q).v by omega)]
    have ha' : (1:ℝ) ≤ a := by exact_mod_cast ha
    have he' : (e:ℝ) ≤ 0 := by exact_mod_cast he
    rw [h3]; nlinarith
  · right
    have ha : a ≤ -1 := by
      by_contra hcon
      have : 0 ≤ a := by omega
      nlinarith [mul_nonneg this hu', mul_nonneg (show 0 ≤ e - 1 by omega) (show (0:ℤ) ≤ (row α q).v by omega)]
    have ha' : (a:ℝ) ≤ -1 := by exact_mod_cast ha
    have he' : (1:ℝ) ≤ e := by exact_mod_cast he
    rw [h3]; nlinarith

/-- u_q steps change the offset by -2σA_q, v_q steps by 2σc_q. -/
theorem steps_uv {q : ℕ} (hI : (row α q).Inv) : (∃ n : ℤ, (row α q).u * α = -(row α q).σ * (row α q).A + n) ∧
    ∃ n : ℤ, (row α q).v * α = (row α q).σ * (row α q).c + n := by
  have hσ := sg_sq α q
  obtain ⟨n₁, h1⟩ := (lattice hI ((row α q).u : ℤ) (row α q).A).2 ⟨1, 0, by ring, by push_cast; ring⟩
  obtain ⟨n₂, h2⟩ := (lattice hI ((row α q).v : ℤ) (-(row α q).c)).2 ⟨0, 1, by ring, by push_cast; ring⟩
  push_cast at h1 h2
  rcases sg_cases α q with h | h <;> rw [h] at h1 h2 ⊢
  · exact ⟨⟨n₁, by linarith⟩, ⟨n₂, by linarith⟩⟩
  · exact ⟨⟨-n₁, by push_cast; linarith⟩, ⟨-n₂, by push_cast; linarith⟩⟩

/-- A step from A_q to A_s contains every number in between. -/
theorem exists_between_rows {A : ℕ → ℝ} {q s : ℕ} (h : q < s) {x : ℝ} (h1 : A s < x) (h2 : x ≤ A q) :
    ∃ i, q < i ∧ i ≤ s ∧ A i < x ∧ x ≤ A (i-1) := by
  induction s, h using Nat.le_induction with
  | base => exact ⟨q+1, by omega, le_rfl, h1, by simpa using h2⟩
  | succ s hs ih =>
    rcases lt_or_ge (A s) x with h3 | h3
    · obtain ⟨i, a1, a2, a3, a4⟩ := ih h3
      exact ⟨i, a1, by omega, a3, a4⟩
    · exact ⟨s+1, by omega, le_rfl, h1, by simpa using h3⟩

section Rel
variable {W S : ℝ → ℝ → Prop} (hL : IsLen α Λ) (R : EdgeRel α Λ W S)
include hL R

/-- The comparison of the edges P and P - 2c_q for A_q < P ≤ A_q + c_q, by recursion along the run below q. -/
theorem EdgeRel.far {t : ℝ} {N₀ : ℕ} (hN1 : 1 ≤ N₀) (hN : (row α N₀).A ≤ t ∨ Λ = N₀) : ∀ (n q : ℕ) (P : ℝ), N₀ ≤ q + n →
    1 ≤ q → (q:ℕ∞) ≤ Λ → (row α q).A < P → P ≤ (row α q).A + (row α q).c → |P - 2 * (row α q).c| = t →
      S P (P - 2 * (row α q).c) := by
  have hstep : ∀ (q : ℕ) (P : ℝ), 1 ≤ q → (q:ℕ∞) ≤ Λ → (row α q).A < P → P ≤ (row α q).A + (row α q).c →
      W (2 * (row α q).A - P) (P - 2 * (row α q).c) → S P (P - 2 * (row α q).c) :=
    fun q P h1 h2 h3 h4 h5 => R.strict (R.one q h1 h2 P h3 h4) h5
  -- the last row
  have hend : ∀ (q : ℕ) (P : ℝ), 1 ≤ q → (q:ℕ∞) = Λ → W (2 * (row α q).A - P) (P - 2 * (row α q).c) := fun q P h1 h2 => by
    have h3 := (hL.last q h2.symm).2
    unfold Step.d at h3
    have h4 := R.neg (2 * (row α q).A - P)
    rwa [show -(2 * (row α q).A - P) = P - 2 * (row α q).c by linarith] at h4
  have hlt : ∀ (q : ℕ) (P : ℝ), 1 ≤ q → (q:ℕ∞) ≤ Λ → (row α q).A < P → P ≤ (row α q).A + (row α q).c →
      |P - 2 * (row α q).c| < (row α q).A := fun q P h1 h2 h3 h4 => by
    have hI := (hL.adm h1 h2).inv q le_rfl
    have h5 := hI.c_pos
    have h6 := hI.c_le
    rw [abs_lt]; constructor <;> linarith
  intro n
  induction n with
  | zero =>
    intro q P h0 h1 h2 h3 h4 h5
    refine hstep q P h1 h2 h3 h4 (hend q P h1 (le_antisymm h2 ?_))
    rcases hN with h6 | h6
    · exfalso
      have h7 := hlt q P h1 h2 h3 h4
      have h8 : (row α q).A ≤ (row α N₀).A := by
        rcases (show N₀ ≤ q by omega).eq_or_lt with rfl | h9
        · exact le_rfl
        · exact (hL.A_strict hN1 h9 h2).le
      linarith
    · rw [h6]; exact_mod_cast (show N₀ ≤ q by omega)
  | succ n ih =>
    intro q P h0 h1 h2 h3 h4 h5
    refine hstep q P h1 h2 h3 h4 ?_
    rcases h2.lt_or_eq with h6 | h6
    · obtain ⟨s, hs⟩ := run_exists hL h1 h6
      have hI := (hL.adm h1 h2).inv q le_rfl
      have hd : (row α q).d = (row α q).A - (row α q).c := rfl
      rcases (show (row α q).d ≤ 2 * (row α q).A - P by linarith).eq_or_lt with h7 | h7
      · rw [show P - 2 * (row α q).c = 2 * (row α q).A - P by linarith]
        exact R.refl _
      · obtain ⟨i, a1, a2, a3, a4⟩ := exists_between_rows (A := fun i => (row α i).A) hs.lt (x := 2 * (row α q).A - P)
          (by rw [hs.A_eq]; exact h7) (by linarith)
        have hi1 : 1 ≤ i := by omega
        have hiΛ : (i:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast a2) hs.le
        have hA := A_pred α (r := i-1) (by omega)
        rw [show i - 1 + 1 = i by omega] at hA
        rw [← hA] at a4
        rcases a2.eq_or_lt with rfl | a5
        · have h8 := R.weak (R.one i hi1 hiΛ _ a3 a4)
          rw [hs.A_eq] at h8
          rwa [show 2 * (row α q).d - (2 * (row α q).A - P) = P - 2 * (row α q).c by rw [hd]; ring] at h8
        · have hc := (hs.mid i a1 a5).1
          have e1 : 2 * (row α q).A - P - 2 * (row α i).c = -(P - 2 * (row α q).c) := by rw [hc, hd]; ring
          have h8 := R.weak (ih i (2 * (row α q).A - P) (by omega) hi1 hiΛ a3 a4 (by rw [e1, abs_neg]; exact h5))
          rw [e1] at h8
          have h9 := R.trans h8 (R.neg _)
          rwa [neg_neg] at h9
    · exact hend q P h1 h6

theorem EdgeRel.far' {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {P : ℝ} (h3 : (row α q).A < P) (h4 : P ≤ (row α q).A + (row α q).c)
    (h5 : Λ = ⊤ → P - 2 * (row α q).c ≠ 0) : S P (P - 2 * (row α q).c) := by
  induction Λ using ENat.recTopCoe with
  | top =>
    obtain ⟨r, hr⟩ := exists_A_lt hL (abs_pos.2 (h5 rfl))
    exact R.far hL (N₀ := r+1) (by omega) (Or.inl hr.le) (r+1) q P (by omega) h1 h2 h3 h4 rfl
  | coe J => exact R.far hL (N₀ := J) (hL.last J rfl).1 (Or.inr rfl) J q P (by omega) h1 h2 h3 h4 rfl

theorem EdgeRel.to_abs {p q : ℝ} (h : S p q) : S p |q| := by
  rcases abs_choice q with h1 | h1 <;> rw [h1]
  · exact h
  · exact R.strict h (R.neg q)

omit R in
/-- Two edges of one orbit of a rational rotation with distances at most πA_J from π are tied. -/
theorem last_tie (h : Complete α J) {w w' : ℝ} {m : ℕ} {n : ℤ} (hw : |w| ≤ |w'|) (hw' : |w'| ≤ (row α J).A)
    (e : 2 * m * α = w' - w + 2 * n) : |w| = |w'| := by
  have hI := h.inv J le_rfl
  have hσ := sg_sq α J
  have hA := hI.c_pos.trans_le hI.c_le
  by_contra hne
  have hlt : |w| < |w'| := lt_of_le_of_ne hw hne
  obtain ⟨a, b, h2, h3⟩ := (lattice hI (m:ℤ) ((row α J).σ * (w - w') / 2)).1 (by
    rcases sg_cases α J with h4 | h4 <;> rw [h4]
    · exact ⟨n, by push_cast; linarith⟩
    · exact ⟨-n, by push_cast; linarith⟩)
  rw [h.c_eq, ← sub_mul] at h3
  have h5 : |(row α J).σ * (w - w') / 2| < (row α J).A := by
    have h6 : |(row α J).σ| = 1 := by rcases sg_cases α J with h4 | h4 <;> rw [h4] <;> norm_num
    rw [abs_div, abs_mul, h6, one_mul, abs_two]
    have := abs_sub w w'
    linarith
  rw [h3, abs_mul, abs_of_pos hA] at h5
  have h7 : |((a:ℝ) - b)| < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) hA.le
    linarith
  have h8 : a - b = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h7)
  have h9 : ((a:ℝ) - b) = 0 := by exact_mod_cast h8
  rw [h9, zero_mul] at h3
  have h10 : (row α J).σ ≠ 0 := by rcases sg_cases α J with h4 | h4 <;> rw [h4] <;> norm_num
  have h11 : w - w' = 0 := by
    have : (row α J).σ * (w - w') = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left h10
  exact hne (by rw [sub_eq_zero.1 h11])

omit R in
/-- The row of a distance P: A_q < P ≤ A_q + c_q. -/
theorem row_of {P : ℝ} (hP : P ≤ 1) (h0 : 0 < P) (h : ∀ J : ℕ, Λ = J → (row α J).A < P) :
    ∃ q : ℕ, 1 ≤ q ∧ (q:ℕ∞) ≤ Λ ∧ (row α q).A < P ∧ P ≤ (row α q).A + (row α q).c := by
  obtain ⟨s, hs1, hsΛ, hs⟩ : ∃ s : ℕ, 1 ≤ s ∧ (s:ℕ∞) ≤ Λ ∧ (row α s).A < P := by
    induction Λ using ENat.recTopCoe with
    | top =>
      obtain ⟨r, hr⟩ := exists_A_lt hL h0
      exact ⟨r+1, by omega, le_top, hr⟩
    | coe J => exact ⟨J, (hL.last J rfl).1, le_rfl, h J rfl⟩
  rcases lt_or_ge (row α 1).A P with h1 | h1
  · exact ⟨1, le_rfl, le_trans (by exact_mod_cast hs1) hsΛ, h1, by change P ≤ 1 - α + α; linarith⟩
  · have h2 : 1 < s := by
      rcases hs1.lt_or_eq with h3 | h3
      · exact h3
      · rw [← h3] at hs; linarith
    obtain ⟨i, a1, a2, a3, a4⟩ := exists_between_rows (A := fun i => (row α i).A) h2 hs h1
    have hA := A_pred α (r := i-1) (by omega)
    rw [show i - 1 + 1 = i by omega] at hA
    exact ⟨i, by omega, le_trans (by exact_mod_cast a2) hsΛ, a3, by rw [hA]; exact a4⟩

/-- **Comparison along an orbit.**  Let the edge at the offset πp from π be at most as far from π as the edges reached from it
after 1, …, m-1 steps, and closer than the edge reached after m steps.  Then it is stronger than that edge.  If α is irrational,
the closest edge must not have the height π. -/
theorem EdgeRel.orbit : ∀ (m : ℕ) (p : ℝ), 1 ≤ m → (∀ k : ℕ, 0 < k → k < m → nd p ≤ nd (p + 2 * k * α)) →
    nd p < nd (p + 2 * m * α) →
    (Λ = ⊤ → nd p ≠ 0) → S (nd (p + 2 * m * α)) (nd p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hm hk hlt h0
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  obtain ⟨w', n', hw', hp'⟩ := nd_rep (p + 2 * m * α)
  have e1 : nd p = |w| := by rw [hp]; exact nd_of hw n
  have e2 : nd (p + 2 * m * α) = |w'| := by rw [hp']; exact nd_of hw' n'
  have e3 : 2 * m * α = w' - w + 2 * ((n' - n : ℤ) : ℝ) := by push_cast; linarith
  rw [e1] at hk hlt h0 ⊢
  rw [e2] at hlt ⊢
  have hw0 := abs_nonneg w
  obtain ⟨q, h1, h2, h3, h4⟩ := row_of hL hw' (by linarith) (fun J hJ => by
    subst hJ
    by_contra hcon
    have := last_tie hL hL.complete hlt.le (not_lt.1 hcon) e3
    linarith)
  have hI := (hL.adm h1 h2).inv q le_rfl
  have hc := hI.c_pos
  have hcA := hI.c_le
  obtain ⟨⟨nu, hu⟩, ⟨nv, hv⟩⟩ := steps_uv hI
  have hu1 := u_pos α q h1
  have hv1 := hI.v_pos
  have hσw : |(row α q).σ * w| = |w| := by
    rcases sg_cases α q with h5 | h5 <;> rw [h5] <;> simp
  have hb := abs_le.1 hσw.le
  have hσa : ∀ x : ℝ, |(row α q).σ * x| = |x| := fun x => by
    rcases sg_cases α q with h5 | h5 <;> rw [h5] <;> simp
  -- the edge reached by going back k' steps
  have near : ∀ (k' : ℕ) (Q : ℝ) (l : ℤ), 0 < k' → k' ≤ m → p + 2 * (m - k' : ℕ) * α = Q + 2 * l → |Q| ≤ 1 → |w| ≤ |Q| := by
    intro k' Q l hk0 hkm h5 h6
    have h8 : nd (p + 2 * (m - k' : ℕ) * α) = |Q| := by rw [h5]; exact nd_of h6 l
    rcases Nat.eq_zero_or_pos (m - k') with h9 | h9
    · rw [h9, Nat.cast_zero, mul_zero, zero_mul, add_zero, e1] at h8
      exact h8.le
    · have h10 := hk (m - k') h9 (by omega)
      rwa [h8] at h10
  have back : ∀ (k' : ℕ) (Q : ℝ) (l : ℤ), 0 < k' → k' ≤ m → p + 2 * (m - k' : ℕ) * α = Q + 2 * l → |Q| ≤ 1 →
      S |w'| |Q| → S |w'| |w| := by
    intro k' Q l hk0 hkm h5 h6 h7
    have h8 : nd (p + 2 * (m - k' : ℕ) * α) = |Q| := by rw [h5]; exact nd_of h6 l
    rcases (near k' Q l hk0 hkm h5 h6).eq_or_lt with h11 | h11
    · rw [h11]; exact h7
    · rcases Nat.eq_zero_or_pos (m - k') with h9 | h9
      · rw [h9, Nat.cast_zero, mul_zero, zero_mul, add_zero, e1] at h8
        linarith
      · have h12 := ih (m - k') (by omega) p h9 (fun k a1 a2 => by rw [e1]; exact hk k a1 (by omega)) (by rw [e1, h8]; exact h11)
          (by rw [e1]; exact h0)
        rw [e1, h8] at h12
        exact R.strict h7 (R.weak h12)
  have hcase : w' = -(row α q).σ * |w'| ∨ w' = (row α q).σ * |w'| := by
    rcases sg_cases α q with h5 | h5 <;> rw [h5] <;> rcases abs_choice w' with h6 | h6
    · right; linarith
    · left; linarith
    · left; linarith
    · right; linarith
  rcases hcase with hs | hs
  · -- back over u_q steps
    have hum : (row α q).u ≤ m := by
      by_contra hcon
      have h5 : ∃ l : ℤ, (|w'| + (row α q).σ * w) / 2 + (row α q).σ * m * α = l := by
        rcases sg_cases α q with h6 | h6 <;> rw [h6] at hs ⊢
        · exact ⟨n' - n, by push_cast at e3 ⊢; linarith⟩
        · exact ⟨-(n' - n), by push_cast at e3 ⊢; linarith⟩
      rcases gap_u hI (by omega) (not_le.1 hcon) h5 with h6 | h6 <;> linarith [hb.1, hb.2]
    have h5 := R.to_abs hL (R.one q h1 h2 |w'| h3 h4)
    refine back (row α q).u ((row α q).σ * (2 * (row α q).A - |w'|)) (n' - nu) (by omega) hum ?_ ?_ (by rw [hσa]; exact h5)
    · rw [Nat.cast_sub hum]
      push_cast
      linear_combination hp' + hs - 2 * hu
    · rw [hσa, abs_of_nonneg (by linarith)]; linarith
  · -- back over v_q steps
    have hvm : (row α q).v ≤ m := by
      by_contra hcon
      have h5 : ∃ l : ℤ, ((row α q).σ * w - |w'|) / 2 + (row α q).σ * m * α = l := by
        rcases sg_cases α q with h6 | h6 <;> rw [h6] at hs ⊢
        · exact ⟨n' - n, by push_cast at e3 ⊢; linarith⟩
        · exact ⟨-(n' - n), by push_cast at e3 ⊢; linarith⟩
      rcases gap_v hI (by omega) (not_le.1 hcon) h5 with h6 | h6 <;> linarith [hb.1, hb.2]
    have h5 : p + 2 * (m - (row α q).v : ℕ) * α = (row α q).σ * (|w'| - 2 * (row α q).c) + 2 * ((n' - nv : ℤ) : ℝ) := by
      rw [Nat.cast_sub hvm]
      push_cast
      linear_combination hp' + hs - 2 * hv
    have h6 : |(row α q).σ * (|w'| - 2 * (row α q).c)| ≤ 1 := by
      rw [hσa, abs_le]; constructor <;> linarith
    have h7 := near (row α q).v _ _ (by omega) hvm h5 h6
    refine back (row α q).v _ _ (by omega) hvm h5 h6 ?_
    rw [hσa] at h7 ⊢
    refine R.to_abs hL (R.far' hL h1 h2 h3 h4 fun h8 h9 => h0 h8 ?_)
    rw [h9, abs_zero] at h7
    exact le_antisymm h7 hw0

end Rel

/-! ### The comparison for the string measure -/

/-- The margin 4πc_r sin(π(p-A_r)/(2c_r)) P_r(x) of an edge at the distance πp from π, A_r < p ≤ A_r + c_r. -/
def mar (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (p x : ℝ) : ℝ :=
  4 * π * (row α r).c * Real.sin (π * (p - (row α r).A) / (2 * (row α r).c)) * tieP α H r x

/-- A_r < p ≤ A_r + c_r for a row r of the table. -/
structure InRow (α : ℝ) (Λ : ℕ∞) (r : ℕ) (p : ℝ) : Prop where
  one : 1 ≤ r
  le : (r:ℕ∞) ≤ Λ
  lo : (row α r).A < p
  hi : p ≤ (row α r).A + (row α r).c

theorem InRow.sin_pos (hL : IsLen α Λ) {r : ℕ} {p : ℝ} (h : InRow α Λ r p) :
    0 < 4 * π * (row α r).c * Real.sin (π * (p - (row α r).A) / (2 * (row α r).c)) := by
  have hπ := Real.pi_pos
  have hc := hL.c_pos h.one h.le
  have h1 : 0 < π * (p - (row α r).A) / (2 * (row α r).c) := by
    have := h.lo
    exact div_pos (mul_pos hπ (by linarith)) (by linarith)
  have h2 : π * (p - (row α r).A) / (2 * (row α r).c) < π := by
    rw [div_lt_iff₀ (by linarith)]
    have := h.hi
    exact mul_lt_mul_of_pos_left (by linarith) hπ
  have := Real.sin_pos_of_pos_of_lt_pi h1 h2
  positivity

/-- The rows have disjoint intervals. -/
theorem InRow.unique (hL : IsLen α Λ) {r r' : ℕ} {p : ℝ} (h : InRow α Λ r p) (h' : InRow α Λ r' p) : r = r' := by
  have key : ∀ {r r' : ℕ}, InRow α Λ r p → InRow α Λ r' p → ¬ r < r' := by
    intro r r' h h' hlt
    have h1 := A_pred α (r := r'-1) (by have := h.one; omega)
    rw [show r' - 1 + 1 = r' by omega] at h1
    have h2 : (row α (r'-1)).A ≤ (row α r).A := by
      rcases (show r ≤ r' - 1 by omega).eq_or_lt with h3 | h3
      · rw [← h3]
      · exact (hL.A_strict h.one h3 (le_trans (by exact_mod_cast Nat.sub_le r' 1) h'.le)).le
    have h4 := h.lo
    have h5 := h'.hi
    linarith
  rcases lt_trichotomy r r' with h1 | h1 | h1
  · exact absurd h1 (key h h')
  · exact h1
  · exact absurd h1 (key h' h)

theorem tieP_nonneg (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) (x : ℝ) :
    0 ≤ tieP α (Plane.holes Λ T ρ τ) q x := by
  unfold tieP
  split_ifs with h
  · exact (sP_pos hL.pos x).le
  · exact conv_nonneg_of (fun x _ => (sP_pos (hL.c_pos h1 h2) x).le)
      (C.H_nonneg (by omega) (le_trans (by exact_mod_cast Nat.sub_le q 1) h2)) x

theorem VP_even {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (s x : ℝ) : VP μ (-s) x = VP μ s x := by
  unfold VP
  rw [← VC_refl hμ, ← AddCircle.coe_neg, coe_eq (x := -(π + -s)) (y := π + s) (-1) (by push_cast; ring)]

theorem LP_neg {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (s x : ℝ) : LP α μ (-s) x = LP α μ s x := by
  unfold LP
  rw [Th_even, show -s - π*α = -(s + π*α) by ring, show -s + π*α = -(s - π*α) by ring, VP_even hμ, VP_even hμ]
  ring

theorem LP_per (μ : Measure Cyl) (s : ℝ) (m : ℤ) (x : ℝ) : LP α μ (s + m * (2*π)) x = LP α μ s x := by
  unfold LP
  rw [Th_per, VP_per μ m (show s + m * (2*π) - π*α = s - π*α + m * (2*π) by ring),
    VP_per μ m (show s + m * (2*π) + π*α = s + π*α + m * (2*π) by ring)]

/-- 𝓛 depends only on the distance of the height from π. -/
theorem LP_nd {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (p x : ℝ) : LP α μ (π * nd p) x = LP α μ (π * p) x := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  have h1 : nd p = |w| := by rw [hp]; exact nd_of hw n
  rw [h1, hp, show π * (w + 2 * n) = π * w + n * (2*π) by ring, LP_per]
  rcases abs_choice w with h2 | h2 <;> rw [h2]
  rw [mul_neg, LP_neg hμ]

theorem nd_neg (p : ℝ) : nd (-p) = nd p := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  rw [hp, nd_of hw, show -(w + 2 * n) = -w + 2 * ((-n : ℤ) : ℝ) by push_cast; ring, nd_of (by rwa [abs_neg]), abs_neg]

section String
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
include hL C

/-- The comparisons for almost every x. -/
theorem edgeRel : EdgeRel α Λ (fun p q => ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * p) x ≤ LP α (cylT α Λ ρ τ) (π * q) x)
    (fun p q => ∃ r, InRow α Λ r p ∧ ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * p) x + mar α (Plane.holes Λ T ρ τ) r p x ≤
      LP α (cylT α Λ ρ τ) (π * q) x) where
  refl p := Eventually.of_forall fun x => le_rfl
  trans h h' := by filter_upwards [h, h'] with x hx hx' using hx.trans hx'
  neg p := Eventually.of_forall fun x => by rw [mul_neg, LP_neg (cylT_refl α Λ ρ τ)]
  weak := by
    rintro p q ⟨r, h, h'⟩
    filter_upwards [h'] with x hx
    have h1 : 0 ≤ mar α (Plane.holes Λ T ρ τ) r p x := mul_nonneg (h.sin_pos hL).le (tieP_nonneg hL C h.one h.le x)
    linarith
  strict := by
    rintro p q r ⟨j, h, h'⟩ h2
    refine ⟨j, h, ?_⟩
    filter_upwards [h', h2] with x hx hx' using hx.trans hx'
  one q h1 h2 p h3 h4 := by
    refine ⟨q, ⟨h1, h2, h3, h4⟩, ?_⟩
    have hπ := Real.pi_pos
    filter_upwards [edge_ge hL C h1 h2 (y := π * (p - (row α q).A)) (mul_nonneg hπ.le (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hπ.le)] with x hx
    rw [show π * (row α q).A + π * (p - (row α q).A) = π * p by ring,
      show π * (row α q).A - π * (p - (row α q).A) = π * (2 * (row α q).A - p) by ring] at hx
    exact hx

/-- **The closest edge of a finite interval of an orbit is the strongest one**, for almost every x: if no edge p + 2jα, j ≤ n, is
closer to π than the edge k₀, then every edge k ≤ n farther from π is weaker, with the lower bound of the row to which its
distance belongs.  For irrational α the closest edge must not have the height π. -/
theorem closest_ae {p : ℝ} {n k₀ k : ℕ} (hk₀ : k₀ ≤ n) (hk : k ≤ n) (hc : ∀ j ≤ n, nd (p + 2 * k₀ * α) ≤ nd (p + 2 * j * α))
    (hlt : nd (p + 2 * k₀ * α) < nd (p + 2 * k * α)) (h0 : Λ = ⊤ → nd (p + 2 * k₀ * α) ≠ 0) :
    ∃ r, InRow α Λ r (nd (p + 2 * k * α)) ∧ ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * (p + 2 * k * α)) x +
      mar α (Plane.holes Λ T ρ τ) r (nd (p + 2 * k * α)) x ≤ LP α (cylT α Λ ρ τ) (π * (p + 2 * k₀ * α)) x := by
  have hμ := cylT_refl α Λ ρ τ
  have fin : ∀ {a b : ℝ}, (∃ r, InRow α Λ r (nd a) ∧ ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * nd a) x +
      mar α (Plane.holes Λ T ρ τ) r (nd a) x ≤ LP α (cylT α Λ ρ τ) (π * nd b) x) →
        ∃ r, InRow α Λ r (nd a) ∧ ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * a) x +
          mar α (Plane.holes Λ T ρ τ) r (nd a) x ≤ LP α (cylT α Λ ρ τ) (π * b) x := by
    rintro a b ⟨r, h1, h2⟩
    refine ⟨r, h1, ?_⟩
    filter_upwards [h2] with x hx
    rwa [LP_nd hμ, LP_nd hμ] at hx
  have R := edgeRel hL C
  rcases lt_trichotomy k₀ k with h1 | h1 | h1
  · obtain ⟨m, rfl⟩ : ∃ m, k = k₀ + m := ⟨k - k₀, by omega⟩
    have e : ∀ j : ℕ, p + 2 * k₀ * α + 2 * j * α = p + 2 * (k₀ + j : ℕ) * α := fun j => by push_cast; ring
    have h2 := EdgeRel.orbit hL R m (p + 2 * k₀ * α) (by omega) (fun j h3 h4 => by rw [e]; exact hc _ (by omega))
      (by rw [e]; exact hlt) h0
    rw [e] at h2
    exact fin h2
  · rw [h1] at hlt; exact absurd hlt (lt_irrefl _)
  · obtain ⟨m, rfl⟩ : ∃ m, k₀ = k + m := ⟨k₀ - k, by omega⟩
    have e : ∀ j : ℕ, j ≤ m → nd (-(p + 2 * (k + m : ℕ) * α) + 2 * j * α) = nd (p + 2 * (k + m - j : ℕ) * α) := fun j hj => by
      rw [← nd_neg]; congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h2 := EdgeRel.orbit hL R m (-(p + 2 * (k + m : ℕ) * α)) (by omega)
      (fun j h3 h4 => by rw [e j h4.le, nd_neg]; exact hc _ (by omega))
      (by rw [e m le_rfl, nd_neg, show k + m - m = k by omega]; exact hlt) (by rw [nd_neg]; exact h0)
    rw [e m le_rfl, nd_neg, show k + m - m = k by omega] at h2
    exact fin h2

/-- **The tie at row q**, for almost every x.  The edges at the distances π(d_q ± y) from π are stronger than the edge at the
distance π(A_q+c_q-y), 0 ≤ y < c_q, by at least 4πc_q cos(πy/(2c_q)) P_q. -/
theorem tie_ae {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {y : ℝ} (h0 : 0 ≤ y) (hy : y < (row α q).c) (hd : Λ = ⊤ → y ≠ (row α q).d) :
    ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * ((row α q).A + (row α q).c - y)) x +
        4 * π * (row α q).c * Real.cos (π * y / (2 * (row α q).c)) * tieP α (Plane.holes Λ T ρ τ) q x ≤
      min (LP α (cylT α Λ ρ τ) (π * ((row α q).d + y)) x) (LP α (cylT α Λ ρ τ) (π * ((row α q).d - y)) x) := by
  have R := edgeRel hL C
  have hc := hL.c_pos h1 h2
  have h3 : (row α q).A < (row α q).A + (row α q).c - y := by linarith
  have h4 : (row α q).A + (row α q).c - y ≤ (row α q).A + (row α q).c := by linarith
  have hr : InRow α Λ q ((row α q).A + (row α q).c - y) := ⟨h1, h2, h3, h4⟩
  have e : ∀ x, mar α (Plane.holes Λ T ρ τ) q ((row α q).A + (row α q).c - y) x =
      4 * π * (row α q).c * Real.cos (π * y / (2 * (row α q).c)) * tieP α (Plane.holes Λ T ρ τ) q x := fun x => by
    unfold mar
    rw [show π * ((row α q).A + (row α q).c - y - (row α q).A) / (2 * (row α q).c) = π / 2 - π * y / (2 * (row α q).c) by
      field_simp; ring, Real.sin_pi_div_two_sub]
  obtain ⟨r, a1, a2⟩ := R.one q h1 h2 _ h3 h4
  obtain ⟨r', b1, b2⟩ := R.far' hL h1 h2 h3 h4 (fun h5 h6 => hd h5 (by unfold Step.d; linarith))
  obtain rfl := hr.unique hL a1
  obtain rfl := hr.unique hL b1
  filter_upwards [a2, b2] with x hx hx'
  rw [e] at hx hx'
  rw [show 2 * (row α q).A - ((row α q).A + (row α q).c - y) = (row α q).d + y by unfold Step.d; ring] at hx
  rw [show (row α q).A + (row α q).c - y - 2 * (row α q).c = (row α q).d - y by unfold Step.d; ring] at hx'
  exact le_min hx hx'

end String

/-! ### Continuous versions of the differences -/

theorem le_at {f g : ℝ → ℝ} {x : ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (h : ∀ᵐ x : ℝ, f x ≤ g x) : f x ≤ g x := by
  have := mem_closure_iff_nhdsWithin_neBot.1 (Measure.dense_of_ae h x)
  exact le_of_tendsto_of_tendsto (hf.mono_left nhdsWithin_le_nhds) (hg.mono_left nhdsWithin_le_nhds) self_mem_nhdsWithin

/-- log|sinh((x+i(π+s))/2)| is finite: x ≠ 0 or the height is not 0 modulo 2π. -/
def Good (p x : ℝ) : Prop := 0 < Real.cosh x + Real.cos (π * p)

theorem good_of_ne {x : ℝ} (hx : x ≠ 0) (p : ℝ) : Good p x := by
  have h1 := Real.one_lt_cosh.2 hx
  have h2 := Real.neg_one_le_cos (π * p)
  unfold Good; linarith

theorem good_of_nd {p : ℝ} (h : nd p < 1) (x : ℝ) : Good p x := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  have h1 : nd p = |w| := by rw [hp]; exact nd_of hw n
  rw [h1] at h
  have hπ := Real.pi_pos
  have h2 : Real.cos (π * p) = Real.cos |π * w| := by
    rw [Real.cos_abs, hp, show π * (w + 2 * n) = π * w + n * (2*π) by ring, Real.cos_add_int_mul_two_pi]
  have h3 : -1 < Real.cos |π * w| := by
    rw [← Real.cos_pi]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) le_rfl ?_
    rw [abs_mul, abs_of_pos hπ]
    nlinarith
  unfold Good
  rw [h2]
  linarith [Real.one_le_cosh x]

theorem Th_cont {p x : ℝ} (h : Good p x) : ContinuousAt (fun z : ℝ × ℝ => Th z.2 (π * z.1)) (p, x) := by
  unfold Th
  have h1 : ContinuousAt (fun z : ℝ × ℝ => (Real.cosh z.2 + Real.cos (π * z.1)) / 2) (p, x) := by
    have : Continuous fun z : ℝ × ℝ => (Real.cosh z.2 + Real.cos (π * z.1)) / 2 := by fun_prop
    exact this.continuousAt
  exact (h1.log (by unfold Good at h; exact (by positivity : (0:ℝ) < _).ne')).div_const 2

/-- D(p,k,x), k ≤ n, is a continuous version of 𝓛 at the offset π(p+2kα), up to a function of p and x, for p in the open set U.
G is the condition on the first edge under which D is continuous. -/
structure DV (α : ℝ) (μ : Measure Cyl) (U : Set ℝ) (G : ℝ → ℝ → Prop) (n : ℕ) (D : ℝ → ℕ → ℝ → ℝ) : Prop where
  op : IsOpen U
  good : ∀ p x, Good p x → G p x
  near : ∀ p x, G p x → ∀ᶠ e in 𝓝 p, G e x
  ae : ∀ p ∈ U, ∃ c : ℝ → ℝ, ∀ k ≤ n, ∀ᵐ x : ℝ, D p k x = LP α μ (π * (p + 2 * k * α)) x - c x
  cont : ∀ p ∈ U, ∀ k ≤ n, ∀ x, G p x → Good (p + 2 * k * α) x → ContinuousAt (fun z : ℝ × ℝ => D z.1 k z.2) (p, x)

section
variable {μ : Measure Cyl} {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}

theorem DV.cont_x (h : DV α μ U G n D) {p : ℝ} (hp : p ∈ U) {k : ℕ} (hk : k ≤ n) {x : ℝ} (h1 : G p x)
    (h2 : Good (p + 2 * k * α) x) : ContinuousAt (D p k) x := by
  have h3 : ContinuousAt (fun x : ℝ => (p, x)) x := by fun_prop
  exact (h.cont p hp k hk x h1 h2).comp h3

theorem DV.cont_p (h : DV α μ U G n D) {p : ℝ} (hp : p ∈ U) {k : ℕ} (hk : k ≤ n) {x : ℝ} (h1 : G p x)
    (h2 : Good (p + 2 * k * α) x) : ContinuousAt (fun e => D e k x) p := by
  have h3 : ContinuousAt (fun e : ℝ => (e, x)) p := by fun_prop
  exact ContinuousAt.comp (g := fun z : ℝ × ℝ => D z.1 k z.2) (f := fun e : ℝ => (e, x)) (h.cont p hp k hk x h1 h2) h3

end

theorem LP_cont {μ : Measure Cyl} (hV : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) {p x : ℝ} (h : Good p x) :
    ContinuousAt (fun z : ℝ × ℝ => LP α μ (π * z.1) z.2) (p, x) := by
  have h1 : Continuous fun z : ℝ × ℝ => VP μ (π * z.1 - π*α) z.2 := by
    have := (VP_cont hV).comp (by fun_prop : Continuous fun z : ℝ × ℝ => (π * z.1 - π*α, z.2))
    exact this
  have h2 : Continuous fun z : ℝ × ℝ => VP μ (π * z.1 + π*α) z.2 := by
    have := (VP_cont hV).comp (by fun_prop : Continuous fun z : ℝ × ℝ => (π * z.1 + π*α, z.2))
    exact this
  exact ((Th_cont h).sub h1.continuousAt).sub h2.continuousAt

theorem shift_at {G : ℝ × ℝ → ℝ} {a p x : ℝ} (h : ContinuousAt G (p + a, x)) :
    ContinuousAt (fun z : ℝ × ℝ => G (z.1 + a, z.2)) (p, x) := by
  have h3 : ContinuousAt (fun z : ℝ × ℝ => (z.1 + a, z.2)) (p, x) := by fun_prop
  exact ContinuousAt.comp (f := fun z : ℝ × ℝ => (z.1 + a, z.2)) h h3

theorem shift_at' {G : ℝ × ℝ → ℝ} {a p x : ℝ} (h : ContinuousAt G (π * (p + a), x)) :
    ContinuousAt (fun z : ℝ × ℝ => G (π * (z.1 + a), z.2)) (p, x) := by
  have h3 : ContinuousAt (fun z : ℝ × ℝ => (π * (z.1 + a), z.2)) (p, x) := by fun_prop
  exact ContinuousAt.comp (f := fun z : ℝ × ℝ => (π * (z.1 + a), z.2)) h h3

/-- If V is continuous, 𝓛 itself is continuous away from its zero. -/
theorem dV_pot {μ : Measure Cyl} (hV : Continuous fun q : Circ × ℝ => VC μ q.1 q.2) (n : ℕ) :
    DV α μ univ (fun _ _ => True) n fun p k x => LP α μ (π * (p + 2 * k * α)) x where
  op := isOpen_univ
  good _ _ _ := trivial
  near _ _ _ := Eventually.of_forall fun _ => trivial
  ae _ _ := ⟨fun _ => 0, fun _ _ => Eventually.of_forall fun _ => (sub_zero _).symm⟩
  cont _ _ _ _ _ _ h2 := shift_at (LP_cont (α := α) hV h2)

/-- The difference of 𝓛 over k steps, written with the differences 𝒟 of the potential. -/
def LD (α : ℝ) (ρ : ℕ → ℝ → ℝ) (p : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  Th x (π * (p + 2 * k * α)) - Th x (π * p) +
    ∑ j ∈ Finset.range k, (Dc α ρ (π * (p + 2 * j * α)) x + Dc α ρ (π * (p + 2 * (j+1 : ℕ) * α)) x)

/-- The offsets of n+1 successive edges, none of them at the height π. -/
def Off (α : ℝ) (n : ℕ) : Set ℝ := {p | ∀ j ≤ n, ((π * (p + 2 * j * α) : ℝ) : Circ) ≠ 0}

theorem off_iff {n : ℕ} {p : ℝ} : p ∈ Off α n ↔ ∀ j ≤ n, nd (p + 2 * j * α) ≠ 0 := by
  have key : ∀ p : ℝ, ((π * p : ℝ) : Circ) = 0 ↔ nd p = 0 := fun p => by
    have hπ := Real.pi_pos
    obtain ⟨w, n, hw, hp⟩ := nd_rep p
    have h1 : nd p = |w| := by rw [hp]; exact nd_of hw n
    rw [h1, abs_eq_zero, AddCircle.coe_eq_zero_iff]
    constructor
    · rintro ⟨m, hm⟩
      rw [zsmul_eq_mul, hp] at hm
      have h2 : w = 2 * ((m - n : ℤ) : ℝ) := by
        push_cast
        have : π * (w - 2 * (m - n)) = 0 := by linear_combination -hm
        rcases mul_eq_zero.1 this with h3 | h3
        · exact absurd h3 hπ.ne'
        · linarith
      rw [h2, abs_mul, abs_two] at hw
      have h3 : |((m - n : ℤ) : ℝ)| < 1 := by linarith
      have h4 : m - n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
      rw [h2, h4]; simp
    · intro h2
      exact ⟨n, by rw [zsmul_eq_mul, hp, h2]; ring⟩
  unfold Off
  simp only [mem_ofPred_eq, ne_eq, key]

theorem off_open (α : ℝ) (n : ℕ) : IsOpen (Off α n) := by
  have e : Off α n = ⋂ j ∈ Finset.range (n+1), {p : ℝ | ((π * (p + 2 * j * α) : ℝ) : Circ) ≠ 0} := by
    ext p; simp [Off]
  rw [e]
  refine isOpen_biInter_finset fun j _ => ?_
  have h1 : Continuous fun p : ℝ => ((π * (p + 2 * j * α) : ℝ) : Circ) :=
    (AddCircle.continuous_mk' (2*π)).comp (by fun_prop)
  exact isOpen_ne.preimage h1

section Diff
variable (hL : IsLen α ⊤) (C : Plane.Competitor α ⊤ T ρ τ) (hc : ∀ j, 1 ≤ j → Continuous (ρ j))
  (hb : ∀ j, 1 ≤ j → ∃ R, ∀ x, |ρ j x| ≤ R)
include hL C hc hb

theorem LD_ae (p : ℝ) : ∀ᵐ x : ℝ, ∀ k : ℕ, LD α ρ p k x =
    LP α (cylT α ⊤ ρ τ) (π * (p + 2 * k * α)) x - LP α (cylT α ⊤ ρ τ) (π * p) x := by
  have h2 : ∀ᵐ x : ℝ, ∀ j : ℕ, Dc α ρ (π * (p + 2 * j * α)) x =
      VP (cylT α ⊤ ρ τ) (π * (p + 2 * j * α) - π*α) x - VP (cylT α ⊤ ρ τ) (π * (p + 2 * j * α) + π*α) x :=
    ae_all_iff.2 fun j => Dc_ae hL C hc hb _
  filter_upwards [h2] with x hx k
  induction k with
  | zero => unfold LD; simp
  | succ k ih =>
    have e1 : LD α ρ p (k+1) x = LD α ρ p k x + (Th x (π * (p + 2 * (k+1 : ℕ) * α)) - Th x (π * (p + 2 * k * α))) +
        (Dc α ρ (π * (p + 2 * k * α)) x + Dc α ρ (π * (p + 2 * (k+1 : ℕ) * α)) x) := by
      unfold LD; rw [Finset.sum_range_succ]; ring
    rw [e1, ih, hx k, hx (k+1)]
    unfold LP
    rw [show π * (p + 2 * (k+1 : ℕ) * α) - π*α = π * (p + 2 * k * α) + π*α by push_cast; ring]
    ring

theorem Dc_at {n : ℕ} {p : ℝ} (hp : p ∈ Off α n) {j : ℕ} (hj : j ≤ n) (x : ℝ) :
    ContinuousAt (fun z : ℝ × ℝ => Dc α ρ (π * (z.1 + 2 * j * α)) z.2) (p, x) := by
  have h7 : IsOpen {p : ℝ × ℝ | ((p.1 : ℝ) : Circ) ≠ 0} :=
    isOpen_ne.preimage ((AddCircle.continuous_mk' (2*π)).comp continuous_fst)
  have h6 : ContinuousAt (fun p : ℝ × ℝ => Dc α ρ p.1 p.2) (π * (p + 2 * j * α), x) :=
    (Dc_cont hL C hc hb).continuousAt (h7.mem_nhds (hp j hj))
  exact shift_at' h6

theorem LD_cont {n : ℕ} {p : ℝ} (hp : p ∈ Off α n) {k : ℕ} (hk : k ≤ n) {x : ℝ} (h1 : Good p x)
    (h2 : Good (p + 2 * k * α) x) : ContinuousAt (fun z : ℝ × ℝ => LD α ρ z.1 k z.2) (p, x) := by
  have h4 := shift_at (Th_cont h2)
  have h5 : ContinuousAt (fun z : ℝ × ℝ => ∑ j ∈ Finset.range k, (Dc α ρ (π * (z.1 + 2 * j * α)) z.2 +
      Dc α ρ (π * (z.1 + 2 * (j+1 : ℕ) * α)) z.2)) (p, x) := by
    refine tendsto_finsetSum _ fun j hj => ?_
    have h9 := Finset.mem_range.1 hj
    exact (Dc_at hL C hc hb hp (by omega) x).add (Dc_at hL C hc hb hp (by omega) x)
  exact (h4.sub (Th_cont h1)).add h5

/-- For an infinite table the differences `LD` are continuous versions, whether or not the potential itself is continuous. -/
theorem dV_diff (n : ℕ) : DV α (cylT α ⊤ ρ τ) (Off α n) Good n (LD α ρ) where
  op := off_open α n
  good _ _ h := h
  near p x h := by
    have h1 : Continuous fun e : ℝ => Real.cosh x + Real.cos (π * e) := by fun_prop
    exact h1.continuousAt.eventually (lt_mem_nhds h)
  ae p _ := ⟨LP α (cylT α ⊤ ρ τ) (π * p), fun k _ => by filter_upwards [LD_ae hL C hc hb p] with x hx using hx k⟩
  cont _ hp _ hk _ h1 h2 := LD_cont hL C hc hb hp hk h1 h2

end Diff

/-! ### The margins at equilibrium -/

theorem tieP_cont (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) :
    Continuous (tieP α (Plane.holes Λ T ρ τ) q) := by
  unfold tieP
  split_ifs with h
  · exact continuous_sP hL.pos
  · have hc := hL.c_pos h1 h2
    have iH := C.int_H (j := q-1) (by omega) (le_trans (by exact_mod_cast Nat.sub_le q 1) h2)
    obtain ⟨B, hB⟩ := (den_sP hc).bdd
    have h3 : BddAbove (range fun x => ‖sP (row α q).c x‖) :=
      ⟨B, by rintro _ ⟨x, rfl⟩; beta_reduce; rw [Real.norm_of_nonneg (sP_pos hc x).le]; exact hB x⟩
    have h4 := h3.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) iH (continuous_sP hc)
    refine h4.congr fun x => ?_
    unfold Plane.conv convolution
    exact integral_congr_ae (Eventually.of_forall fun u => by simp only [ContinuousLinearMap.mul_apply']; ring)

/-- The holes of an ordinary row are positive at equilibrium. -/
theorem hE_pos (hL : IsLen α Λ) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < Λ) (x : ℝ) : 0 < hE Λ α b z j x := by
  have h3 := (eq_pos hL b z j h1 h2.le x).1
  have h4 := (thE_mem Λ α b z j x).2
  unfold hE Plane.holes
  rw [ite_eq_right h2.ne, add_zero]
  have e : rhoE Λ α b z j x = TE α b z j x * thE Λ α b z j x := rfl
  rw [e]
  nlinarith

/-- P_q(x) > 0 at equilibrium. -/
theorem tieP_pos (hL : IsLen α Λ) (b z : ℝ) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) (x : ℝ) : 0 < tieP α (hE Λ α b z) q x := by
  unfold tieP
  split_ifs with h
  · exact sP_pos hL.pos x
  · have hc := hL.c_pos h1 h2
    have h3 : 1 ≤ q - 1 := by omega
    have h4 : ((q-1:ℕ):ℕ∞) < Λ := lt_of_lt_of_le (by exact_mod_cast (by omega : q - 1 < q)) h2
    have iH := (eqComp hL b z).int_H h3 h4.le
    have h5 : ∀ u, 0 < sP (row α q).c (x - u) * hE Λ α b z (q-1) u := fun u => mul_pos (sP_pos hc _) (hE_pos hL b z h3 h4 u)
    obtain ⟨B, hB⟩ := (den_sP hc).bdd
    have h6 : Integrable fun u => sP (row α q).c (x - u) * hE Λ α b z (q-1) u := by
      refine iH.bdd_mul (c := B) ((continuous_sP hc).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
      rw [Real.norm_of_nonneg (sP_pos hc _).le]; exact hB _
    refine (integral_pos_iff_support_of_nonneg (fun u => (h5 u).le) h6).2 ?_
    rw [show Function.support (fun u => sP (row α q).c (x - u) * hE Λ α b z (q-1) u) = univ from
      eq_univ_of_forall fun u => (h5 u).ne', Real.volume_univ]
    exact ENNReal.zero_lt_top

/-! ### Uniform margins -/

theorem unif {g : ℝ × ℝ → ℝ} {p : ℝ} {K : Set ℝ} (hK : IsCompact K) (hg : ∀ x ∈ K, ContinuousAt g (p, x))
    (hpos : ∀ x ∈ K, 0 < g (p, x)) : ∃ ε, 0 < ε ∧ ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ g (p + y, x) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
  have h1 : ContinuousOn (fun x => g (p, x)) K := fun x hx => by
    have h2 : ContinuousAt (fun x : ℝ => (p, x)) x := by fun_prop
    exact (ContinuousAt.comp (f := fun x : ℝ => (p, x)) (hg x hx) h2).continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne h1
  have hm := hpos x₀ hx₀
  have h3 : ∀ x ∈ K, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, x), g (p, x₀) / 2 < g (p + z.1, z.2) := fun x hx => by
    have h4 : ContinuousAt (fun z : ℝ × ℝ => (p + z.1, z.2)) (0, x) := by fun_prop
    have h5 : ContinuousAt (fun z : ℝ × ℝ => g (p + z.1, z.2)) (0, x) :=
      ContinuousAt.comp (f := fun z : ℝ × ℝ => (p + z.1, z.2)) (by rw [add_zero]; exact hg x hx) h4
    have h6 : g (p, x₀) / 2 < g (p + 0, x) := by
      rw [add_zero]
      have h7 : g (p, x₀) ≤ g (p, x) := hmin hx
      linarith
    exact h5.eventually (lt_mem_nhds h6)
  have h8 := hK.eventually_forall_of_forall_eventually (x₀ := (0:ℝ)) (P := fun y x => g (p, x₀) / 2 < g (p + y, x)) h3
  obtain ⟨δ, hδ, h9⟩ := Metric.eventually_nhds_iff.1 h8
  refine ⟨min (δ/2) (g (p, x₀) / 2), by positivity, fun x hx y hy => ?_⟩
  have h10 : dist y 0 < δ := by
    rw [Real.dist_eq, sub_zero]
    exact lt_of_le_of_lt (hy.trans (min_le_left _ _)) (by linarith)
  exact (min_le_right _ _).trans (h9 h10 x hx).le

theorem fin_unif {ι : Type*} [DecidableEq ι] (s : Finset ι) {P : ι → ℝ → Prop} (anti : ∀ i ε ε', ε' ≤ ε → P i ε → P i ε')
    (h : ∀ i ∈ s, ∃ ε, 0 < ε ∧ P i ε) : ∃ ε, 0 < ε ∧ ∀ i ∈ s, P i ε := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | insert i s _ ih =>
    obtain ⟨ε₁, a1, a2⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨ε₂, b1, b2⟩ := h i (Finset.mem_insert_self i s)
    refine ⟨min ε₁ ε₂, lt_min a1 b1, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact anti _ _ _ (min_le_right _ _) b2
    · exact anti _ _ _ (min_le_left _ _) (a2 j hj)

theorem nd_le_one (p : ℝ) : nd p ≤ 1 := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  rw [hp, nd_of hw]; exact hw

theorem nd_nonneg (p : ℝ) : 0 ≤ nd p := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  rw [hp, nd_of hw]; exact abs_nonneg w

theorem nd_add (p : ℝ) (m : ℤ) : nd (p + 2 * m) = nd p := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep p
  rw [hp, nd_of hw, show w + 2 * (n:ℝ) + 2 * m = w + 2 * ((n + m : ℤ) : ℝ) by push_cast; ring, nd_of hw]

theorem nd_le (p : ℝ) (n : ℤ) : nd p ≤ |p - 2 * n| := by
  have hπ := Real.pi_pos
  have h := dpi_le (π + π * p) n
  unfold nd
  rw [div_le_iff₀ hπ]
  rw [show π + π * p - π - 2 * π * n = (p - 2 * n) * π by ring, abs_mul, abs_of_pos hπ] at h
  exact h

theorem nd_shift (p η : ℝ) : nd p - |η| ≤ nd (p + η) := by
  obtain ⟨w, n, hw, hp⟩ := nd_rep (p + η)
  have h1 : nd (p + η) = |w| := by rw [hp]; exact nd_of hw n
  have h2 := nd_le p n
  rw [show p - 2 * n = w - η by linarith] at h2
  have := abs_sub w η
  rw [h1]; linarith

section Points2
variable (hL : IsLen α Λ) (b z : ℝ) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
  (hD : DV α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) U G n D)
include hL hD

/-- The pointwise form of `closest_ae`. -/
theorem DV.closest0 {p : ℝ} (hp : p ∈ U) {k₀ k : ℕ} (hk₀ : k₀ ≤ n) (hk : k ≤ n)
    (hc : ∀ j ≤ n, nd (p + 2 * k₀ * α) ≤ nd (p + 2 * j * α)) (hlt : nd (p + 2 * k₀ * α) < nd (p + 2 * k * α))
    (h0 : Λ = ⊤ → nd (p + 2 * k₀ * α) ≠ 0) {x : ℝ} (g0 : G p x) (g2 : Good (p + 2 * k * α) x) :
    ∃ r, InRow α Λ r (nd (p + 2 * k * α)) ∧ D p k x + mar α (hE Λ α b z) r (nd (p + 2 * k * α)) x ≤ D p k₀ x := by
  have g1 : Good (p + 2 * k₀ * α) x := good_of_nd (hlt.trans_le (nd_le_one _)) x
  obtain ⟨r, hr, h1⟩ := closest_ae hL (eqComp hL b z) hk₀ hk hc hlt h0
  have h2 : Continuous (mar α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) r (nd (p + 2 * k * α))) :=
    continuous_const.mul (tieP_cont hL (eqComp hL b z) hr.one hr.le)
  obtain ⟨c, hcc⟩ := hD.ae p hp
  have h3 := le_at ((hD.cont_x hp hk g0 g2).add h2.continuousAt) (hD.cont_x hp hk₀ g0 g1) (by
    filter_upwards [h1, hcc k hk, hcc k₀ hk₀] with x hx e1 e2
    rw [Pi.add_apply, e1, e2]; linarith)
  exact ⟨r, hr, h3⟩

/-- The closest edge k₀ is strictly stronger than every edge farther from π, at every x at which the logarithms are finite. -/
theorem DV.closest {p : ℝ} (hp : p ∈ U) {k₀ k : ℕ} (hk₀ : k₀ ≤ n) (hk : k ≤ n)
    (hc : ∀ j ≤ n, nd (p + 2 * k₀ * α) ≤ nd (p + 2 * j * α)) (hlt : nd (p + 2 * k₀ * α) < nd (p + 2 * k * α))
    {x : ℝ} (g0 : G p x) (g2 : Good (p + 2 * k * α) x) : D p k x < D p k₀ x := by
  have pos : ∀ r P, InRow α Λ r P → 0 < mar α (hE Λ α b z) r P x := fun r P h =>
    mul_pos (h.sin_pos hL) (tieP_pos hL b z h.one h.le x)
  by_cases h0 : Λ = ⊤ → nd (p + 2 * k₀ * α) ≠ 0
  · obtain ⟨r, h1, h2⟩ := DV.closest0 hL b z hD hp hk₀ hk hc hlt h0 g0 g2
    linarith [pos r _ h1]
  have g1 : Good (p + 2 * k₀ * α) x := good_of_nd (hlt.trans_le (nd_le_one _)) x
  push Not at h0
  obtain ⟨hΛ, h0⟩ := h0
  -- the closest edge has the height π: move the orbit a little so that the other edge comes closer to π
  obtain ⟨w, m, hw, hwp⟩ := nd_rep (p + 2 * k * α)
  obtain ⟨w₀, m₀, hw₀, hwp₀⟩ := nd_rep (p + 2 * k₀ * α)
  have hP : nd (p + 2 * k * α) = |w| := by rw [hwp]; exact nd_of hw m
  have hw0 : w₀ = 0 := by rw [hwp₀, nd_of hw₀] at h0; exact abs_eq_zero.1 h0
  rw [h0, hP] at hlt
  obtain ⟨g, hg1, hg⟩ : ∃ g : ℝ, |g| = 1 ∧ ∀ t, 0 ≤ t → t ≤ |w| → |w + -(g * t)| = |w| - t := by
    rcases abs_cases w with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨1, abs_one, fun t _ h4 => by rw [h1] at h4 ⊢; rw [abs_of_nonneg (by linarith)]; ring⟩
    · exact ⟨-1, by norm_num, fun t _ h4 => by rw [h1] at h4 ⊢; rw [abs_of_nonpos (by linarith)]; ring⟩
  have hgt : ∀ t, 0 ≤ t → |-(g * t)| = t := fun t h1 => by rw [abs_neg, abs_mul, hg1, one_mul, abs_of_nonneg h1]
  obtain ⟨r, r1, r2, r3, r4⟩ := row_of hL hw hlt (fun J hJ => absurd (hΛ.symm.trans hJ) (by simp))
  classical
  obtain ⟨δ, d1, d2⟩ := fin_unif (Finset.range (n+1)) (P := fun j δ => nd (p + 2 * j * α) ≠ 0 → 2 * δ ≤ nd (p + 2 * j * α))
    (fun j δ δ' h h1 h2 => by linarith [h1 h2]) (fun j _ => by
      rcases (nd_nonneg (p + 2 * j * α)).eq_or_lt with h1 | h1
      · exact ⟨1, one_pos, fun h2 => absurd h1.symm h2⟩
      · exact ⟨nd (p + 2 * j * α) / 2, by linarith, fun _ => by linarith⟩)
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), D (p + -(g * t)) k x + mar α (hE Λ α b z) r (|w| - t) x ≤ D (p + -(g * t)) k₀ x := by
    have b0 : ContinuousAt (fun t : ℝ => p + -(g * t)) 0 := by fun_prop
    have b1 : ∀ᶠ t in 𝓝[>] (0:ℝ), p + -(g * t) ∈ U :=
      nhdsWithin_le_nhds (b0.eventually (hD.op.mem_nhds (by simpa using hp)))
    have b2 : ∀ᶠ t in 𝓝[>] (0:ℝ), G (p + -(g * t)) x :=
      nhdsWithin_le_nhds (b0.eventually (p := fun e => G e x) (by simpa using hD.near p x g0))
    have b3 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < min δ (min (|w| / 2) (|w| - (row α r).A)) :=
      nhdsWithin_le_nhds (gt_mem_nhds (lt_min d1 (lt_min (by linarith) (by linarith))))
    filter_upwards [b1, b2, b3, self_mem_nhdsWithin] with t c1 c2 c3 c4
    have c4 : 0 < t := c4
    obtain ⟨c5, c6⟩ := lt_min_iff.1 c3
    obtain ⟨c7, c8⟩ := lt_min_iff.1 c6
    have e : ∀ j : ℕ, p + -(g * t) + 2 * j * α = p + 2 * j * α + -(g * t) := fun j => by ring
    have e1 : nd (p + -(g * t) + 2 * k * α) = |w| - t := by
      have h1 := hg t c4.le (by linarith)
      rw [e, hwp, show w + 2 * (m:ℝ) + -(g * t) = w + -(g * t) + 2 * m by ring, nd_of (by rw [h1]; linarith), h1]
    have e2 : ∀ j : ℕ, nd (p + 2 * j * α) = 0 → nd (p + -(g * t) + 2 * j * α) = t := fun j hj => by
      obtain ⟨w', m', a1, a2⟩ := nd_rep (p + 2 * j * α)
      rw [a2, nd_of a1] at hj
      rw [e, a2, abs_eq_zero.1 hj, show 0 + 2 * (m':ℝ) + -(g * t) = -(g * t) + 2 * m' by ring,
        nd_of (by rw [hgt t c4.le]; linarith), hgt t c4.le]
    have h1 := DV.closest0 hL b z hD c1 hk₀ hk (fun j hj => by
      rw [e2 k₀ h0]
      by_cases a1 : nd (p + 2 * j * α) = 0
      · rw [e2 j a1]
      · have a2 := d2 j (Finset.mem_range.2 (by omega)) a1
        have a3 := nd_shift (p + 2 * j * α) (-(g * t))
        rw [hgt t c4.le, ← e] at a3
        linarith) (by rw [e2 k₀ h0, e1]; linarith) (fun _ => by rw [e2 k₀ h0]; exact c4.ne') c2
      (good_of_nd (by rw [e1]; linarith) x)
    rw [e1] at h1
    obtain ⟨r', h2, h3⟩ := h1
    have h4 : InRow α Λ r (|w| - t) := ⟨r1, r2, by linarith, by linarith⟩
    rwa [← h4.unique hL h2] at h3
  have b0 : ContinuousAt (fun t : ℝ => p + -(g * t)) 0 := by fun_prop
  have b0' : p + -(g * 0) = p := by ring
  have l1 : ContinuousAt (fun t : ℝ => D (p + -(g * t)) k x) 0 :=
    ContinuousAt.comp (g := fun e => D e k x) (f := fun t : ℝ => p + -(g * t))
      (by rw [b0']; exact hD.cont_p hp hk g0 g2) b0
  have l2 : ContinuousAt (fun t : ℝ => D (p + -(g * t)) k₀ x) 0 :=
    ContinuousAt.comp (g := fun e => D e k₀ x) (f := fun t : ℝ => p + -(g * t))
      (by rw [b0']; exact hD.cont_p hp hk₀ g0 g1) b0
  have l3 : Continuous fun t : ℝ => mar α (hE Λ α b z) r (|w| - t) x := by unfold mar; fun_prop
  have h5 := le_of_tendsto_of_tendsto ((l1.add l3.continuousAt).mono_left nhdsWithin_le_nhds)
    (l2.mono_left nhdsWithin_le_nhds) hev
  rw [Pi.add_apply] at h5
  beta_reduce at h5
  rw [b0', sub_zero] at h5
  linarith [pos r |w| ⟨r1, r2, r3, r4⟩]

/-- A uniform margin for a finite interval of an orbit, x in a compact set without 0 and small shifts of the height. -/
theorem DV.uniform {p : ℝ} (hp : p ∈ U) {K : Set ℝ} (hK : IsCompact K) (hK0 : (0:ℝ) ∉ K) : ∃ ε, 0 < ε ∧ ∀ k₀ ≤ n, ∀ k ≤ n,
    (∀ j ≤ n, nd (p + 2 * k₀ * α) ≤ nd (p + 2 * j * α)) → nd (p + 2 * k₀ * α) < nd (p + 2 * k * α) →
      ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ D (p + y) k₀ x - D (p + y) k x := by
  classical
  obtain ⟨ε, h1, h2⟩ := fin_unif (Finset.range (n+1) ×ˢ Finset.range (n+1)) (P := fun i ε =>
    (∀ j ≤ n, nd (p + 2 * i.1 * α) ≤ nd (p + 2 * j * α)) → nd (p + 2 * i.1 * α) < nd (p + 2 * i.2 * α) →
      ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ D (p + y) i.1 x - D (p + y) i.2 x)
    (fun i ε ε' h h1 h2 h3 x hx y hy => h.trans (h1 h2 h3 x hx y (hy.trans h))) (fun i hi => by
      obtain ⟨a1, a2⟩ := Finset.mem_product.1 hi
      have a3 : i.1 ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 a1)
      have a4 : i.2 ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 a2)
      by_cases hcase : (∀ j ≤ n, nd (p + 2 * i.1 * α) ≤ nd (p + 2 * j * α)) ∧ nd (p + 2 * i.1 * α) < nd (p + 2 * i.2 * α)
      · obtain ⟨b1, b2⟩ := hcase
        have hne : ∀ x ∈ K, x ≠ 0 := fun x hx h => hK0 (h ▸ hx)
        have hg : ∀ x ∈ K, G p x := fun x hx => hD.good p x (good_of_ne (hne x hx) p)
        obtain ⟨ε, c1, c2⟩ := unif (g := fun w : ℝ × ℝ => D w.1 i.1 w.2 - D w.1 i.2 w.2) (p := p) hK
          (fun x hx => (hD.cont p hp i.1 a3 x (hg x hx) (good_of_ne (hne x hx) _)).sub
            (hD.cont p hp i.2 a4 x (hg x hx) (good_of_ne (hne x hx) _)))
          (fun x hx => sub_pos.2 (DV.closest hL b z hD hp a3 a4 b1 b2 (hg x hx) (good_of_ne (hne x hx) _)))
        exact ⟨ε, c1, fun _ _ => c2⟩
      · exact ⟨1, one_pos, fun b1 b2 => absurd ⟨b1, b2⟩ hcase⟩)
  exact ⟨ε, h1, fun k₀ hk₀ k hk =>
    h2 (k₀, k) (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩)⟩

end Points2

/-! ### Ties -/

/-- The offset of the edge -g' = -(t_u + 2va) of row r from π, in units of π. -/
def offG (α : ℝ) (r : ℕ) : ℝ := (row α r).σ * (row α r).A - 2 * (row α r).v * α - 2

/-- σ(A-2c), the representative of this offset. -/
def dG (α : ℝ) (r : ℕ) : ℝ := (row α r).σ * ((row α r).A - 2 * (row α r).c)

/-- Row r+1 for every r ≥ 0: A_{r+1} + c_{r+1} = A_r, d_{r+1} = |A_r - 2c_r|, c_{r+1} ≤ c_r. -/
theorem next_data (h : α ≤ 1/2) (r : ℕ) : (row α (r+1)).A + (row α (r+1)).c = (row α r).A ∧
    (row α (r+1)).d = |(row α r).A - 2 * (row α r).c| ∧ (row α (r+1)).c ≤ (row α r).c := by
  rw [row_succ h r]
  refine ⟨?_, ?_, ?_⟩
  · rw [Step.next_A, Step.next_c]; have := max_add_min (row α r).c (row α r).d; unfold Step.d at this ⊢; linarith
  · rw [Step.next_d, abs_sub_comm]; congr 1; unfold Step.d; ring
  · rw [Step.next_c]; exact min_le_left _ _

theorem inv0 (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : (row α r).Inv := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · exact row_zero_inv hL.pos hL.le_half
  · exact (hL.adm h1 (lt_of_succ h).le).inv r le_rfl

theorem abs_dG (h : α ≤ 1/2) (r : ℕ) : |dG α r| = (row α (r+1)).d := by
  have hσ : |(row α r).σ| = 1 := by rcases sg_cases α r with h4 | h4 <;> rw [h4] <;> norm_num
  unfold dG; rw [abs_mul, hσ, one_mul, (next_data h r).2.1]

theorem abs_offA (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : |(row α r).σ * (row α r).A| = (row α r).A := by
  have hσ : |(row α r).σ| = 1 := by rcases sg_cases α r with h4 | h4 <;> rw [h4] <;> norm_num
  have hI := inv0 hL h
  rw [abs_mul, hσ, one_mul, abs_of_pos (hI.c_pos.trans_le hI.c_le)]

/-- The offsets of the four edges at the heights -g', -t_u, t_u, g'. -/
theorem steps_tie (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : ∃ n₀ n₁ n₂ n₃ : ℤ,
    offG α r = dG α r + 2 * n₀ ∧
    offG α r + 2 * ((row α r).v : ℕ) * α = (row α r).σ * (row α r).A + 2 * n₁ ∧
    offG α r + 2 * ((row α r).u + (row α r).v : ℕ) * α = -((row α r).σ * (row α r).A) + 2 * n₂ ∧
    offG α r + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α = -dG α r + 2 * n₃ := by
  obtain ⟨⟨nu, hu⟩, ⟨nv, hv⟩⟩ := steps_uv (inv0 hL h)
  refine ⟨-nv - 1, -1, nu - 1, nu + nv - 1, ?_, ?_, ?_, ?_⟩ <;> unfold offG <;> try unfold dG
  all_goals push_cast
  · linear_combination -2 * hv
  · ring
  · linear_combination 2 * hu
  · linear_combination 2 * hu + 2 * hv

section TieAe
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
include hL C

/-- The two values of 𝓛 at the offsets ±πP + πη. -/
theorem LP_two (P η : ℝ) (n : ℤ) (x : ℝ) :
    LP α (cylT α Λ ρ τ) (π * (P + 2 * n + η)) x = LP α (cylT α Λ ρ τ) (π * (|P| + |η|)) x ∨
    LP α (cylT α Λ ρ τ) (π * (P + 2 * n + η)) x = LP α (cylT α Λ ρ τ) (π * (|P| - |η|)) x := by
  have hμ := cylT_refl α Λ ρ τ
  have h1 : LP α (cylT α Λ ρ τ) (π * (P + 2 * n + η)) x = LP α (cylT α Λ ρ τ) (π * (P + η)) x := by
    rw [show π * (P + 2 * n + η) = π * (P + η) + n * (2*π) by ring, LP_per]
  rw [h1]
  rcases abs_choice P with h2 | h2 <;> rcases abs_choice η with h3 | h3 <;> rw [h2, h3]
  · exact Or.inl rfl
  · right; congr 2; ring
  · right; rw [← LP_neg hμ]; congr 1; ring
  · left; rw [← LP_neg hμ]; congr 1; ring

/-- 𝓛 at the distance A_r + |η| is not larger than at the distance A_r - |η|. -/
theorem row_weak {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| ≤ (row α r).c) : ∀ᵐ x : ℝ,
    LP α (cylT α Λ ρ τ) (π * ((row α r).A + |η|)) x ≤ LP α (cylT α Λ ρ τ) (π * ((row α r).A - |η|)) x := by
  have hμ := cylT_refl α Λ ρ τ
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · refine Eventually.of_forall fun x => le_of_eq ?_
    change LP α (cylT α Λ ρ τ) (π * (1 + |η|)) x = LP α (cylT α Λ ρ τ) (π * (1 - |η|)) x
    rw [← LP_neg hμ, show -(π * (1 + |η|)) = π * (1 - |η|) + ((-1 : ℤ) : ℝ) * (2*π) by push_cast; ring, LP_per]
  · rcases (abs_nonneg η).eq_or_lt with h2 | h2
    · refine Eventually.of_forall fun x => le_of_eq ?_
      rw [← h2, add_zero, sub_zero]
    · have R := edgeRel hL C
      have h3 := R.weak (R.one r h1 (lt_of_succ h).le ((row α r).A + |η|) (by linarith) (by linarith))
      rwa [show 2 * (row α r).A - ((row α r).A + |η|) = (row α r).A - |η| by ring] at h3

/-- **The tie of the edges ±g' and ±t_u of row r**, almost every x and all heights shifted by πη, |η| < c_{r+1}. -/
theorem tie_row {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| < (row α (r+1)).c) (hd : Λ = ⊤ → |η| ≠ (row α (r+1)).d) :
    ∀ᵐ x : ℝ, 4 * π * (row α (r+1)).c * Real.cos (π * |η| / (2 * (row α (r+1)).c)) * tieP α (Plane.holes Λ T ρ τ) (r+1) x ≤
      min (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α)) x)
          (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * (0:ℕ) * α)) x) -
        max (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * ((row α r).v : ℕ) * α)) x)
          (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * ((row α r).u + (row α r).v : ℕ) * α)) x) := by
  obtain ⟨e1, e2, e3⟩ := next_data hL.le_half r
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  have a1 := abs_offA hL h
  have a2 : |-((row α r).σ * (row α r).A)| = (row α r).A := by rw [abs_neg, a1]
  have a3 := abs_dG hL.le_half r
  have a4 : |-dG α r| = (row α (r+1)).d := by rw [abs_neg, a3]
  have t1 := tie_ae hL C (q := r+1) (by omega) h (abs_nonneg η) hη hd
  rw [e1] at t1
  filter_upwards [t1, row_weak hL C h (hη.le.trans e3)] with x hx hw
  rw [le_min_iff] at hx
  have c0 := LP_two hL C (dG α r) η n₀ x
  have c1 := LP_two hL C ((row α r).σ * (row α r).A) η n₁ x
  have c2 := LP_two hL C (-((row α r).σ * (row α r).A)) η n₂ x
  have c3 := LP_two hL C (-dG α r) η n₃ x
  rw [a3, ← s0, show offG α r + η = offG α r + η + 2 * (0:ℕ) * α by push_cast; ring] at c0
  rw [a1, ← s1, add_right_comm] at c1
  rw [a2, ← s2, add_right_comm] at c2
  rw [a4, ← s3, add_right_comm] at c3
  rw [le_sub_iff_add_le, le_min_iff]
  have hmax : max (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * ((row α r).v : ℕ) * α)) x)
      (LP α (cylT α Λ ρ τ) (π * (offG α r + η + 2 * ((row α r).u + (row α r).v : ℕ) * α)) x) ≤
        LP α (cylT α Λ ρ τ) (π * ((row α r).A - |η|)) x := by
    refine max_le ?_ ?_
    · rcases c1 with h1 | h1 <;> rw [h1]
      exact hw
    · rcases c2 with h1 | h1 <;> rw [h1]
      exact hw
  constructor
  · rcases c3 with h1 | h1 <;> rw [h1] <;> linarith [hx.1, hx.2]
  · rcases c0 with h1 | h1 <;> rw [h1] <;> linarith [hx.1, hx.2]

end TieAe

/-- 𝓛 is finite at the edges ±t_u + y of row r, except for r = 0, x = y = 0. -/
theorem good_t (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| < (row α (r+1)).c) {x : ℝ}
    (hx : ¬ (r = 0 ∧ x = 0 ∧ η = 0)) {P : ℝ} (hP : |P| = (row α r).A) (m : ℤ) : Good (P + 2 * m + η) x := by
  obtain ⟨e1, e2, e3⟩ := next_data hL.le_half r
  by_cases hx0 : x = 0
  · refine good_of_nd ?_ x
    rcases Nat.eq_zero_or_pos r with rfl | h1
    · have hη0 : η ≠ 0 := fun h2 => hx ⟨rfl, hx0, h2⟩
      have hc : (row α (0+1)).c = α := rfl
      rw [hc] at hη
      have h3 := abs_pos.2 hη0
      have hA : (row α 0).A = 1 := rfl
      rw [hA] at hP
      have h4 := hL.le_half
      -- the representative at the distance 1 - |η|
      obtain ⟨n, hn⟩ : ∃ n : ℤ, |P + 2 * m + η - 2 * n| = 1 - |η| := by
        rcases abs_choice P with h5 | h5 <;> rcases abs_choice η with h6 | h6 <;> rw [h5] at hP
        · exact ⟨m + 1, by rw [h6] at hη ⊢; rw [abs_of_nonpos (by push_cast; linarith)]; push_cast; linarith⟩
        · exact ⟨m, by rw [h6] at hη ⊢; rw [abs_of_nonneg (by linarith)]; linarith⟩
        · exact ⟨m, by rw [h6] at hη ⊢; rw [abs_of_nonpos (by linarith)]; linarith⟩
        · exact ⟨m - 1, by rw [h6] at hη ⊢; rw [abs_of_nonneg (by push_cast; linarith)]; push_cast; linarith⟩
      have h7 := nd_le (P + 2 * m + η) n
      rw [hn] at h7; linarith
    · have h7 := nd_le (P + 2 * m + η) m
      rw [show P + 2 * m + η - 2 * m = P + η by ring] at h7
      have h8 := abs_add_le P η
      have h9 : (row α r).A + (row α r).c ≤ 1 := by
        obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
        rw [(next_data hL.le_half k).1]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact le_rfl
        · have := hL.A_le hk (le_trans (by exact_mod_cast (by omega : k ≤ k+1+1)) h); linarith [hL.pos]
      linarith
  · exact good_of_ne hx0 _

/-- 𝓛 is finite at the edges ±g' + y of row r. -/
theorem good_g (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| < (row α (r+1)).c) (x : ℝ) {P : ℝ}
    (hP : |P| = (row α (r+1)).d) (m : ℤ) : Good (P + 2 * m + η) x := by
  refine good_of_nd ?_ x
  have h7 := nd_le (P + 2 * m + η) m
  rw [show P + 2 * m + η - 2 * m = P + η by ring] at h7
  have h8 := abs_add_le P η
  have h9 := hL.A_le (j := r+1) (by omega) h
  have h10 : (row α (r+1)).d = (row α (r+1)).A - (row α (r+1)).c := rfl
  linarith [hL.pos]

/-- The lower bound of B(x,y) at row r for the heights shifted by y = πη. -/
def tieM (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) (η x : ℝ) : ℝ :=
  4 * π * (row α (r+1)).c * Real.cos (π * |η| / (2 * (row α (r+1)).c)) * tieP α H (r+1) x

theorem tieM_cos (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| < (row α (r+1)).c) :
    0 < Real.cos (π * |η| / (2 * (row α (r+1)).c)) := by
  have hπ := Real.pi_pos
  have hc := hL.c_pos (j := r+1) (by omega) h
  have h1 : 0 ≤ π * |η| / (2 * (row α (r+1)).c) := by positivity
  refine Real.cos_pos_of_mem_Ioo ⟨by linarith, ?_⟩
  rw [div_lt_iff₀ (by linarith)]
  have := mul_lt_mul_of_pos_left hη hπ
  linarith

/-- The bound is uniform for finitely many rows, x in a compact set and |η| ≤ η₀ < c_{r+1}. -/
theorem tieM_uniform (hL : IsLen α Λ) (b z : ℝ) {K : Set ℝ} (hK : IsCompact K) (N : ℕ) {η₀ : ℝ}
    (hη₀ : ∀ r ≤ N, ((r+1:ℕ):ℕ∞) ≤ Λ → η₀ < (row α (r+1)).c) : ∃ ε, 0 < ε ∧ ∀ r ≤ N, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ x ∈ K, ∀ η, |η| ≤ η₀ →
      ε ≤ tieM α (hE Λ α b z) r η x := by
  classical
  have hπ := Real.pi_pos
  obtain ⟨ε, h1, h2⟩ := fin_unif (Finset.range (N+1)) (P := fun r ε => ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ x ∈ K, ∀ η, |η| ≤ η₀ →
      ε ≤ tieM α (hE Λ α b z) r η x) (fun r ε ε' h h1 h2 x hx η hη => h.trans (h1 h2 x hx η hη)) (fun r hr => by
    by_cases h : ((r+1:ℕ):ℕ∞) ≤ Λ
    · rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨1, one_pos, fun _ x hx => absurd hx (notMem_empty x)⟩
      rcases lt_or_ge η₀ 0 with h0 | h0
      · exact ⟨1, one_pos, fun _ x _ η hη => absurd (hη.trans_lt h0) (not_lt.2 (abs_nonneg η))⟩
      have hc := hL.c_pos (j := r+1) (by omega) h
      have hη := hη₀ r (Nat.lt_succ_iff.1 (Finset.mem_range.1 hr)) h
      have hcos := tieM_cos hL h (η := η₀) (by rwa [abs_of_nonneg h0])
      rw [abs_of_nonneg h0] at hcos
      obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (tieP_cont hL (eqComp hL b z) (q := r+1) (by omega) h).continuousOn
      have hP := tieP_pos hL b z (q := r+1) (by omega) h x₀
      refine ⟨4 * π * (row α (r+1)).c * Real.cos (π * η₀ / (2 * (row α (r+1)).c)) * tieP α (hE Λ α b z) (r+1) x₀, by positivity,
        fun _ x hx η hη' => ?_⟩
      have h3 : tieP α (hE Λ α b z) (r+1) x₀ ≤ tieP α (hE Λ α b z) (r+1) x := hmin hx
      have h4 : Real.cos (π * η₀ / (2 * (row α (r+1)).c)) ≤ Real.cos (π * |η| / (2 * (row α (r+1)).c)) := by
        refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
        rw [div_le_iff₀ (by linarith)]
        have := mul_lt_mul_of_pos_left hη hπ
        nlinarith
      unfold tieM
      have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 4 * π * (row α (r+1)).c by positivity)
      exact mul_le_mul h5 h3 hP.le (mul_nonneg (by positivity) (hcos.le.trans h4))
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩)
  exact ⟨ε, h1, fun r hr => h2 r (Finset.mem_range.2 (by omega))⟩

section Points3
variable (hL : IsLen α Λ) (b z : ℝ) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
  (hD : DV α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) U G n D)
include hL hD

/-- B(x,y) for a continuous version of the differences, from the edge -g' + y. -/
theorem DV.tie0 {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) {η : ℝ} (hη : |η| < (row α (r+1)).c)
    (hU : offG α r + η ∈ U) {x : ℝ} (hx : ¬ (r = 0 ∧ x = 0 ∧ η = 0)) :
    G (offG α r + η) x ∧ Good (offG α r + η + 2 * (0:ℕ) * α) x ∧ Good (offG α r + η + 2 * ((row α r).v : ℕ) * α) x ∧
      Good (offG α r + η + 2 * ((row α r).u + (row α r).v : ℕ) * α) x ∧
        Good (offG α r + η + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α) x ∧
    ((Λ = ⊤ → |η| ≠ (row α (r+1)).d) → tieM α (hE Λ α b z) r η x ≤
      min (D (offG α r + η) ((row α r).u + 2 * (row α r).v) x) (D (offG α r + η) 0 x) -
        max (D (offG α r + η) (row α r).v x) (D (offG α r + η) ((row α r).u + (row α r).v) x)) := by
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  have a1 := abs_dG hL.le_half r
  have a2 := abs_offA hL h
  have g0'' : Good (offG α r + η) x := by
    have := good_g hL h hη x a1 n₀
    rwa [← s0] at this
  have g0 := hD.good _ _ g0''
  have g0' : Good (offG α r + η + 2 * (0:ℕ) * α) x := by rwa [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  have g1 : Good (offG α r + η + 2 * ((row α r).v : ℕ) * α) x := by
    have := good_t hL h hη hx a2 n₁
    rwa [← s1, add_right_comm] at this
  have g2 : Good (offG α r + η + 2 * ((row α r).u + (row α r).v : ℕ) * α) x := by
    have := good_t hL h hη hx (P := -((row α r).σ * (row α r).A)) (by rw [abs_neg]; exact a2) n₂
    rwa [← s2, add_right_comm] at this
  have g3 : Good (offG α r + η + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α) x := by
    have := good_g hL h hη x (P := -dG α r) (by rw [abs_neg]; exact a1) n₃
    rwa [← s3, add_right_comm] at this
  refine ⟨g0, g0', g1, g2, g3, fun hd => ?_⟩
  have h1 := tie_row hL (eqComp hL b z) h hη hd
  have c0 := hD.cont_x hU (Nat.zero_le n) g0 g0'
  have c1 := hD.cont_x hU (k := (row α r).v) (by omega) g0 g1
  have c2 := hD.cont_x hU (k := (row α r).u + (row α r).v) (by omega) g0 g2
  have c3 := hD.cont_x hU hn g0 g3
  have cM : Continuous (tieM α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) r η) :=
    continuous_const.mul (tieP_cont hL (eqComp hL b z) (by omega) h)
  obtain ⟨c, hcc⟩ := hD.ae _ hU
  refine le_at (f := tieM α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) r η) cM.continuousAt
    ((c3.min c0).sub (c1.max c2)) ?_
  filter_upwards [h1, hcc 0 (Nat.zero_le n), hcc (row α r).v (by omega), hcc ((row α r).u + (row α r).v) (by omega),
    hcc _ hn] with x hx e0 e1 e2 e3
  rw [e0, e1, e2, e3, min_sub_sub_right, max_sub_sub_right, sub_sub_sub_cancel_right]
  exact hx

/-- **B(x,y) at the tie of row r**, r ≥ 0: for |y| < πc_{r+1} the smaller one of the exponents at ±g' + y exceeds the larger one
at ±t_u + y by at least 4πc_{r+1} cos(y/(2c_{r+1})) P_{r+1}(x), also at y = 0. -/
theorem DV.tie {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) {η : ℝ} (hη : |η| < (row α (r+1)).c)
    (hU : offG α r + η ∈ U) {x : ℝ} (hx : ¬ (r = 0 ∧ x = 0 ∧ η = 0)) : tieM α (hE Λ α b z) r η x ≤
      min (D (offG α r + η) ((row α r).u + 2 * (row α r).v) x) (D (offG α r + η) 0 x) -
        max (D (offG α r + η) (row α r).v x) (D (offG α r + η) ((row α r).u + (row α r).v) x) := by
  obtain ⟨g0, g0', g1, g2, g3, hmain⟩ := DV.tie0 hL b z hD h hn hη hU hx
  by_cases hd : Λ = ⊤ → |η| ≠ (row α (r+1)).d
  · exact hmain hd
  push Not at hd
  obtain ⟨hΛ, hd⟩ := hd
  have hd0 : 0 < (row α (r+1)).d := by
    refine hL.d_pos (r+1) (by omega) ?_
    rw [hΛ]; exact ENat.natCast_lt_top _
  have hη0 : η ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hd
    linarith
  -- the exceptional heights are limits of others
  have hs : ContinuousAt (fun e : ℝ => offG α r + e) η := by fun_prop
  have hc : ∀ k ≤ n, Good (offG α r + η + 2 * k * α) x → ContinuousAt (fun e : ℝ => D (offG α r + e) k x) η := fun k hk hg =>
    ContinuousAt.comp (g := fun p => D p k x) (f := fun e : ℝ => offG α r + e) (hD.cont_p hU hk g0 hg) hs
  have c0 := hc 0 (Nat.zero_le n) g0'
  have c1 := hc (row α r).v (by omega) g1
  have c2 := hc ((row α r).u + (row α r).v) (by omega) g2
  have c3 := hc _ hn g3
  have cM : Continuous fun e : ℝ => tieM α (hE Λ α b z) r e x := by
    unfold tieM; fun_prop
  have hF := ((c3.min c0).sub (c1.max c2)).sub cM.continuousAt
  have hev : ∀ᶠ e in 𝓝[≠] η, 0 ≤ (min (D (offG α r + e) ((row α r).u + 2 * (row α r).v) x) (D (offG α r + e) 0 x) -
      max (D (offG α r + e) (row α r).v x) (D (offG α r + e) ((row α r).u + (row α r).v) x)) - tieM α (hE Λ α b z) r e x := by
    have b1 : ∀ᶠ e : ℝ in 𝓝[≠] η, |e| < (row α (r+1)).c :=
      nhdsWithin_le_nhds ((isOpen_lt continuous_abs continuous_const).mem_nhds hη)
    have b2 : ∀ᶠ e : ℝ in 𝓝[≠] η, offG α r + e ∈ U :=
      nhdsWithin_le_nhds ((hD.op.preimage (by fun_prop : Continuous fun e : ℝ => offG α r + e)).mem_nhds hU)
    have b3 : ∀ᶠ e : ℝ in 𝓝[≠] η, e ≠ 0 := nhdsWithin_le_nhds (isOpen_ne.mem_nhds hη0)
    have b4 : ∀ᶠ e : ℝ in 𝓝[≠] η, e ≠ -η := nhdsWithin_le_nhds (isOpen_ne.mem_nhds fun h0 => hη0 (by linarith))
    filter_upwards [b1, b2, b3, b4, self_mem_nhdsWithin] with e a1 a2 a3 a4 a5
    refine sub_nonneg.2 ((DV.tie0 hL b z hD h hn a1 a2 fun h0 => a3 h0.2.2).2.2.2.2.2 fun _ a6 => ?_)
    rw [← hd] at a6
    rcases abs_eq_abs.1 a6 with a7 | a7
    · exact a5 a7
    · exact a4 a7
  have h9 := ge_of_tendsto (hF.mono_left nhdsWithin_le_nhds) hev
  exact sub_nonneg.1 h9

end Points3

/-! ### The edges between t_u and g', and the arc from -g' to g' -/

/-- The edges after 0 < k < v_r steps from t_u lie at distance at least π(A_r + 2c_r) from π. -/
theorem nd_between (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {k : ℕ} (hk : 0 < k) (hkv : k < (row α r).v) :
    (row α r).A + 2 * (row α r).c ≤ nd (-((row α r).σ * (row α r).A) + 2 * k * α) := by
  have hπ := Real.pi_pos
  have h2 := (first_closer (hL.adm h1 (lt_of_succ h).le) h1 le_rfl (hL.d_pos r h1 (lt_of_succ h))).2.2.2.2 k hk hkv
  unfold nd
  rw [le_div_iff₀ hπ, mul_comm]
  refine h2.trans (le_of_eq ?_)
  congr 1
  unfold tU; ring

section Between
variable (hL : IsLen α Λ) (b z : ℝ) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
  (hD : DV α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) U G n D)
include hL hD

/-- The edge t_u + y of an ordinary row is stronger than the v_r - 1 edges between it and g' + y, |y| < πc_r. -/
theorem DV.between {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {k : ℕ} (hk : 0 < k) (hkv : k < (row α r).v) (hn : k ≤ n)
    (hmin : n < (row α r).v) {η : ℝ} (hη : |η| < (row α r).c) (hU : -((row α r).σ * (row α r).A) + η ∈ U) {x : ℝ} (hx : x ≠ 0) :
    D (-((row α r).σ * (row α r).A) + η) k x < D (-((row α r).σ * (row α r).A) + η) 0 x := by
  have h0 : nd (-((row α r).σ * (row α r).A) + η + 2 * (0:ℕ) * α) ≤ (row α r).A + |η| := by
    have h2 := nd_le (-((row α r).σ * (row α r).A) + η + 2 * (0:ℕ) * α) 0
    rw [Nat.cast_zero, Int.cast_zero, mul_zero, zero_mul, add_zero, sub_zero] at h2
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero]
    refine h2.trans ((abs_add_le _ _).trans ?_)
    rw [abs_neg, abs_offA hL h]
  have hfar : ∀ j : ℕ, 0 < j → j < (row α r).v → (row α r).A + |η| < nd (-((row α r).σ * (row α r).A) + η + 2 * j * α) := by
    intro j a1 a2
    have h2 := nd_shift (-((row α r).σ * (row α r).A) + 2 * j * α) η
    rw [add_right_comm] at h2
    linarith [nd_between hL h1 h a1 a2]
  refine DV.closest hL b z hD hU (Nat.zero_le n) hn (fun j hj => ?_) (h0.trans_lt (hfar k hk hkv)) (hD.good _ _ (good_of_ne hx _))
    (good_of_ne hx _)
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact le_rfl
  · exact h0.trans (hfar j hj0 (by omega)).le

end Between

/-- All edges strictly between -g' and g' lie at distance at least πA_r from π. -/
theorem nd_arc (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {k : ℕ} (hk : 0 < k) (hk' : k < (row α r).u + 2 * (row α r).v) :
    (row α r).A ≤ nd (offG α r + 2 * k * α) := by
  obtain ⟨e1, e2, e3⟩ := next_data hL.le_half r
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  rw [s0, add_right_comm, nd_add]
  have hI := (hL.adm (show 1 ≤ r+1 by omega) h).inv (r+1) le_rfl
  have hc := hI.c_pos
  have hcA := hI.c_le
  have hA1 := hL.A_le (show 1 ≤ r+1 by omega) h
  have hα := hL.pos
  -- the orientation of row r+1
  have hoff : dG α r = (row α (r+1)).σ * (row α (r+1)).d := by
    unfold dG
    have e : row α (r+1) = (row α r).next := row_succ hL.le_half r
    by_cases hs : (row α r).d < (row α r).c
    · rw [Step.next_sw _ hs] at e
      rw [e]; unfold Step.d; ring
    · rw [Step.next_not _ hs] at e
      rw [e]; unfold Step.d; ring
  have hlen : ((row α (r+1)).u : ℤ) + (row α (r+1)).v = (row α r).u + 2 * (row α r).v := by
    have e : row α (r+1) = (row α r).next := row_succ hL.le_half r
    by_cases hs : (row α r).d < (row α r).c
    · rw [Step.next_sw _ hs] at e
      rw [e]; push_cast; ring
    · rw [Step.next_not _ hs] at e
      rw [e]; push_cast; ring
  -- the residue of k
  have hσ : (row α (r+1)).σ * (row α (r+1)).σ = 1 := sg_sq α (r+1)
  set y : ℝ := (row α (r+1)).σ * (k:ℤ) * α with hy
  have hy' : y = (row α (r+1)).σ * k * α := by rw [hy]; push_cast; ring
  obtain ⟨b1, b2⟩ := residue_range hI (m := (k:ℤ)) (D := Int.fract (-y)) (by exact_mod_cast hk) (by rw [hlen]; exact_mod_cast hk')
    ⟨-⌊-y⌋, by unfold Int.fract; push_cast; linear_combination -hy'⟩ (Int.fract_nonneg _) (Int.fract_lt_one _)
  obtain ⟨w, m, hw, hp⟩ := nd_rep (dG α r + 2 * k * α)
  have h3 : nd (dG α r + 2 * k * α) = |w| := by rw [hp]; exact nd_of hw m
  rw [h3, ← e1]
  have hd : (row α (r+1)).d = (row α (r+1)).A - (row α (r+1)).c := rfl
  -- w = σ(d - 2D) modulo 2
  have hD : Int.fract (-y) = -y - ⌊-y⌋ := rfl
  have hky : (k:ℝ) * α = (row α (r+1)).σ * y := by
    rw [hy]; push_cast; linear_combination (-(k:ℝ) * α) * hσ
  have hw' := abs_le.1 hw
  rcases sg_cases α (r+1) with h4 | h4 <;> rw [h4] at hoff hky
  · have h5 : w = (row α (r+1)).d - 2 * Int.fract (-y) - 2 * ((⌊-y⌋ + m : ℤ) : ℝ) := by
      push_cast; rw [hD]; linarith
    generalize ⌊-y⌋ + m = j at h5
    by_contra hcon
    have h6 := abs_lt.1 (not_le.1 hcon)
    have h7 : ((-1 : ℤ) : ℝ) < j := by push_cast; linarith [h6.1, h6.2]
    have h8 : (j : ℝ) < ((0 : ℤ) : ℝ) := by push_cast; linarith [h6.1, h6.2]
    have h9 : -1 < j := by exact_mod_cast h7
    have h10 : j < 0 := by exact_mod_cast h8
    omega
  · have h5 : w = -((row α (r+1)).d - 2 * Int.fract (-y)) - 2 * ((m - ⌊-y⌋ : ℤ) : ℝ) := by
      push_cast; rw [hD]; linarith
    generalize m - ⌊-y⌋ = j at h5
    by_contra hcon
    have h6 := abs_lt.1 (not_le.1 hcon)
    have h7 : ((0 : ℤ) : ℝ) < j := by push_cast; linarith [h6.1, h6.2]
    have h8 : (j : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [h6.1, h6.2]
    have h9 : 0 < j := by exact_mod_cast h7
    have h10 : j < 1 := by exact_mod_cast h8
    omega

/-- For |y| < πc_{r+1}, |y| ≠ πd_{r+1} no edge of the arc from -g' + y to g' + y has the height π. -/
theorem off_tie (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {η : ℝ} (hη : |η| < (row α (r+1)).c)
    (hd : |η| ≠ (row α (r+1)).d) :
    offG α r + η ∈ Off α ((row α r).u + 2 * (row α r).v) := by
  obtain ⟨e1, e2, e3⟩ := next_data hL.le_half r
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  have hI := (hL.adm (show 1 ≤ r+1 by omega) h).inv (r+1) le_rfl
  have hA1 := hL.A_le (show 1 ≤ r+1 by omega) h
  have hα := hL.pos
  have hdA : (row α (r+1)).d = (row α (r+1)).A - (row α (r+1)).c := rfl
  -- the two ends
  have hend : ∀ (P : ℝ) (m : ℤ), |P| = (row α (r+1)).d → nd (P + 2 * m + η) ≠ 0 := fun P m hP h0 => by
    have h1 := abs_add_le P η
    rw [add_right_comm, nd_of (by linarith)] at h0
    have h2 : P = -η := by linarith [abs_eq_zero.1 h0]
    rw [h2, abs_neg] at hP
    exact hd hP
  refine off_iff.2 fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have h1 := hend (dG α r) n₀ (abs_dG hL.le_half r)
    rw [← s0] at h1
    rwa [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  · rcases hj.lt_or_eq with hj1 | hj1
    · have h1 := nd_arc hL h hj0 hj1
      have h2 := nd_shift (offG α r + 2 * j * α) η
      rw [add_right_comm] at h2
      have h3 := hI.c_le
      have h4 := hI.c_pos
      intro h0
      linarith
    · rw [hj1]
      have := hend (-dG α r) n₃ (by rw [abs_neg]; exact abs_dG hL.le_half r)
      rwa [← s3, add_right_comm] at this

/-- For |y| < πc_r no edge from t_u + y up to the last one before g' + y has the height π. -/
theorem off_between (hL : IsLen α Λ) {r : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {n : ℕ} (hn : n < (row α r).v) {η : ℝ}
    (hη : |η| < (row α r).c) : -((row α r).σ * (row α r).A) + η ∈ Off α n := by
  have hI := inv0 hL h
  have hc := hI.c_le
  have hc0 := hI.c_pos
  have hA := hL.A_le h1 (lt_of_succ h).le
  have hsum : (row α r).A + (row α r).c ≤ 1 := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [(next_data hL.le_half k).1]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact le_rfl
    · have := hL.A_le hk (le_trans (by exact_mod_cast (by omega : k ≤ k+1+1)) h); linarith [hL.pos]
  refine off_iff.2 fun j hj => ?_
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · have a2 := abs_offA hL h
    have h3 : |-((row α r).σ * (row α r).A) + η| ≤ 1 := (abs_add_le _ _).trans (by rw [abs_neg, a2]; linarith)
    have h4 := nd_of h3 0
    rw [Int.cast_zero, mul_zero, add_zero] at h4
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, h4]
    intro h5
    have h6 : (row α r).σ * (row α r).A = η := by linarith [abs_eq_zero.1 h5]
    rw [h6] at a2
    linarith
  · have h2 := nd_shift (-((row α r).σ * (row α r).A) + 2 * j * α) η
    rw [add_right_comm] at h2
    have h3 := nd_between hL h1 h hj0 (by omega : j < _)
    intro h0
    linarith

/-! ### The comparisons in terms of the heights -/

theorem log_sinh_at (θ x : ℝ) : Real.log ‖Complex.sinh (((x:ℂ) + θ * Complex.I) / 2)‖ = Th x (θ - π) := by
  have h := log_sinh_Th x (θ - π)
  rwa [show π + (θ - π) = θ by ring] at h

theorem edgePl_LP (μ : Measure Cyl) (θ x : ℝ) : edgePl α (VC μ) θ x = LP α μ (θ - π) x := by
  unfold edgePl LP VP
  rw [log_sinh_at, show π + (θ - π - π*α) = θ - π*α by ring, show π + (θ - π + π*α) = θ + π*α by ring]

theorem edgePl_per (μ : Measure Cyl) (θ : ℝ) (m : ℤ) (x : ℝ) : edgePl α (VC μ) (θ + 2 * π * m) x = edgePl α (VC μ) θ x := by
  rw [edgePl_LP, edgePl_LP, show θ + 2 * π * m - π = θ - π + m * (2*π) by ring, LP_per]

/-- 𝓛 depends only on the distance of the height from π. -/
theorem edgePl_dpi {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) {θ θ' : ℝ} (h : dpi θ = dpi θ') (x : ℝ) :
    edgePl α (VC μ) θ x = edgePl α (VC μ) θ' x := by
  have hπ := Real.pi_pos
  have key : ∀ θ : ℝ, edgePl α (VC μ) θ x = LP α μ (dpi θ) x := fun θ => by
    have h1 := LP_nd (α := α) hμ (θ/π - 1) x
    rw [edgePl_LP, show θ - π = π * (θ/π - 1) by field_simp, ← h1]
    unfold nd
    rw [show π + π * (θ/π - 1) = θ by field_simp; ring, mul_div_cancel₀ _ hπ.ne']
  rw [key, key, h]

theorem hgt_pk (α θ : ℝ) (k : ℕ) : π * (θ/π - 1 + 2 * k * α) = θ + 2 * k * (π*α) - π := by
  have hπ := Real.pi_pos.ne'
  field_simp
  ring

theorem hgt_nd (α θ : ℝ) (k : ℕ) : nd (θ/π - 1 + 2 * k * α) = dpi (θ + 2 * k * (π*α)) / π := by
  unfold nd
  rw [hgt_pk, show π + (θ + 2 * k * (π*α) - π) = θ + 2 * k * (π*α) by ring]

theorem hgt_g (α : ℝ) (r : ℕ) (y : ℝ) : (-(tU α r + 2 * (row α r).v * (π*α)) + y)/π - 1 = offG α r + y/π := by
  have hπ := Real.pi_pos.ne'
  unfold offG tU; field_simp; ring

theorem tieM_hgt (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (H : ℕ → ℝ → ℝ) (y x : ℝ) : tieM α H r (y/π) x =
    4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α H (r+1) x := by
  have hπ := Real.pi_pos
  have hc : 0 < 2 * (row α (r+1)).c := by have := hL.c_pos (j := r+1) (by omega) h; linarith
  unfold tieM
  rw [abs_div, abs_of_pos hπ, mul_div_cancel₀ _ hπ.ne', show |y| / (2 * (row α (r+1)).c) = |y / (2 * (row α (r+1)).c)| by
    rw [abs_div, abs_of_pos hc], Real.cos_abs]

theorem edgeDiff_eq (ρ : ℕ → ℝ → ℝ) (θ : ℝ) (k : ℕ) (x : ℝ) : edgeDiff α ρ θ k x = LD α ρ (θ/π - 1) k x := by
  unfold edgeDiff LD
  rw [log_sinh_at, log_sinh_at, hgt_pk, show π * (θ/π - 1) = θ - π by have := Real.pi_pos.ne'; field_simp]
  simp only [hgt_pk]

/-- The heights reached from -g' after v, u+v and u+2v steps are -t, t and g' modulo 2π. -/
theorem heights_tie (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {g : ℝ} (hg : g = tU α r + 2 * (row α r).v * (π*α)) :
    ∃ m₂ m₃ : ℤ,
    -g + 2 * ((row α r).v : ℕ) * (π*α) = -tU α r ∧
    -g + 2 * ((row α r).u + (row α r).v : ℕ) * (π*α) = tU α r + 2 * π * m₂ ∧
    -g + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * (π*α) = g + 2 * π * m₃ := by
  obtain ⟨⟨nu, hu⟩, -⟩ := steps_uv (inv0 hL h)
  refine ⟨nu - 1, nu - 1 - 1 + 1, ?_, ?_, ?_⟩ <;> rw [hg] <;> unfold tU <;> push_cast
  · ring
  · linear_combination 2 * π * hu
  · linear_combination 2 * π * hu

/-- The comparisons of the edges θ + 2ka for a function F(θ,k,x) which is 𝓛_{θ+2ka}(x) up to a function of θ and x.  The intervals
with `adm θ n` are allowed, `ok θ x` is the condition on the first edge. -/
structure Compare (α : ℝ) (Λ : ℕ∞) (H : ℕ → ℝ → ℝ) (adm : ℝ → ℕ → Prop) (ok : ℝ → ℝ → Prop) (F : ℝ → ℕ → ℝ → ℝ) : Prop where
  closest : ∀ (θ : ℝ) (n k₀ k : ℕ), adm θ n → k₀ ≤ n → k ≤ n →
    (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) → dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) →
      ∀ x, ok θ x → x ≠ 0 ∨ dpi (θ + 2 * k * (π*α)) < π → F θ k x < F θ k₀ x
  uniform : ∀ (θ : ℝ) (n : ℕ), adm θ n → ∀ K : Set ℝ, IsCompact K → (0:ℝ) ∉ K → ∃ ε, 0 < ε ∧ ∀ k₀ ≤ n, ∀ k ≤ n,
    (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) → dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) →
      ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ F (θ + y) k₀ x - F (θ + y) k x
  tie : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ g, g = tU α r + 2 * (row α r).v * (π*α) → ∀ x y, |y| < π * (row α (r+1)).c →
    adm (-g + y) ((row α r).u + 2 * (row α r).v) → ¬ (r = 0 ∧ x = 0 ∧ y = 0) →
      4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α H (r+1) x ≤
        min (F (-g + y) ((row α r).u + 2 * (row α r).v) x) (F (-g + y) 0 x) -
          max (F (-g + y) (row α r).v x) (F (-g + y) ((row α r).u + (row α r).v) x)
  between : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ k : ℕ, 0 < k → k < (row α r).v → ∀ x y, x ≠ 0 → |y| < π * (row α r).c →
    F (tU α r + y) k x < F (tU α r + y) 0 x

theorem compare_of (hL : IsLen α Λ) (b z : ℝ) {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D F : ℝ → ℕ → ℝ → ℝ}
    (hD : ∀ n, DV α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (U n) G n D) (hF : ∀ θ k x, F θ k x = D (θ/π - 1) k x)
    (hU : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ n < (row α r).v, ∀ η, |η| < (row α r).c →
      -((row α r).σ * (row α r).A) + η ∈ U n) :
    Compare α Λ (hE Λ α b z) (fun θ n => θ/π - 1 ∈ U n) (fun θ x => G (θ/π - 1) x) F := by
  have hπ := Real.pi_pos
  have hadd : ∀ θ y : ℝ, (θ + y)/π - 1 = θ/π - 1 + y/π := fun θ y => by ring
  have habs : ∀ y : ℝ, |y/π| = |y|/π := fun y => by rw [abs_div, abs_of_pos hπ]
  refine ⟨fun θ n k₀ k h1 h2 h3 h4 h5 x h6 h7 => ?_, fun θ n h1 K hK hK0 => ?_, fun r h g hg x y hy ha hx => ?_,
    fun r h1 h k hk hkv x y hx hy => ?_⟩
  · rw [hF, hF]
    refine DV.closest hL b z (hD n) h1 h2 h3 (fun j hj => ?_) ?_ h6 ?_
    · rw [hgt_nd, hgt_nd]; exact div_le_div_of_nonneg_right (h4 j hj) hπ.le
    · rw [hgt_nd, hgt_nd]; exact div_lt_div_of_pos_right h5 hπ
    · rcases h7 with h7 | h7
      · exact good_of_ne h7 _
      · refine good_of_nd ?_ x
        rw [hgt_nd, div_lt_one hπ]; exact h7
  · obtain ⟨ε, e1, e2⟩ := DV.uniform hL b z (hD n) h1 hK hK0
    refine ⟨ε, e1, fun k₀ hk₀ k hk h4 h5 x hx y hy => ?_⟩
    rw [hF, hF, hadd]
    refine e2 k₀ hk₀ k hk (fun j hj => ?_) ?_ x hx (y/π) ?_
    · rw [hgt_nd, hgt_nd]; exact div_le_div_of_nonneg_right (h4 j hj) hπ.le
    · rw [hgt_nd, hgt_nd]; exact div_lt_div_of_pos_right h5 hπ
    · rw [habs, div_le_iff₀ hπ]
      have := Real.two_le_pi
      nlinarith [abs_nonneg y]
  · have e : (-g + y)/π - 1 = offG α r + y/π := by rw [hg, hgt_g]
    rw [hF, hF, hF, hF, e]
    rw [e] at ha
    have hη : |y/π| < (row α (r+1)).c := by rw [habs, div_lt_iff₀ hπ, mul_comm]; exact hy
    have h1 := DV.tie hL b z (hD _) h le_rfl hη ha (x := x) (fun h0 => hx ⟨h0.1, h0.2.1, by
      have := h0.2.2
      rcases div_eq_zero_iff.1 this with h2 | h2
      · exact h2
      · exact absurd h2 hπ.ne'⟩)
    rwa [tieM_hgt hL h] at h1
  · have e : (tU α r + y)/π - 1 = -((row α r).σ * (row α r).A) + y/π := by unfold tU; field_simp; ring
    rw [hF, hF, e]
    have hη : |y/π| < (row α r).c := by rw [habs, div_lt_iff₀ hπ, mul_comm]; exact hy
    exact DV.between hL b z (hD ((row α r).v - 1)) h1 h hk hkv (by omega) (by omega) hη (hU r h1 h _ (by omega) _ hη) hx

/-! ### Irrational angles -/

theorem hgt_cont {G : ℝ × ℝ → ℝ} {θ x : ℝ} (h : ContinuousAt G (θ/π - 1, x)) :
    ContinuousAt (fun q : ℝ × ℝ => G (q.1/π - 1, q.2)) (θ, x) := by
  have h2 : ContinuousAt (fun q : ℝ × ℝ => (q.1/π - 1, q.2)) (θ, x) := by fun_prop
  exact ContinuousAt.comp (f := fun q : ℝ × ℝ => (q.1/π - 1, q.2)) h h2

theorem hgt_adm {α θ : ℝ} {n : ℕ} (h : ∀ j ≤ n, dpi (θ + 2 * j * (π*α)) ≠ 0) : θ/π - 1 ∈ Off α n :=
  off_iff.2 fun j hj => by rw [hgt_nd]; exact div_ne_zero (h j hj) Real.pi_pos.ne'

theorem hgt_good (α : ℝ) {θ x : ℝ} (k : ℕ) (h : x ≠ 0 ∨ dpi (θ + 2 * k * (π*α)) < π) : Good (θ/π - 1 + 2 * k * α) x := by
  rcases h with h | h
  · exact good_of_ne h _
  · refine good_of_nd ?_ x
    rw [hgt_nd, div_lt_one Real.pi_pos]; exact h

theorem hgt_good0 {θ x : ℝ} (h : x ≠ 0 ∨ dpi θ < π) : Good (θ/π - 1) x := by
  have h1 := hgt_good 0 (θ := θ) (x := x) 0 (by rwa [Nat.cast_zero, mul_zero, zero_mul, add_zero])
  rwa [mul_zero, add_zero] at h1

theorem edgeDiff_zero (ρ : ℕ → ℝ → ℝ) (θ x : ℝ) : edgeDiff α ρ θ 0 x = 0 := by unfold edgeDiff; simp

section Irr
variable (hL : IsLen α ⊤) (b z : ℝ)
include hL

theorem dV_irr (n : ℕ) : DV α (cylT α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)) (Off α n) Good n (LD α (rhoE ⊤ α b z)) :=
  dV_diff hL (eqComp hL b z) (fun j _ => spdE_cont hL b z (.U j)) (fun j _ => ⟨bdC α, fun x => spdE_bd hL b z (.U j) x⟩) n

theorem compare_irr : Compare α ⊤ (hE ⊤ α b z) (fun θ n => θ/π - 1 ∈ Off α n) (fun θ x => Good (θ/π - 1) x)
    (edgeDiff α (rhoE ⊤ α b z)) :=
  compare_of hL b z (fun n => dV_irr hL b z n) (edgeDiff_eq _) fun _ h1 h _ hn _ hη => off_between hL h1 h hn hη

theorem edgeDiff_ae (θ : ℝ) : ∀ᵐ x : ℝ, ∀ k : ℕ, edgeDiff α (rhoE ⊤ α b z) θ k x =
    edgePl α (VC (cylE α b z)) (θ + 2 * k * (π*α)) x - edgePl α (VC (cylE α b z)) θ x := by
  have h := LD_ae hL (eqComp hL b z) (fun j _ => spdE_cont hL b z (.U j))
    (fun j _ => ⟨bdC α, fun x => spdE_bd hL b z (.U j) x⟩) (θ/π - 1)
  have hπ := Real.pi_pos.ne'
  filter_upwards [h] with x hx k
  rw [edgeDiff_eq, hx k, edgePl_LP, edgePl_LP, cylE_eq hL, hgt_pk, show π * (θ/π - 1) = θ - π by field_simp]

theorem diffB_ae (r : ℕ) (y : ℝ) : ∀ᵐ x : ℝ, diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y = edgeB α (VC (cylE α b z)) r x y := by
  obtain ⟨m₂, m₃, e1, e2, e3⟩ := heights_tie hL (r := r) le_top rfl
  filter_upwards [edgeDiff_ae hL b z (-(tU α r + 2 * (row α r).v * (π*α)) + y)] with x hx
  unfold diffB edgeB
  rw [hx, hx, hx, add_right_comm _ y (2 * (((row α r).u + 2 * (row α r).v : ℕ) : ℝ) * (π*α)), e3,
    add_right_comm _ (2 * π * (m₃:ℝ)), edgePl_per, add_right_comm _ y (2 * ((row α r).v : ℕ) * (π*α)), e1,
    add_right_comm _ y (2 * (((row α r).u + (row α r).v : ℕ) : ℝ) * (π*α)), e2, add_right_comm _ (2 * π * (m₂:ℝ)), edgePl_per]
  generalize edgePl α (VC (cylE α b z)) (-(tU α r + 2 * (row α r).v * (π*α)) + y) x = L₀
  generalize edgePl α (VC (cylE α b z)) (tU α r + 2 * (row α r).v * (π*α) + y) x = L₁
  generalize edgePl α (VC (cylE α b z)) (-tU α r + y) x = L₂
  generalize edgePl α (VC (cylE α b z)) (tU α r + y) x = L₃
  rw [show (0:ℝ) = L₀ - L₀ by ring, min_sub_sub_right, max_sub_sub_right, sub_sub_sub_cancel_right, max_comm]

theorem edgeDiff_cont {θ : ℝ} {n : ℕ} (h : ∀ j ≤ n, dpi (θ + 2 * j * (π*α)) ≠ 0) {k : ℕ} (hk : k ≤ n) {x : ℝ}
    (hx : x ≠ 0 ∨ dpi θ < π ∧ dpi (θ + 2 * k * (π*α)) < π) :
    ContinuousAt (fun q : ℝ × ℝ => edgeDiff α (rhoE ⊤ α b z) q.1 k q.2) (θ, x) := by
  have h1 := (dV_irr hL b z n).cont _ (hgt_adm h) k hk x (hgt_good0 (hx.imp_right And.left))
    (hgt_good α k (hx.imp_right And.right))
  refine (hgt_cont h1).congr (Eventually.of_forall fun q => ?_)
  exact (edgeDiff_eq _ _ _ _).symm

theorem diffB_ge (r : ℕ) {x y : ℝ} (hy : |y| < π * (row α (r+1)).c) (hyd : |y| ≠ π * (row α (r+1)).d)
    (hx : ¬ (r = 0 ∧ x = 0 ∧ y = 0)) :
    4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α (hE ⊤ α b z) (r+1) x ≤
      diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y := by
  have hπ := Real.pi_pos
  have h0 : (-(tU α r + 2 * (row α r).v * (π*α)) + y)/π - 1 ∈ Off α ((row α r).u + 2 * (row α r).v) := by
    rw [hgt_g]
    refine off_tie hL le_top ?_ ?_
    · rw [abs_div, abs_of_pos hπ, div_lt_iff₀ hπ, mul_comm]; exact hy
    · rw [abs_div, abs_of_pos hπ]
      intro h2
      rw [div_eq_iff hπ.ne', mul_comm] at h2
      exact hyd h2
  have h1 := (compare_irr hL b z).tie r le_top _ rfl x y hy h0 hx
  rw [edgeDiff_zero] at h1
  exact h1

theorem diffB_uniform {K : Set ℝ} (hK : IsCompact K) (N : ℕ) {y₀ : ℝ} (hy₀ : ∀ r ≤ N, y₀ < π * (row α (r+1)).c) : ∃ ε, 0 < ε ∧
    ∀ r ≤ N, ∀ x ∈ K, ∀ y, |y| ≤ y₀ → |y| ≠ π * (row α (r+1)).d → ¬ (r = 0 ∧ x = 0 ∧ y = 0) →
      ε ≤ diffB α (edgeDiff α (rhoE ⊤ α b z)) r x y := by
  have hπ := Real.pi_pos
  obtain ⟨ε, e1, e2⟩ := tieM_uniform hL b z hK N (η₀ := y₀/π) (fun r hr _ => by
    rw [div_lt_iff₀ hπ, mul_comm]; exact hy₀ r hr)
  refine ⟨ε, e1, fun r hr x hx y hy hyd h0 => ?_⟩
  have h1 := e2 r hr le_top x hx (y/π) (by rw [abs_div, abs_of_pos hπ]; exact div_le_div_of_nonneg_right hy hπ.le)
  rw [tieM_hgt hL le_top] at h1
  exact h1.trans (diffB_ge hL b z r (hy.trans_lt (hy₀ r hr)) hyd h0)

end Irr

/-! ### The normal derivative at the end edges -/

section Normal
variable {t y : ℝ}

theorem kL_bdd (ht : 0 < t) {y₀ : ℝ} (h0 : y₀ < t) : ∃ B, ∀ y, |y| ≤ y₀ → ∀ x, |kL t y x| ≤ B := by
  refine ⟨2 / Real.cos (π / (2*t) * y₀) * (1 / (4*t)), fun y hy x => ?_⟩
  have h1 : 0 ≤ y₀ := (abs_nonneg y).trans hy
  have h2 := cos_pos_of_lt (y := y₀) ht (by rwa [abs_of_nonneg h1])
  rw [abs_of_pos (kL_pos ht (hy.trans_lt h0) x)]
  exact (kL_le_unif ht h0 hy x).trans (mul_le_mul_of_nonneg_left (sLine_le ht x) (by positivity))

theorem KiL_bdd (ht : 0 < t) (hy : |y| < t) : ∃ B, ∀ x, |KiL t y x| ≤ B := by
  have h2 := cos_pos_of_lt ht hy
  exact ⟨4 * t / π / Real.cos (π / (2*t) * y) ^ 2 * (1 / (4*t)), fun x =>
    (KiL_abs_le ht hy x).trans (mul_le_mul_of_nonneg_left (sLine_le ht x) (by positivity))⟩

theorem conv_int_of {k f : ℝ → ℝ} (hk : Continuous k) (hb : ∃ B, ∀ x, |k x| ≤ B) (jf : Integrable f) (x : ℝ) :
    Integrable fun u => k (x - u) * f u := by
  obtain ⟨B, hB⟩ := hb
  exact jf.bdd_mul (c := B) (hk.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => hB _)

theorem conv_cont_of {k f : ℝ → ℝ} (hk : Continuous k) (hb : ∃ B, ∀ x, |k x| ≤ B) (jf : Integrable f) :
    Continuous (Plane.conv k f) := by
  obtain ⟨B, hB⟩ := hb
  have h3 : BddAbove (range fun x => ‖k x‖) := ⟨B, by rintro _ ⟨x, rfl⟩; exact hB x⟩
  refine (h3.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ) jf hk).congr fun x => ?_
  unfold Plane.conv convolution
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [ContinuousLinearMap.mul_apply']; ring)

/-- ∂_y (K_y * f) = κ_y * f for integrable f and |y| < t. -/
theorem conv_deriv (ht : 0 < t) (hy : |y| < t) {f : ℝ → ℝ} (jf : Integrable f) (x : ℝ) :
    HasDerivAt (fun y => Plane.conv (KiL t y) f x) (Plane.conv (kL t y) f x) y := by
  obtain ⟨y₀, h1, h2⟩ := exists_between hy
  obtain ⟨B, hB⟩ := kL_bdd ht h2
  have hU : {z : ℝ | |z| < y₀} ∈ 𝓝 y := (isOpen_lt continuous_abs continuous_const).mem_nhds h1
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℝ)
    (F := fun y u => KiL t y (x - u) * f u) (F' := fun y u => kL t y (x - u) * f u)
    (x₀ := y) (s := {z : ℝ | |z| < y₀}) (bound := fun u => B * |f u|) hU ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [hU] with z hz
    exact (conv_int_of (continuous_KiL ht (lt_trans hz h2)) (KiL_bdd ht (lt_trans hz h2)) jf x).aestronglyMeasurable
  · exact conv_int_of (continuous_KiL ht hy) (KiL_bdd ht hy) jf x
  · exact (conv_int_of (continuous_kL ht hy) ⟨B, hB y h1.le⟩ jf x).aestronglyMeasurable
  · refine Eventually.of_forall fun u z hz => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB z (le_of_lt hz) _) (norm_nonneg _)
  · exact jf.abs.const_mul B
  · exact Eventually.of_forall fun u z hz => (hasDerivAt_KiL ht (lt_trans hz h2) (x - u)).mul_const _

/-- K_y * (δ_0 or H) + K_y * W + Σ_i (K_{t-Y_i+y} - K_{t-Y_i-y}) * ρ_i. -/
def nG (t : ℝ) (q : ℕ) (H W : ℝ → ℝ) (I : Finset ℕ) (Y : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (y x : ℝ) : ℝ :=
  (if q = 1 then KiL t y x else Plane.conv (KiL t y) H x) + Plane.conv (KiL t y) W x +
    ∑ i ∈ I, (Plane.conv (KiL t (t - Y i + y)) (ρ i) x - Plane.conv (KiL t (t - Y i - y)) (ρ i) x)

/-- Its derivative at y = 0. -/
def nD (t : ℝ) (q : ℕ) (H W : ℝ → ℝ) (I : Finset ℕ) (Y : ℕ → ℝ) (ρ : ℕ → ℝ → ℝ) (x : ℝ) : ℝ :=
  (if q = 1 then kL t 0 x else Plane.conv (kL t 0) H x) + Plane.conv (kL t 0) W x +
    ∑ i ∈ I, 2 * Plane.conv (kL t (t - Y i)) (ρ i) x

section NG
variable {q : ℕ} {H W : ℝ → ℝ} {I : Finset ℕ} {Y : ℕ → ℝ}

theorem conv_KiL_neg (t y : ℝ) (f : ℝ → ℝ) (x : ℝ) : Plane.conv (KiL t (-y)) f x = -Plane.conv (KiL t y) f x := by
  unfold Plane.conv
  rw [← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun u => by simp only [KiL_odd]; ring)

theorem nG_neg (y x : ℝ) : nG t q H W I Y ρ (-y) x = -nG t q H W I Y ρ y x := by
  unfold nG
  have h1 : ∑ i ∈ I, (Plane.conv (KiL t (t - Y i + -y)) (ρ i) x - Plane.conv (KiL t (t - Y i - -y)) (ρ i) x) =
      -∑ i ∈ I, (Plane.conv (KiL t (t - Y i + y)) (ρ i) x - Plane.conv (KiL t (t - Y i - y)) (ρ i) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← sub_eq_add_neg, sub_neg_eq_add]; ring
  rw [h1, conv_KiL_neg, conv_KiL_neg, KiL_odd]
  split_ifs <;> ring

variable (ht : 0 < t) (jH : q ≠ 1 → Integrable H) (jW : Integrable W) (jρ : ∀ i ∈ I, Integrable (ρ i))
include ht jH jW jρ

theorem nG_deriv (hY : ∀ i ∈ I, 0 < Y i ∧ Y i ≤ t) (x : ℝ) :
    HasDerivAt (fun y => nG t q H W I Y ρ y x) (nD t q H W I Y ρ x) 0 := by
  have h0 : |(0:ℝ)| < t := by rwa [abs_zero]
  have d0 : HasDerivAt (fun y => if q = 1 then KiL t y x else Plane.conv (KiL t y) H x)
      (if q = 1 then kL t 0 x else Plane.conv (kL t 0) H x) 0 := by
    by_cases hq : q = 1
    · simp only [ite_eq_left hq]; exact hasDerivAt_KiL ht h0 x
    · simp only [ite_eq_right hq]; exact conv_deriv ht h0 (jH hq) x
  have d3 : HasDerivAt (fun y => ∑ i ∈ I, (Plane.conv (KiL t (t - Y i + y)) (ρ i) x - Plane.conv (KiL t (t - Y i - y)) (ρ i) x))
      (∑ i ∈ I, 2 * Plane.conv (kL t (t - Y i)) (ρ i) x) 0 := by
    refine HasDerivAt.fun_sum fun i hi => ?_
    obtain ⟨a1, a2⟩ := hY i hi
    have a3 : |t - Y i| < t := by rw [abs_of_nonneg (by linarith)]; linarith
    have d1 := HasDerivAt.comp_const_add (t - Y i) 0 (f := fun y => Plane.conv (KiL t y) (ρ i) x)
      (f' := Plane.conv (kL t (t - Y i)) (ρ i) x) (by rw [add_zero]; exact conv_deriv ht a3 (jρ i hi) x)
    have d2 := HasDerivAt.comp_const_sub (t - Y i) 0 (f := fun y => Plane.conv (KiL t y) (ρ i) x)
      (f' := Plane.conv (kL t (t - Y i)) (ρ i) x) (by rw [sub_zero]; exact conv_deriv ht a3 (jρ i hi) x)
    exact (d1.sub d2).congr_deriv (by ring)
  exact (d0.add (conv_deriv ht h0 jW x)).add d3

theorem nG_cont {δ : ℝ} (hδ : δ ≤ t) (hY : ∀ i ∈ I, δ ≤ Y i ∧ Y i ≤ t) (hy : |y| < δ) :
    Continuous (nG t q H W I Y ρ y) := by
  have hy' := abs_lt.1 hy
  have h0 : |y| < t := hy.trans_le hδ
  unfold nG
  refine (Continuous.add ?_ (conv_cont_of (continuous_KiL ht h0) (KiL_bdd ht h0) jW)).add
    (continuous_finsetSum _ fun i hi => ?_)
  · split_ifs with hq
    · exact continuous_KiL ht h0
    · exact conv_cont_of (continuous_KiL ht h0) (KiL_bdd ht h0) (jH hq)
  · obtain ⟨a1, a2⟩ := hY i hi
    have a3 : |t - Y i + y| < t := abs_lt.2 ⟨by linarith, by linarith⟩
    have a4 : |t - Y i - y| < t := abs_lt.2 ⟨by linarith, by linarith⟩
    exact (conv_cont_of (continuous_KiL ht a3) (KiL_bdd ht a3) (jρ i hi)).sub
      (conv_cont_of (continuous_KiL ht a4) (KiL_bdd ht a4) (jρ i hi))

theorem nD_cont (hY : ∀ i ∈ I, 0 < Y i ∧ Y i ≤ t) : Continuous (nD t q H W I Y ρ) := by
  have key : ∀ {y : ℝ} {f : ℝ → ℝ}, |y| < t → Integrable f → Continuous (Plane.conv (kL t y) f) := fun {y f} hy jf => by
    obtain ⟨B, hB⟩ := kL_bdd ht hy
    exact conv_cont_of (continuous_kL ht hy) ⟨B, hB y le_rfl⟩ jf
  have h0 : |(0:ℝ)| < t := by rwa [abs_zero]
  unfold nD
  refine (Continuous.add ?_ (key h0 jW)).add (continuous_finsetSum _ fun i hi => ?_)
  · split_ifs with hq
    · exact continuous_kL ht h0
    · exact key h0 (jH hq)
  · obtain ⟨a1, a2⟩ := hY i hi
    exact continuous_const.mul (key (by rw [abs_of_nonneg (by linarith)]; linarith) (jρ i hi))

end NG

end Normal

/-! ### The total densities as sums of convolutions -/

theorem ft_kL {t y : ℝ} (ht : 0 < t) (hy : |y| < t) (k : ℝ) :
    Plane.ft (kL t y) k = ((Real.cosh (y * k) / Real.cosh (t * k) : ℝ) : ℂ) := fourier_kL ht hy k

/-- The kernels K_{t-Y+y} - K_{t-Y-y} for 0 ≤ y < Y ≤ t. -/
theorem Ksrc_conv {t y Y : ℝ} (ht : 0 < t) (h0 : 0 ≤ y) (hy : y < Y) (hY : Y ≤ t) {f : ℝ → ℝ} (jf : Integrable f) (x : ℝ) :
    Plane.conv (Ksrc t y Y) f x = Plane.conv (KiL t (t - Y + y)) f x - Plane.conv (KiL t (t - Y - y)) f x := by
  have a3 : |t - Y + y| < t := abs_lt.2 ⟨by linarith, by linarith⟩
  have a4 : |t - Y - y| < t := abs_lt.2 ⟨by linarith, by linarith⟩
  unfold Plane.conv
  rw [← integral_sub (conv_int_of (continuous_KiL ht a3) (KiL_bdd ht a3) jf x)
    (conv_int_of (continuous_KiL ht a4) (KiL_bdd ht a4) jf x)]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  unfold Ksrc
  rw [max_eq_right hy.le, min_eq_left hy.le]
  ring

section Mass
variable (hL : IsLen α Λ) (C : Plane.Competitor α Λ T ρ τ)
include hL C

/-- The offsets π(A_q - A_i) of the rows q < i < s lie between that of row q+1 and πc_q. -/
theorem run_Y {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) : ∀ i ∈ Finset.Ioo q s,
    π * ((row α q).A - (row α (q+1)).A) ≤ π * ((row α q).A - (row α i).A) ∧
      π * ((row α q).A - (row α i).A) ≤ π * (row α q).c := fun i hi => by
  have hπ := Real.pi_pos
  obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
  have a2 := hL.A_strict (h1.trans h5.le) h6 h.le
  rw [h.A_eq] at a2
  refine ⟨mul_le_mul_of_nonneg_left ?_ hπ.le, mul_le_mul_of_nonneg_left (by unfold Step.d at a2; linarith) hπ.le⟩
  rcases (show q + 1 ≤ i by omega).eq_or_lt with h7 | h7
  · rw [← h7]
  · have a3 := hL.A_strict (i := q+1) (by omega) h7 (le_trans (by exact_mod_cast h6.le) h.le)
    linarith

/-- The offset of the first row below q is positive and at most πc_q. -/
theorem run_first {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) : 0 < π * ((row α q).A - (row α (q+1)).A) ∧
    π * ((row α q).A - (row α (q+1)).A) ≤ π * (row α q).c := by
  have hπ := Real.pi_pos
  have h2 : ((q+1:ℕ):ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h.lt) h.le
  have a1 := hL.A_strict h1 (Nat.lt_succ_self q) h2
  refine ⟨mul_pos hπ (by linarith), mul_le_mul_of_nonneg_left ?_ hπ.le⟩
  rcases (show q + 1 ≤ s from h.lt).eq_or_lt with h7 | h7
  · rw [h7, h.A_eq]; unfold Step.d; linarith
  · have a3 := hL.A_strict (i := q+1) (by omega) h7 h.le
    rw [h.A_eq] at a3
    unfold Step.d at a3; linarith

/-- (4.22) for the rows q, …, s: 2T_q = κ_0 * (H_{q-1} + W) + 2 Σ_{q<i<s} κ_{π(A_i-d_q)} * ρ_i almost everywhere, where H_0 = δ_0
and κ_y = ∂_y K_y has the transform cosh(yk)/cosh(tk). -/
theorem mass_fun {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) : ∀ᵐ x : ℝ, 2 * T q x =
    nD (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (srcW α Λ T ρ τ q s) (Finset.Ioo q s)
      (fun i => π * ((row α q).A - (row α i).A)) ρ x := by
  have hπ := Real.pi_pos
  have h2 : (q:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast h.lt.le) h.le
  have h2' : (q:ℕ∞) < Λ := lt_of_lt_of_le (by exact_mod_cast h.lt) h.le
  have hc := mul_pos hπ (hL.c_pos h1 h2)
  have h0 : |(0:ℝ)| < π * (row α q).c := by rwa [abs_zero]
  have iK := integrable_kL hc h0
  have hY : ∀ i ∈ Finset.Ioo q s, |π * (row α q).c - π * ((row α q).A - (row α i).A)| < π * (row α q).c := fun i hi => by
    obtain ⟨a1, a2⟩ := run_Y hL C h h1 i hi
    have a3 := (run_first hL C h h1).1
    rw [abs_of_nonneg (by linarith)]; linarith
  have hρ : ∀ i ∈ Finset.Ioo q s, Integrable (ρ i) := fun i hi => by
    obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
    exact C.int_ρ i (h1.trans h5.le) (le_trans (by exact_mod_cast h6.le) h.le)
  have iW := srcW_int C h h1
  have i2 : Integrable (fun x => if q = 1 then kL (π * (row α q).c) 0 x else
      Plane.conv (kL (π * (row α q).c) 0) (Plane.holes Λ T ρ τ (q-1)) x) ∧ ∀ k : ℝ,
        Plane.ft (fun x => if q = 1 then kL (π * (row α q).c) 0 x else
          Plane.conv (kL (π * (row α q).c) 0) (Plane.holes Λ T ρ τ (q-1)) x) k =
            ((Real.cosh (0 * k) / Real.cosh (π * (row α q).c * k) : ℝ) : ℂ) * Fh Λ T ρ τ k (q-1) := by
    by_cases hq : q = 1
    · simp only [ite_eq_left hq]
      refine ⟨iK, fun k => ?_⟩
      rw [ft_kL hc h0, hq]
      unfold Fh
      simp
    · simp only [ite_eq_right hq]
      have h3 := C.int_H (j := q-1) (by omega) (le_trans (by exact_mod_cast Nat.sub_le q 1) h2)
      refine ⟨conv_integrable iK h3, fun k => ?_⟩
      rw [Plane.ft_conv iK h3, ft_kL hc h0, Fh_of Λ T ρ τ k (by omega)]
  have i3 := conv_integrable iK iW
  have i4 : ∀ i ∈ Finset.Ioo q s, Integrable fun x =>
      2 * Plane.conv (kL (π * (row α q).c) (π * (row α q).c - π * ((row α q).A - (row α i).A))) (ρ i) x :=
    fun i hi => (conv_integrable (integrable_kL hc (hY i hi)) (hρ i hi)).const_mul 2
  have i5 : Integrable fun x => ∑ i ∈ Finset.Ioo q s,
      2 * Plane.conv (kL (π * (row α q).c) (π * (row α q).c - π * ((row α q).A - (row α i).A))) (ρ i) x :=
    integrable_finsetSum _ i4
  have i23 : Integrable fun x => (if q = 1 then kL (π * (row α q).c) 0 x else
      Plane.conv (kL (π * (row α q).c) 0) (Plane.holes Λ T ρ τ (q-1)) x) +
        Plane.conv (kL (π * (row α q).c) 0) (srcW α Λ T ρ τ q s) x := i2.1.add i3
  refine ae_of_ft ((C.int_T q h1 h2).const_mul 2) (i23.add i5) fun k hk => ?_
  have hm := mass_run hL C hk h h1
  have hF : Fh Λ T ρ τ k q + Plane.ft (ρ q) k = Plane.ft (T q) k := by
    have e : Plane.holes Λ T ρ τ q = fun x => T q x - ρ q x := by
      funext x; unfold Plane.holes; rw [ite_eq_right h2'.ne, add_zero]
    rw [Fh_of Λ T ρ τ k h1, e, ft_sub' (C.int_T q h1 h2) (C.int_ρ q h1 h2)]; ring
  rw [hF] at hm
  have g5 := Plane.ft_add i23 i5 k
  have g4 := Plane.ft_add i2.1 i3 k
  rw [Plane.ft_sum _ i4 k] at g5
  refine Eq.trans ?_ g5.symm
  rw [g4, i2.2 k, Plane.ft_conv iK iW, ft_kL hc h0, Plane.ft_smul]
  have hC : (Real.cosh (π * (row α q).c * k) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have g6 : ∑ i ∈ Finset.Ioo q s, Plane.ft (fun x =>
      2 * Plane.conv (kL (π * (row α q).c) (π * (row α q).c - π * ((row α q).A - (row α i).A))) (ρ i) x) k =
      (Real.cosh (π * (row α q).c * k) : ℂ)⁻¹ *
        (2 * ∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Plane.ft_smul, Plane.ft_conv (integrable_kL hc (hY i hi)) (hρ i hi), ft_kL hc (hY i hi),
      show (π * (row α q).c - π * ((row α q).A - (row α i).A)) * k = k * (π * ((row α i).A - (row α q).d)) by
        unfold Step.d; ring]
    push_cast; field_simp
  rw [g6, zero_mul, Real.cosh_zero]
  generalize (∑ i ∈ Finset.Ioo q s, (Real.cosh (k * (π * ((row α i).A - (row α q).d))) : ℂ) * Plane.ft (ρ i) k) = B at hm ⊢
  unfold Ch at hm
  push_cast at hm hC ⊢
  generalize Complex.cosh (↑π * ↑(row α q).c * ↑k) = Q at hm hC ⊢
  field_simp
  linear_combination hm

/-- 2T_J = κ_0 * H_{J-1} almost everywhere at the terminal row. -/
theorem mass_fun_last {q : ℕ} (h : (q:ℕ∞) = Λ) : ∀ᵐ x : ℝ, 2 * T q x =
    nD (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (fun _ => 0) ∅ (fun _ => 0) ρ x := by
  subst h
  have hπ := Real.pi_pos
  have hJ : Complete α q := hL.complete
  have h1 := hJ.one_le
  have hc := mul_pos hπ (hL.c_pos h1 le_rfl)
  have h0 : |(0:ℝ)| < π * (row α q).c := by rwa [abs_zero]
  have iK := integrable_kL hc h0
  have e : nD (π * (row α q).c) q (Plane.holes (q:ℕ∞) T ρ τ (q-1)) (fun _ => 0) ∅ (fun _ => 0) ρ = fun x =>
      if q = 1 then kL (π * (row α q).c) 0 x else Plane.conv (kL (π * (row α q).c) 0) (Plane.holes (q:ℕ∞) T ρ τ (q-1)) x := by
    funext x; unfold nD; simp [Plane.conv]
  rw [e]
  have hπc : (0:ℝ) ≤ π * (row α q).c := hc.le
  have key : ∀ k : ℝ, k ≠ 0 → 2 * (Ch (row α q).c k : ℂ) * Plane.ft (T q) k = Fh q T ρ τ k (q-1) := fun k hk =>
    (phE_last hJ C (sF_strings (q := k) hL C hk) le_rfl hπc).2
  have hC : ∀ k : ℝ, (Real.cosh (π * (row α q).c * k) : ℂ) ≠ 0 := fun k => by exact_mod_cast (Real.cosh_pos _).ne'
  by_cases hq : q = 1
  · simp only [ite_eq_left hq]
    refine ae_of_ft ((C.int_T q h1 le_rfl).const_mul 2) iK fun k hk => ?_
    have h3 := key k hk
    have h4 := hC k
    rw [Plane.ft_smul, ft_kL hc h0, zero_mul, Real.cosh_zero]
    rw [show Fh (q:ℕ∞) T ρ τ k (q-1) = 1 by rw [hq]; rfl] at h3
    unfold Ch at h3
    push_cast at h3 h4 ⊢
    field_simp
    linear_combination h3
  · simp only [ite_eq_right hq]
    have i3 : Integrable (Plane.holes (q:ℕ∞) T ρ τ (q-1)) := C.int_H (by omega) (by exact_mod_cast Nat.sub_le q 1)
    refine ae_of_ft ((C.int_T q h1 le_rfl).const_mul 2) (conv_integrable iK i3) fun k hk => ?_
    have h3 := key k hk
    have h4 := hC k
    rw [Plane.ft_smul, Plane.ft_conv iK i3, ft_kL hc h0, zero_mul, Real.cosh_zero, ← Fh_of _ T ρ τ k (by omega), ← h3]
    unfold Ch
    push_cast at h4 ⊢
    field_simp

/-- Near y = 0 the difference 𝓛_{π+πA_q-y} - 𝓛_{π+πA_q+y} is π times a function G(y,x), continuous in x and differentiable in y at
y = 0 with the derivative 2T_q. -/
theorem edge_near {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) : ∃ (δ : ℝ) (G : ℝ → ℝ → ℝ) (G' : ℝ → ℝ), 0 < δ ∧
    (∀ y, |y| < δ → Continuous (G y)) ∧ Continuous G' ∧ (∀ x, HasDerivAt (fun y => G y x) (G' x) 0) ∧
    (∀ y, |y| < δ → ∀ᵐ x : ℝ, LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x =
      π * G y x) ∧ ∀ᵐ x : ℝ, 2 * T q x = G' x := by
  have hπ := Real.pi_pos
  have hc := mul_pos hπ (hL.c_pos h1 h2)
  have jH : q ≠ 1 → Integrable (Plane.holes Λ T ρ τ (q-1)) := fun h3 =>
    C.int_H (by omega) (le_trans (by exact_mod_cast Nat.sub_le q 1) h2)
  -- negative y
  have key : ∀ {δ : ℝ} {W : ℝ → ℝ} {I : Finset ℕ} {Y : ℕ → ℝ}, (∀ y, 0 ≤ y → y < δ → ∀ᵐ x : ℝ,
      LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x =
        π * nG (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) W I Y ρ y x) → ∀ y, |y| < δ → ∀ᵐ x : ℝ,
      LP α (cylT α Λ ρ τ) (π * (row α q).A - y) x - LP α (cylT α Λ ρ τ) (π * (row α q).A + y) x =
        π * nG (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) W I Y ρ y x := fun {δ W I Y} h y hy => by
    rcases le_total 0 y with h0 | h0
    · exact h y h0 (by rwa [abs_of_nonneg h0] at hy)
    · filter_upwards [h (-y) (by linarith) (by rwa [abs_of_nonpos h0] at hy)] with x hx
      rw [nG_neg, sub_neg_eq_add, ← sub_eq_add_neg] at hx
      linarith
  rcases h2.eq_or_lt with h3 | h3
  · have jW : Integrable fun _ : ℝ => (0:ℝ) := integrable_zero _ _ _
    refine ⟨π * (row α q).c, nG (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (fun _ => 0) ∅ (fun _ => 0) ρ,
      nD (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (fun _ => 0) ∅ (fun _ => 0) ρ, hc,
      fun y hy => nG_cont hc jH jW (by simp) le_rfl (by simp) hy, nD_cont hc jH jW (by simp) (by simp),
      nG_deriv hc jH jW (by simp) (by simp), key fun y h0 hy => ?_, mass_fun_last hL C h3⟩
    filter_upwards [edge_last hL C h3 h0 hy.le] with x hx
    rw [hx]
    unfold nG
    simp [Plane.conv]
  · obtain ⟨s, hs⟩ := run_exists hL h1 h3
    have jW := srcW_int C hs h1
    have jρ : ∀ i ∈ Finset.Ioo q s, Integrable (ρ i) := fun i hi => by
      obtain ⟨h5, h6⟩ := Finset.mem_Ioo.1 hi
      exact C.int_ρ i (h1.trans h5.le) (le_trans (by exact_mod_cast h6.le) hs.le)
    obtain ⟨d0, d1⟩ := run_first hL C hs h1
    have hY := run_Y hL C hs h1
    have hY' : ∀ i ∈ Finset.Ioo q s, 0 < π * ((row α q).A - (row α i).A) ∧
        π * ((row α q).A - (row α i).A) ≤ π * (row α q).c := fun i hi => ⟨d0.trans_le (hY i hi).1, (hY i hi).2⟩
    refine ⟨π * ((row α q).A - (row α (q+1)).A),
      nG (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (srcW α Λ T ρ τ q s) (Finset.Ioo q s)
        (fun i => π * ((row α q).A - (row α i).A)) ρ,
      nD (π * (row α q).c) q (Plane.holes Λ T ρ τ (q-1)) (srcW α Λ T ρ τ q s) (Finset.Ioo q s)
        (fun i => π * ((row α q).A - (row α i).A)) ρ, d0,
      fun y hy => nG_cont hc jH jW jρ d1 hY hy, nD_cont hc jH jW jρ hY', nG_deriv hc jH jW jρ hY', key fun y h0 hy => ?_,
      mass_fun hL C hs h1⟩
    filter_upwards [edge_run hL C hs h1 h0 (hy.le.trans d1)] with x hx
    rw [hx]
    unfold nG
    rw [Finset.sum_congr rfl fun i hi => Ksrc_conv hc h0 (hy.trans_le (hY i hi).1) (hY i hi).2 (jρ i hi) x]

end Mass

/-- The row s with A_s = d_q contains the string of length D_q = u_q + v_q. -/
theorem run_len {q s : ℕ} (h : Run α Λ q s) (h1 : 1 ≤ q) : (row α s).u = (row α q).u + (row α q).v ∨
    Λ = s ∧ (row α s).v = (row α q).u + (row α q).v := by
  have hv : ∀ i, q < i → i < s → (row α i).v = (row α q).u + (row α q).v := fun i hi => by
    induction i, hi using Nat.le_induction with
    | base =>
      intro h2
      have h3 := (h.mid (q+1) (Nat.lt_succ_self q) h2).2
      have e := row_next α h1
      by_cases hs : (row α q).d < (row α q).c
      · rw [Step.next_sw _ hs] at e; rw [e]
      · rw [Step.next_not _ hs] at e; rw [e] at h3
        exact absurd h3.symm (sg_ne α q)
    | succ i hi ih =>
      intro h2
      have h3 := (h.mid (i+1) (by omega) h2).2
      have h4 := (h.mid i hi (by omega)).2
      have e := row_next α (i := i) (by omega)
      by_cases hs : (row α i).d < (row α i).c
      · rw [Step.next_sw _ hs] at e; rw [e, ← h4] at h3
        exact absurd h3 (sg_ne α i)
      · rw [Step.next_not _ hs] at e; rw [e]; exact ih (by omega)
  obtain ⟨i, hi⟩ : ∃ i, s = i + 1 := ⟨s - 1, by have := h.lt; omega⟩
  have hqi : q ≤ i := by have := h.lt; omega
  have e := row_next α (i := i) (h1.trans hqi)
  rw [← hi] at e
  rcases hqi.eq_or_lt with h2 | h2
  · subst h2
    by_cases hs : (row α q).d < (row α q).c
    · rw [Step.next_sw _ hs] at e
      rcases h.fin with h3 | h3
      · have h4 := h3.1
        rw [e] at h4
        exact absurd h4 (sg_ne α q)
      · exact Or.inr ⟨h3.1, by rw [e]⟩
    · rw [Step.next_not _ hs] at e
      exact Or.inl (by rw [e])
  · have h4 := (h.mid i h2 (by omega)).2
    have h5 := hv i h2 (by omega)
    by_cases hs : (row α i).d < (row α i).c
    · rw [Step.next_sw _ hs] at e
      exact Or.inl (by rw [e]; exact h5)
    · rw [Step.next_not _ hs] at e
      rcases h.fin with h3 | h3
      · have h6 := h3.1
        rw [e] at h6
        change (row α i).σ = _ at h6
        rw [h4] at h6
        exact absurd h6 (sg_ne α q)
      · exact Or.inr ⟨h3.1, by rw [e]; exact h5⟩

section NormalDV
variable (hL : IsLen α Λ) (b z : ℝ) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
  (hD : DV α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) U G n D)
include hL hD

/-- **The normal derivative at the end edges of row q.**  If two edges of one orbit have the heights π ± πw, |w| = A_q, then the
difference of their exponents, both heights shifted by y, has at y = 0 a derivative of absolute value 2πT_q(x). -/
theorem DV.normal {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {p : ℝ} (hp : p ∈ U) {k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n) {w : ℝ}
    {m m' : ℤ} (hw : |w| = (row α q).A) (e : p + 2 * k * α = w + 2 * m) (e' : p + 2 * k' * α = -w + 2 * m') {x : ℝ} (hx : G p x) :
    ∃ e : ℝ, |e| = 2 * π * TE α b z q x ∧ HasDerivAt (fun y => D (p + y/π) k x - D (p + y/π) k' x) e 0 := by
  have hπ := Real.pi_pos
  have hμ := cylT_refl α Λ (rhoE Λ α b z) (tauE Λ α b z)
  obtain ⟨δ, F, F', hδ, cF, cF', dF, hF, hF'⟩ := edge_near hL (eqComp hL b z) h1 h2
  have hT : ∀ x, 2 * TE α b z q x = F' x := by
    have cT : Continuous fun x => 2 * TE α b z q x := continuous_const.mul (tot α b z q).fn.continuous
    exact fun x => congrFun ((cT.ae_eq_iff_eq volume cF').1 hF') x
  have hA1 : (row α q).A < 1 := by have := hL.A_le h1 h2; have := hL.pos; linarith
  have hn : ∀ {w' : ℝ} {m'' : ℤ}, |w'| = (row α q).A → nd (w' + 2 * m'') < 1 := fun {w' m''} h => by
    rw [nd_of (by rw [h]; exact hA1.le), h]; exact hA1
  have g1 : Good (p + 2 * k * α) x := good_of_nd (by rw [e]; exact hn hw) x
  have g2 : Good (p + 2 * k' * α) x := good_of_nd (by rw [e']; exact hn (by rw [abs_neg, hw])) x
  have hgood : ∀ a : ℝ, Good (p + a) x → ∀ᶠ y : ℝ in 𝓝 0, Good (p + y/π + a) x := fun a h => by
    have h4 : Continuous fun y : ℝ => Real.cosh x + Real.cos (π * (p + y/π + a)) := by fun_prop
    refine h4.continuousAt.eventually (lt_mem_nhds ?_)
    beta_reduce
    rw [zero_div, add_zero]; exact h
  have ht : Tendsto (fun y : ℝ => p + y/π) (𝓝 0) (𝓝 p) := by
    have h4 : Continuous fun y : ℝ => p + y/π := by fun_prop
    have h5 := h4.tendsto 0
    rwa [zero_div, add_zero] at h5
  -- the sign
  obtain ⟨σ, hσ, hs⟩ : ∃ σ : ℝ, |σ| = 1 ∧ ∀ y x : ℝ, LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * w + y) x -
      LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * w - y) x =
        σ * (LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * (row α q).A - y) x -
          LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * (row α q).A + y) x) := by
    rcases abs_choice w with h3 | h3
    · exact ⟨-1, by simp, fun y x => by rw [← hw, h3]; ring⟩
    · refine ⟨1, by simp, fun y x => ?_⟩
      rw [← LP_neg hμ (π * w + y), ← LP_neg hμ (π * w - y), ← hw, h3,
        show -(π * w + y) = π * -w - y by ring, show -(π * w - y) = π * -w + y by ring, one_mul]
  have hae : ∀ y, |y| < δ → p + y/π ∈ U → ∀ᵐ x : ℝ, D (p + y/π) k x - D (p + y/π) k' x = σ * π * F y x := fun y hy hU => by
    obtain ⟨c, hc⟩ := hD.ae _ hU
    filter_upwards [hc k hk, hc k' hk', hF y hy] with x a1 a2 a3
    have a4 : LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * (p + y/π + 2 * k * α)) x =
        LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * w + y) x := by
      rw [show π * (p + y/π + 2 * k * α) = π * w + y + m * (2*π) by
        have h4 : π * (p + y/π + 2 * k * α) = π * (p + 2 * k * α) + y := by field_simp; ring
        rw [h4, e]; ring, LP_per]
    have a5 : LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * (p + y/π + 2 * k' * α)) x =
        LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * w - y) x := by
      rw [← LP_neg hμ (π * w - y), show π * (p + y/π + 2 * k' * α) = -(π * w - y) + m' * (2*π) by
        have h4 : π * (p + y/π + 2 * k' * α) = π * (p + 2 * k' * α) + y := by field_simp; ring
        rw [h4, e']; ring, LP_per]
    rw [a1, a2, a4, a5, sub_sub_sub_cancel_right, hs, a3]; ring
  have hev : ∀ᶠ y : ℝ in 𝓝 0, D (p + y/π) k x - D (p + y/π) k' x = σ * π * F y x := by
    have hy : ∀ᶠ y : ℝ in 𝓝 0, |y| < δ := by
      have h4 := (continuous_abs (G := ℝ)).tendsto 0
      rw [abs_zero] at h4
      exact h4.eventually (gt_mem_nhds hδ)
    filter_upwards [hy, ht.eventually (hD.op.mem_nhds hp), ht.eventually (hD.near p x hx), hgood _ g1, hgood _ g2] with
      y a1 a2 a3 a4 a5
    have c1 := (hD.cont_x a2 hk a3 a4).sub (hD.cont_x a2 hk' a3 a5)
    have c2 : ContinuousAt (fun x => σ * π * F y x) x := (continuous_const.mul (cF y a1)).continuousAt
    have h4 := hae y a1 a2
    exact le_antisymm (le_at c1 c2 (h4.mono fun x h => h.le)) (le_at c2 c1 (h4.mono fun x h => h.ge))
  refine ⟨σ * π * F' x, ?_, ((dF x).const_mul (σ * π)).congr_of_eventuallyEq hev⟩
  have hTp := (eq_pos hL b z q h1 h2 x).1
  rw [← hT, abs_mul, abs_mul, hσ, abs_of_pos hπ, abs_of_pos (by linarith)]; ring

/-- The normal derivatives of the two differences at the tie of row r. -/
theorem DV.normal_tie {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hn : (row α r).u + 2 * (row α r).v ≤ n) (hU : offG α r ∈ U) {x : ℝ}
    (hx : G (offG α r) x) :
    (1 ≤ r → ∃ e : ℝ, |e| = 2 * π * TE α b z r x ∧ HasDerivAt (fun y => D (offG α r + y/π) ((row α r).u + (row α r).v) x -
      D (offG α r + y/π) (row α r).v x) e 0) ∧
    (((r+1:ℕ):ℕ∞) < Λ → ∃ s : ℕ, (s:ℕ∞) ≤ Λ ∧ ((row α s).u = (row α r).u + 2 * (row α r).v ∨
      Λ = s ∧ (row α s).v = (row α r).u + 2 * (row α r).v) ∧
        ∃ e : ℝ, |e| = 2 * π * TE α b z s x ∧ HasDerivAt (fun y => D (offG α r + y/π) ((row α r).u + 2 * (row α r).v) x -
          D (offG α r + y/π) 0 x) e 0) := by
  obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL h
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · exact DV.normal hL b z hD h1 (lt_of_succ h).le hU (by omega) (by omega) (w := -((row α r).σ * (row α r).A)) (m := n₂)
      (m' := n₁) (by rw [abs_neg, abs_offA hL h]) s2 (by rw [neg_neg]; exact s1) hx
  · obtain ⟨s, hs⟩ := run_exists hL (q := r+1) (by omega) h1
    have hl : (row α (r+1)).u + (row α (r+1)).v = (row α r).u + 2 * (row α r).v := by
      rcases Nat.eq_zero_or_pos r with rfl | h3
      · rfl
      · have e := row_next α h3
        by_cases hsw : (row α r).d < (row α r).c
        · rw [Step.next_sw _ hsw] at e; rw [e]; change (row α r).v + ((row α r).u + (row α r).v) = _; ring
        · rw [Step.next_not _ hsw] at e; rw [e]; change (row α r).u + (row α r).v + (row α r).v = _; ring
    refine ⟨s, hs.le, by rw [← hl]; exact run_len hs (by omega), ?_⟩
    exact DV.normal hL b z hD (by have := hs.lt; omega) hs.le hU hn (Nat.zero_le _) (w := -dG α r) (m := n₃) (m' := n₀)
      (by rw [abs_neg, abs_dG hL.le_half, hs.A_eq]) s3 (by rw [neg_neg, Nat.cast_zero, mul_zero, zero_mul, add_zero]; exact s0) hx

end NormalDV

end Tie

/-! ### The measure (1.6) at equilibrium -/

open Tie

/-- **Strict comparison of the edges for Δ < 1** (13b_precision.tex:90-188).  Let 0 < α ≤ 1/2, a = πα, let V be the potential of
the measure (1.6) at the solution of the TBA equations and 𝓛_θ(x) = log|sinh((x+iθ)/2)| - V(x+i(θ-a)) - V(x+i(θ+a)).  Suppose
that α is rational or z ≠ 0 (Λ is the number of rows of the table, infinite for irrational α).  Then V is continuous on
ℝ × ℝ/2πℤ, 𝓛_θ depends only on the distance of θ from π modulo 2π, and:

(i) Among finitely many successive edges θ, θ+2a, …, θ+2na every edge closest to π is strictly stronger than every edge farther
from π, for x ≠ 0, and also for x = 0 if the weaker edge does not have the height 0.

(ii) This difference has a positive lower bound, uniform for x in a compact set without 0 and all small shifts y of the heights.

(iii) At the tie of row r let t = t_u and g' = t + 2va (for r = 0 this is t = 0, g' = 2a), and c = c_{r+1}.  The difference B(x,y)
of the edges ±g' + y and ±t + y is at least 4πc cos(y/2c) P(x) for |y| < πc, also at y = 0.  Here P = s_c * H_r > 0, and P = s_α
for r = 0.

(iv) B has a positive lower bound, uniform for finitely many rows, x in a compact set and |y| ≤ y₀.

(v) The edge t + y of an ordinary row is strictly stronger than the edges between it and g' + y. -/
theorem tie_easyPlane (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) {V : Circ → ℝ → ℝ} (hV : V = VC (cylE α b z)) :
    (Continuous (fun q : Circ × ℝ => V q.1 q.2) ∧ ∀ θ θ' x : ℝ, dpi θ = dpi θ' → edgePl α V θ x = edgePl α V θ' x) ∧
    (∀ (θ : ℝ) (n k₀ k : ℕ), k₀ ≤ n → k ≤ n → (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) →
      dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) → ∀ x, x ≠ 0 ∨ dpi (θ + 2 * k * (π*α)) < π →
        edgePl α V (θ + 2 * k * (π*α)) x < edgePl α V (θ + 2 * k₀ * (π*α)) x) ∧
    (∀ (θ : ℝ) (n : ℕ) (K : Set ℝ), IsCompact K → (0:ℝ) ∉ K → ∃ ε, 0 < ε ∧ ∀ k₀ ≤ n, ∀ k ≤ n,
      (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) → dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) →
        ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ edgePl α V (θ + y + 2 * k₀ * (π*α)) x - edgePl α V (θ + y + 2 * k * (π*α)) x) ∧
    (∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ x y, |y| < π * (row α (r+1)).c → ¬ (r = 0 ∧ x = 0 ∧ y = 0) →
      0 < tieP α (hE Λ α b z) (r+1) x ∧
        4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α (hE Λ α b z) (r+1) x ≤ edgeB α V r x y) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ (N : ℕ) (y₀ : ℝ), (∀ r ≤ N, ((r+1:ℕ):ℕ∞) ≤ Λ → y₀ < π * (row α (r+1)).c) → ∃ ε, 0 < ε ∧
      ∀ r ≤ N, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ x ∈ K, ∀ y, |y| ≤ y₀ → ¬ (r = 0 ∧ x = 0 ∧ y = 0) → ε ≤ edgeB α V r x y) ∧
    (∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ k : ℕ, 0 < k → k < (row α r).v → ∀ x y, x ≠ 0 → |y| < π * (row α r).c →
      edgePl α V (tU α r + y + 2 * k * (π*α)) x < edgePl α V (tU α r + y) x) := by
  have hπ := Real.pi_pos
  have hc := potE_cont hL b z h
  have Q := compare_of (F := fun θ k x => edgePl α (VC (cylE α b z)) (θ + 2 * k * (π*α)) x) hL b z (fun n => dV_pot (α := α) hc n)
    (fun θ k x => by rw [edgePl_LP, cylE_eq hL, hgt_pk]) (fun _ _ _ _ _ _ _ => mem_univ _)
  have hB : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ x y, |y| < π * (row α (r+1)).c → ¬ (r = 0 ∧ x = 0 ∧ y = 0) →
      4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α (hE Λ α b z) (r+1) x ≤
        edgeB α (VC (cylE α b z)) r x y := fun r hr x y hy hx => by
    obtain ⟨m₂, m₃, e1, e2, e3⟩ := heights_tie hL hr rfl
    have h1 := Q.tie r hr _ rfl x y hy (mem_univ _) hx
    beta_reduce at h1
    rw [add_right_comm, e3, add_right_comm _ (2 * π * (m₃:ℝ)), edgePl_per, Nat.cast_zero, mul_zero, zero_mul, add_zero,
      add_right_comm _ y (2 * ((row α r).v : ℕ) * (π*α)), e1,
      add_right_comm _ y (2 * (((row α r).u + (row α r).v : ℕ) : ℝ) * (π*α)), e2,
      add_right_comm _ (2 * π * (m₂:ℝ)), edgePl_per, max_comm] at h1
    exact h1
  subst hV
  have hμ : (cylE α b z).map reflCyl = cylE α b z := by rw [cylE_eq hL]; exact cylT_refl α Λ _ _
  refine ⟨⟨by rw [cylE_eq hL]; exact hc, fun θ θ' x h1 => edgePl_dpi hμ h1 x⟩,
    fun θ n k₀ k h1 h2 h3 h4 x h5 => Q.closest θ n k₀ k (mem_univ _) h1 h2 h3 h4 x trivial h5,
    fun θ n K => Q.uniform θ n (mem_univ _) K, fun r hr x y hy hx => ⟨tieP_pos hL b z (by omega) hr x, hB r hr x y hy hx⟩, ?_, ?_⟩
  · intro K hK N y₀ hy₀
    obtain ⟨ε, e1, e2⟩ := tieM_uniform hL b z hK N (η₀ := y₀/π) (fun r hr hr' => by
      rw [div_lt_iff₀ hπ, mul_comm]; exact hy₀ r hr hr')
    refine ⟨ε, e1, fun r hr hr' x hx y hy h0 => ?_⟩
    have h1 := e2 r hr hr' x hx (y/π) (by rw [abs_div, abs_of_pos hπ]; exact div_le_div_of_nonneg_right hy hπ.le)
    rw [tieM_hgt hL hr'] at h1
    exact h1.trans (hB r hr' x y (hy.trans_lt (hy₀ r hr hr')) h0)
  · intro r h1 hr k hk hkv x y hx hy
    have h2 := Q.between r h1 hr k hk hkv x y hx hy
    beta_reduce at h2
    rwa [Nat.cast_zero, mul_zero, zero_mul, add_zero] at h2

/-- **Strict comparison of the edges for an irrational angle and every z** (13b_precision.tex:90-188).  Only differences of the
exponents are used.  Let 0 < α < 1/2 be irrational, a = πα, let V be the potential of the measure (1.6) at the solution of the TBA
equations, and let D(θ,k,x) be the difference 𝓛_{θ+2ka}(x) - 𝓛_θ(x) written with the differences 𝒟 of V (`edgeDiff`).

(i) For every θ and almost every x, D(θ,k,x) = 𝓛_{θ+2ka}(x) - 𝓛_θ(x) for all k, and `diffB` is the function B of `tie_easyPlane`.

(ii) D(θ,k,x), k ≤ n, is continuous in (θ,x) at x ≠ 0 if none of the heights θ, θ+2a, …, θ+2na is π modulo 2π, and at x = 0 if
moreover θ and θ+2ka are not 0 modulo 2π.

(iii)-(vii) For such heights the comparisons (i)-(v) of `tie_easyPlane` hold at every point.  In the lower bound for B(x,y) at
row r the values |y| = πd_{r+1} are excluded, for which one of the edges ±g' + y has the height π. -/
theorem tie_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {D : ℝ → ℕ → ℝ → ℝ}
    (hD : D = edgeDiff α (rhoE ⊤ α b z)) {V : Circ → ℝ → ℝ} (hV : V = VC (cylE α b z)) :
    ((∀ θ : ℝ, ∀ᵐ x : ℝ, ∀ k : ℕ, D θ k x = edgePl α V (θ + 2 * k * (π*α)) x - edgePl α V θ x) ∧
      ∀ (r : ℕ) (y : ℝ), ∀ᵐ x : ℝ, diffB α D r x y = edgeB α V r x y) ∧
    (∀ (θ : ℝ) (n : ℕ), (∀ j ≤ n, dpi (θ + 2 * j * (π*α)) ≠ 0) → ∀ k ≤ n, ∀ x,
      x ≠ 0 ∨ dpi θ < π ∧ dpi (θ + 2 * k * (π*α)) < π → ContinuousAt (fun q : ℝ × ℝ => D q.1 k q.2) (θ, x)) ∧
    (∀ (θ : ℝ) (n k₀ k : ℕ), (∀ j ≤ n, dpi (θ + 2 * j * (π*α)) ≠ 0) → k₀ ≤ n → k ≤ n →
      (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) → dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) →
        ∀ x, x ≠ 0 ∨ dpi θ < π ∧ dpi (θ + 2 * k * (π*α)) < π → D θ k x < D θ k₀ x) ∧
    (∀ (θ : ℝ) (n : ℕ), (∀ j ≤ n, dpi (θ + 2 * j * (π*α)) ≠ 0) → ∀ K : Set ℝ, IsCompact K → (0:ℝ) ∉ K →
      ∃ ε, 0 < ε ∧ ∀ k₀ ≤ n, ∀ k ≤ n, (∀ j ≤ n, dpi (θ + 2 * k₀ * (π*α)) ≤ dpi (θ + 2 * j * (π*α))) →
        dpi (θ + 2 * k₀ * (π*α)) < dpi (θ + 2 * k * (π*α)) → ∀ x ∈ K, ∀ y, |y| ≤ ε → ε ≤ D (θ + y) k₀ x - D (θ + y) k x) ∧
    (∀ (r : ℕ) (x y : ℝ), |y| < π * (row α (r+1)).c → |y| ≠ π * (row α (r+1)).d → ¬ (r = 0 ∧ x = 0 ∧ y = 0) →
      0 < tieP α (hE ⊤ α b z) (r+1) x ∧
        4 * π * (row α (r+1)).c * Real.cos (y / (2 * (row α (r+1)).c)) * tieP α (hE ⊤ α b z) (r+1) x ≤ diffB α D r x y) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ (N : ℕ) (y₀ : ℝ), (∀ r ≤ N, y₀ < π * (row α (r+1)).c) → ∃ ε, 0 < ε ∧
      ∀ r ≤ N, ∀ x ∈ K, ∀ y, |y| ≤ y₀ → |y| ≠ π * (row α (r+1)).d → ¬ (r = 0 ∧ x = 0 ∧ y = 0) → ε ≤ diffB α D r x y) ∧
    (∀ r : ℕ, 1 ≤ r → ∀ k : ℕ, 0 < k → k < (row α r).v → ∀ x y, x ≠ 0 → |y| < π * (row α r).c → D (tU α r + y) k x < 0) := by
  subst hD hV
  have hL := inf_of_irrational h0 h hi
  have Q := compare_irr hL b z
  refine ⟨⟨edgeDiff_ae hL b z, diffB_ae hL b z⟩, fun θ n h k hk x hx => edgeDiff_cont hL b z h hk hx,
    fun θ n k₀ k h h1 h2 h3 h4 x hx =>
      Q.closest θ n k₀ k (hgt_adm h) h1 h2 h3 h4 x (hgt_good0 (hx.imp_right And.left)) (hx.imp_right And.right),
    fun θ n h K => Q.uniform θ n (hgt_adm h) K,
    fun r x y hy hyd hx => ⟨tieP_pos hL b z (by omega) le_top x, diffB_ge hL b z r hy hyd hx⟩,
    fun K hK N y₀ hy₀ => diffB_uniform hL b z hK N hy₀, fun r h1 k hk hkv x y hx hy => ?_⟩
  have h2 := Q.between r h1 le_top k hk hkv x y hx hy
  rwa [edgeDiff_zero] at h2

/-- **The comparison within one row at every point.**  If α is rational or z ≠ 0, the edges at the distances πA_q ± y from π,
0 ≤ y ≤ πc_q, satisfy 𝓛_{π+πA_q-y}(x) - 𝓛_{π+πA_q+y}(x) ≥ 4πc_q sin(y/2c_q) P_q(x), for every row q including the last one. -/
theorem row_easyPlane (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) {q : ℕ} (h1 : 1 ≤ q) (h2 : (q:ℕ∞) ≤ Λ) {y : ℝ} (h0 : 0 ≤ y)
    (hy : y ≤ π * (row α q).c) {x : ℝ} (hx : x ≠ 0 ∨ π * (row α q).A + y < π) :
    edgePl α (VC (cylE α b z)) (π + (π * (row α q).A + y)) x +
      4 * π * (row α q).c * Real.sin (y / (2 * (row α q).c)) * tieP α (hE Λ α b z) q x ≤
        edgePl α (VC (cylE α b z)) (π + (π * (row α q).A - y)) x := by
  have hπ := Real.pi_pos
  have hc := potE_cont hL b z h
  have hA : 0 < (row α q).A := by
    have hI := (hL.adm h1 h2).inv q le_rfl
    exact hI.c_pos.trans_le hI.c_le
  have key : ∀ s : ℝ, x ≠ 0 ∨ |s| < π → ContinuousAt (LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) s) x := fun s hs => by
    have g : Good (s/π) x := by
      rcases hs with hs | hs
      · exact good_of_ne hs _
      · refine good_of_nd ((nd_le (s/π) 0).trans_lt ?_) x
        rw [Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hπ, div_lt_one hπ]; exact hs
    have h3 : ContinuousAt (fun x : ℝ => (s/π, x)) x := by fun_prop
    have h4 := ContinuousAt.comp (g := fun z' : ℝ × ℝ => LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * z'.1) z'.2)
      (f := fun x : ℝ => (s/π, x)) (LP_cont hc g) h3
    refine h4.congr (Eventually.of_forall fun x' => ?_)
    change LP α _ (π * (s/π)) x' = _
    rw [mul_div_cancel₀ _ hπ.ne']
  have hA' : 0 < π * (row α q).A := mul_pos hπ hA
  have hcA : π * (row α q).c ≤ π * (row α q).A := mul_le_mul_of_nonneg_left ((hL.adm h1 h2).inv q le_rfl).c_le hπ.le
  have c1 := key (π * (row α q).A + y) (hx.imp_right fun h => by rwa [abs_of_nonneg (by linarith)])
  have c2 := key (π * (row α q).A - y) (hx.imp_right fun h => by rw [abs_of_nonneg (by linarith)]; linarith)
  have c3 : Continuous fun x => 4 * π * (row α q).c * Real.sin (y / (2 * (row α q).c)) *
      tieP α (Plane.holes Λ (TE α b z) (rhoE Λ α b z) (tauE Λ α b z)) q x :=
    continuous_const.mul (tieP_cont hL (eqComp hL b z) h1 h2)
  have h5 := le_at (c1.add c3.continuousAt) c2 (edge_ge hL (eqComp hL b z) h1 h2 h0 hy)
  rw [edgePl_LP, edgePl_LP, cylE_eq hL, add_sub_cancel_left, add_sub_cancel_left]
  exact h5

/-- **The normal derivatives at a tie** (13b_precision.tex:135-146).  Let α be rational or z ≠ 0, let V be the potential of the
measure (1.6) at the solution of the TBA equations, t = t_u for row r and g' = t + 2va.  At y = 0 the difference of the exponents
of the edges t + y and -t + y has a derivative of absolute value 2πT_U(x), where T_U is the total density of row r ≥ 1 (for r = 0
these edges coincide).  The difference for the edges g' + y and -g' + y has a derivative of absolute value 2πT_Z(x), where T_Z is
the total density of the string of length u + 2v.  If r+1 is the terminal row, these two edges coincide. -/
theorem tie_normal (hL : IsLen α Λ) (b z : ℝ) (h : Λ ≠ ⊤ ∨ z ≠ 0) {V : Circ → ℝ → ℝ} (hV : V = VC (cylE α b z)) {r : ℕ}
    (hr : ((r+1:ℕ):ℕ∞) ≤ Λ) {g : ℝ} (hg : g = tU α r + 2 * (row α r).v * (π*α)) (x : ℝ) :
    (1 ≤ r → ∃ e : ℝ, |e| = 2 * π * TE α b z r x ∧
      HasDerivAt (fun y => edgePl α V (tU α r + y) x - edgePl α V (-tU α r + y) x) e 0) ∧
    (((r+1:ℕ):ℕ∞) < Λ → ∃ s : ℕ, (s:ℕ∞) ≤ Λ ∧ ((row α s).u = (row α r).u + 2 * (row α r).v ∨
      Λ = s ∧ (row α s).v = (row α r).u + 2 * (row α r).v) ∧
        ∃ e : ℝ, |e| = 2 * π * TE α b z s x ∧ HasDerivAt (fun y => edgePl α V (g + y) x - edgePl α V (-g + y) x) e 0) ∧
    (((r+1:ℕ):ℕ∞) = Λ → ∀ y, edgePl α V (g + y) x = edgePl α V (-g + y) x) := by
  have hπ := Real.pi_pos
  have hc := potE_cont hL b z h
  obtain ⟨m₂, m₃, e1, e2, e3⟩ := heights_tie hL hr hg
  obtain ⟨a1, a2⟩ := DV.normal_tie hL b z (dV_pot (α := α) hc ((row α r).u + 2 * (row α r).v)) hr le_rfl (mem_univ _)
    (x := x) trivial
  have key : ∀ (k : ℕ) (y : ℝ), LP α (cylT α Λ (rhoE Λ α b z) (tauE Λ α b z)) (π * (offG α r + y/π + 2 * k * α)) x =
      edgePl α (VC (cylE α b z)) (-g + 2 * k * (π*α) + y) x := fun k y => by
    rw [edgePl_LP, cylE_eq hL, ← hgt_g, hgt_pk, ← hg, add_right_comm]
  subst hV
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 y => ?_⟩
  · obtain ⟨e, b1, b2⟩ := a1 h1
    refine ⟨e, b1, b2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)⟩
    beta_reduce
    rw [key, key, e2, e1, add_right_comm _ (2 * π * (m₂:ℝ)), edgePl_per]
  · obtain ⟨s, b0, b1, e, b2, b3⟩ := a2 h1
    refine ⟨s, b0, b1, e, b2, b3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)⟩
    beta_reduce
    rw [key, key, e3, add_right_comm _ (2 * π * (m₃:ℝ)), edgePl_per, Nat.cast_zero, mul_zero, zero_mul, add_zero]
  · have hd : (row α (r+1)).d = 0 := (hL.last (r+1) h1.symm).2
    have hG : dG α r = 0 := by rw [← abs_eq_zero, abs_dG hL.le_half, hd]
    obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL hr
    rw [hG, zero_add] at s0
    rw [hG, neg_zero, zero_add] at s3
    have h2 := key ((row α r).u + 2 * (row α r).v) y
    have h3 := key 0 y
    rw [e3, add_right_comm _ (2 * π * (m₃:ℝ)), edgePl_per] at h2
    rw [Nat.cast_zero, mul_zero, zero_mul, add_zero, zero_mul, add_zero] at h3
    rw [← h2, ← h3, show π * (offG α r + y/π + 2 * ((row α r).u + 2 * (row α r).v : ℕ) * α) = π * (offG α r + y/π) +
      ((n₃ - n₀ : ℤ) : ℝ) * (2*π) by push_cast at s3 ⊢; linear_combination π * s3 - π * s0, LP_per]

/-- **The normal derivatives at a tie for an irrational angle and every z** (13b_precision.tex:135-146).  The same statement for
the differences D(θ,k,x) of 𝓛 of `tie_irrational`: the edges -t + y, t + y and g' + y are reached from -g' + y after v, u + v and
u + 2v steps. -/
theorem tie_normal_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {D : ℝ → ℕ → ℝ → ℝ}
    (hD : D = edgeDiff α (rhoE ⊤ α b z)) (r : ℕ) {g : ℝ} (hg : g = tU α r + 2 * (row α r).v * (π*α)) (x : ℝ) :
    (1 ≤ r → ∃ e : ℝ, |e| = 2 * π * TE α b z r x ∧
      HasDerivAt (fun y => D (-g + y) ((row α r).u + (row α r).v) x - D (-g + y) (row α r).v x) e 0) ∧
    ∃ s : ℕ, (row α s).u = (row α r).u + 2 * (row α r).v ∧
      ∃ e : ℝ, |e| = 2 * π * TE α b z s x ∧ HasDerivAt (fun y => D (-g + y) ((row α r).u + 2 * (row α r).v) x) e 0 := by
  have hL := inf_of_irrational h0 h hi
  have hc := hL.c_pos (j := r+1) (by omega) le_top
  have hd := hL.d_pos (r+1) (by omega) (ENat.natCast_lt_top _)
  have hU : offG α r ∈ Off α ((row α r).u + 2 * (row α r).v) := by
    have h1 := off_tie hL (r := r) le_top (η := 0) (by rw [abs_zero]; exact hc) (by rw [abs_zero]; exact hd.ne)
    rwa [add_zero] at h1
  have hG : Good (offG α r) x := by
    obtain ⟨n₀, n₁, n₂, n₃, s0, s1, s2, s3⟩ := steps_tie hL (r := r) le_top
    have h1 := abs_dG h r
    have h2 := hL.A_le (j := r+1) (by omega) le_top
    have h3 : (row α (r+1)).d < 1 := by unfold Step.d; linarith
    refine good_of_nd ?_ x
    rw [s0, nd_of (by rw [h1]; exact h3.le), h1]; exact h3
  obtain ⟨a1, a2⟩ := DV.normal_tie hL b z (dV_irr hL b z ((row α r).u + 2 * (row α r).v)) le_top le_rfl hU hG
  have key : ∀ (k : ℕ) (y : ℝ), edgeDiff α (rhoE ⊤ α b z) (-g + y) k x = LD α (rhoE ⊤ α b z) (offG α r + y/π) k x := fun k y => by
    rw [edgeDiff_eq, hg, hgt_g]
  subst hD
  refine ⟨fun h1 => ?_, ?_⟩
  · obtain ⟨e, b1, b2⟩ := a1 h1
    refine ⟨e, b1, b2.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)⟩
    beta_reduce
    rw [key, key]
  · obtain ⟨s, -, b1, e, b2, b3⟩ := a2 (ENat.natCast_lt_top _)
    refine ⟨s, b1.resolve_right fun h1 => ENat.natCast_ne_top s h1.1.symm, e, b2,
      b3.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)⟩
    beta_reduce
    rw [← key, ← key, edgeDiff_zero, sub_zero]

#print axioms Tie.edge_run
#print axioms Tie.edge_last
#print axioms Tie.closest_ae
#print axioms Tie.tie_ae
#print axioms tie_easyPlane
#print axioms tie_irrational
#print axioms row_easyPlane
#print axioms tie_normal
#print axioms tie_normal_irrational
end XXZ.AnnalsGibbs.TBA.Ang
end
