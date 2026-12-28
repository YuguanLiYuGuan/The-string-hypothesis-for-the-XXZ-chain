import AnnalsGibbs.ClaudeTBADens
import AnnalsGibbs.ClaudeTBAPlaneOp
import AnnalsGibbs.ClaudeTBATable
import Mathlib.Data.ENat.Basic

/-!
The equations (planeK)–(planeNL) for the table of an anisotropy α, and their solution.

The definitions follow the text: ε_j = σ_j σ_{j-1}, δ_j = 1 if 0 < d_j < c_j, the kernels s_c and
𝒟_{c,d}, the matrix 𝒦 with absent terms omitted, 𝒦ᵀ = Σ 𝒦 Σ, and the ordinary and terminal
relations between h and l.  The number J of rows may be infinite.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Definitions of the text -/

/-- (k * f)(x). -/
def conv (k f : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y, k (x - y) * f y

/-- (𝒦 h)_j = ε_j s_{c_j} * h_{j-1} + s_{c_{j+1}} * h_{j+1} + δ_j 𝒟_{c_j,d_j} * h_j,
omitting absent terms. -/
def KP (α : ℝ) (J : ℕ∞) (h : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (h (j-1)) x else 0) +
  (if (j:ℕ∞) < J then conv (sP (row α (j+1)).c) (h (j+1)) x else 0) +
  (if (row α j).sw then conv (dP (row α j).c (row α j).d) (h j) x else 0)

/-- 𝒦ᵀ = Σ 𝒦 Σ. -/
def KPt (α : ℝ) (J : ℕ∞) (H : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  (row α j).σ * KP α J (fun i y => (row α i).σ * H i y) j x

/-- h_j as a function of l_j: log(1 + e^l) in ordinary rows and
log(1 + 2 cosh(γ) e^l + e^{2l}), γ = (u+v) z/2, in the terminal row d_j = 0. -/
def hP (α z : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if (row α j).d = 0 then
    Real.log (1 + 2 * Real.cosh ((row α j).gam z) * Real.exp t + Real.exp (2*t))
  else Real.log (1 + Real.exp t)

/-- The terminal fillings θ̄_± = (1 + e^{± l - γ})⁻¹. -/
def thp (α z : ℝ) (j : ℕ) (t : ℝ) : ℝ := (1 + Real.exp (t - (row α j).gam z))⁻¹
def thm (α z : ℝ) (j : ℕ) (t : ℝ) : ℝ := (1 + Real.exp (-t - (row α j).gam z))⁻¹

/-- q_j: e^l/(1+e^l) in ordinary rows and 1 - θ̄₊ + θ̄₋ in the terminal row. -/
def qP (α z : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  if (row α j).d = 0 then 1 - thp α z j t + thm α z j t else Real.exp t / (1 + Real.exp t)

/-- The constant solution l⁰ of (plane0). -/
def lP0 (α z : ℝ) (j : ℕ) : ℝ :=
  if (row α j).d = 0 then (row α j).refE z else (row α j).refL z

/-- The equations (planeNL): l = 4π b sin(πα) s_α e₁ + 𝒦 h, T = s_α e₁ + 𝒦ᵀ H, H = q T. -/
structure PlaneSol (α : ℝ) (J : ℕ∞) (b z : ℝ) (l T H : ℕ → ℝ → ℝ) : Prop where
  nl : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → ∀ x, l j x =
    (if j = 1 then 4 * π * b * Real.sin (π * α) * sP α x else 0) +
      KP α J (fun i y => hP α z i (l i y)) j x
  lin : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → ∀ x, T j x =
    (if j = 1 then sP α x else 0) + KPt α J H j x
  hole : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ J → ∀ x, H j x = qP α z j (l j x) * T j x

/-! ### The relation between h and l around the constant solution -/

/-- β_j(z) with e^{h⁰} β e^w the term linear in e^l. -/
def wt₁ (α : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  if (row α j).d = 0 then
    2 * Real.cosh ((row α j).gam z) * chi z (row α j).u * chi z (row α j).v /
      chi z ((row α j).u + (row α j).v) ^ 2
  else chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v) /
    chi z ((row α j).u + (row α j).v) ^ 2

/-- γ_j(z), zero in ordinary rows. -/
def wt₂ (α : ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  if (row α j).d = 0 then chi z (row α j).u ^ 2 / chi z ((row α j).u + (row α j).v) ^ 2 else 0

theorem chi_nonneg (z : ℝ) (D : ℕ) : 0 ≤ chi z D := (Nat.cast_nonneg D).trans (le_chi z D)

theorem row_chi_s (α z : ℝ) (j : ℕ) : 0 < chi z ((row α j).u + (row α j).v) :=
  Step.chi_s_pos z (v_pos α j)

theorem wt_sum (α : ℝ) (j : ℕ) (z : ℝ) : 1 - wt₁ α j z - wt₂ α j z =
    chi z (row α j).v ^ 2 / chi z ((row α j).u + (row α j).v) ^ 2 := by
  have h := row_chi_s α z j
  unfold wt₁ wt₂
  split_ifs with hd
  · have h1 := chi_terminal z (row α j).u (row α j).v
    unfold Step.gam
    field_simp
    linear_combination -h1
  · have h1 := chi_sq_sub z (row α j).u (row α j).v
    field_simp
    linear_combination h1

theorem wt_wt (α : ℝ) (j : ℕ) (z : ℝ) : Wt (wt₁ α j z) (wt₂ α j z) := by
  have h := row_chi_s α z j
  refine ⟨?_, ?_, ?_⟩
  · unfold wt₁
    have h1 := chi_nonneg z (row α j).u
    have h2 := chi_nonneg z (row α j).v
    have h3 := chi_nonneg z ((row α j).u + 2 * (row α j).v)
    have h4 := (Real.cosh_pos ((row α j).gam z)).le
    split_ifs <;> positivity
  · unfold wt₂; split_ifs <;> positivity
  · have h1 := wt_sum α j z
    have h2 := Step.chi_v_pos z (v_pos α j)
    have h3 : 0 < chi z (row α j).v ^ 2 / chi z ((row α j).u + (row α j).v) ^ 2 := by positivity
    linarith

theorem wt₁_contDiff (α : ℝ) (j : ℕ) : ContDiff ℝ ω (wt₁ α j) := by
  have hs : ContDiff ℝ ω fun z => chi z ((row α j).u + (row α j).v) ^ 2 := (chi_contDiff _).pow 2
  have h0 : ∀ z, chi z ((row α j).u + (row α j).v) ^ 2 ≠ 0 := fun z =>
    (pow_pos (row_chi_s α z j) 2).ne'
  by_cases hd : (row α j).d = 0
  · have e : wt₁ α j = fun z => 2 * Real.cosh ((row α j).gam z) * chi z (row α j).u *
        chi z (row α j).v / chi z ((row α j).u + (row α j).v) ^ 2 := by
      funext z; exact ite_eq_left hd
    rw [e]
    have hg : ContDiff ℝ ω fun z => 2 * Real.cosh ((row α j).gam z) :=
      contDiff_const.mul (Real.contDiff_cosh.comp ((contDiff_const.mul contDiff_id).div_const 2))
    exact ((hg.mul (chi_contDiff _)).mul (chi_contDiff _)).div hs h0
  · have e : wt₁ α j = fun z => chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v) /
        chi z ((row α j).u + (row α j).v) ^ 2 := by
      funext z; exact ite_eq_right hd
    rw [e]
    exact ((chi_contDiff _).mul (chi_contDiff _)).div hs h0

theorem wt₂_contDiff (α : ℝ) (j : ℕ) : ContDiff ℝ ω (wt₂ α j) := by
  by_cases hd : (row α j).d = 0
  · have e : wt₂ α j = fun z => chi z (row α j).u ^ 2 /
        chi z ((row α j).u + (row α j).v) ^ 2 := by
      funext z; exact ite_eq_left hd
    rw [e]
    exact ((chi_contDiff _).pow 2).div ((chi_contDiff _).pow 2) fun z =>
      (pow_pos (row_chi_s α z j) 2).ne'
  · have e : wt₂ α j = fun _ => 0 := by funext z; exact ite_eq_right hd
    rw [e]; exact contDiff_const

/-- e^h as a function of l = l⁰ + t. -/
theorem exp_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    (if (row α j).d = 0 then 1 + 2 * Real.cosh ((row α j).gam z) * Real.exp (lP0 α z j + t) +
        Real.exp (2 * (lP0 α z j + t)) else 1 + Real.exp (lP0 α z j + t)) =
      Real.exp ((row α j).refH z) * den (wt₁ α j z) (wt₂ α j z) t := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have h1 := Step.chi_v_pos z hv
  have h2 := Step.chi_s_pos z (r := row α j) hv
  have h3 := chi_pos z hu
  have h5 : den (wt₁ α j z) (wt₂ α j z) t = chi z (row α j).v ^ 2 /
      chi z ((row α j).u + (row α j).v) ^ 2 + wt₁ α j z * Real.exp t +
        wt₂ α j z * Real.exp (2*t) := by
    rw [← wt_sum]; rfl
  rw [h5, Step.exp_refH z hv]
  unfold lP0 wt₁ wt₂
  split_ifs with hd
  · have h6 : Real.exp (2 * ((row α j).refE z + t)) =
        Real.exp ((row α j).refE z) ^ 2 * Real.exp (2*t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    rw [h6, Real.exp_add, Step.exp_refE z hu hv]
    field_simp
  · have h7 := Step.one_add_exp_refL z hu hv
    have h8 := chi_sq_sub z (row α j).u (row α j).v
    have h9 : Real.exp ((row α j).refL z) =
        chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v) / chi z (row α j).v ^ 2 := by
      rw [← h8]
      have : Real.exp ((row α j).refL z) = (chi z ((row α j).u + (row α j).v) /
        chi z (row α j).v) ^ 2 - 1 := by linarith
      rw [this]; field_simp
    rw [Real.exp_add, h9]
    field_simp
    ring

/-- h(l⁰ + t) = h⁰ + φ(t). -/
theorem hP_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    hP α z j (lP0 α z j + t) = (row α j).refH z + phi (wt₁ α j z) (wt₂ α j z) t := by
  have h := exp_shift α z hj t
  have h1 : hP α z j (lP0 α z j + t) = Real.log (if (row α j).d = 0 then
      1 + 2 * Real.cosh ((row α j).gam z) * Real.exp (lP0 α z j + t) +
        Real.exp (2 * (lP0 α z j + t)) else 1 + Real.exp (lP0 α z j + t)) := by
    unfold hP; split_ifs <;> rfl
  rw [h1, h, Real.log_mul (Real.exp_pos _).ne' (den_pos (wt_wt α j z) t).ne', Real.log_exp]
  rfl

/-- q = 1 - θ̄₊ + θ̄₋ is the derivative of the terminal h. -/
theorem terminal_filling (g t : ℝ) :
    1 - (1 + Real.exp (t - g))⁻¹ + (1 + Real.exp (-t - g))⁻¹ =
      (2 * Real.cosh g * Real.exp t + 2 * Real.exp (2*t)) /
        (1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t)) := by
  have h1 : Real.exp (t - g) = Real.exp t / Real.exp g := Real.exp_sub t g
  have h2 : Real.exp (-t - g) = 1 / (Real.exp t * Real.exp g) := by
    rw [show -t - g = -(t + g) by ring, Real.exp_neg, Real.exp_add, one_div]
  have h3 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : 2 * Real.cosh g = Real.exp g + 1 / Real.exp g := by
    rw [Real.cosh_eq, Real.exp_neg]; ring
  have hx := Real.exp_pos t
  have hy := Real.exp_pos g
  rw [h1, h2, h3, h4]
  generalize Real.exp t = x at hx ⊢
  generalize Real.exp g = y at hy ⊢
  have e1 : 1 + (y + 1 / y) * x + x ^ 2 = (x + y) * (x * y + 1) / y := by field_simp; ring
  have e2 : (1 + x / y)⁻¹ = y / (x + y) := by field_simp; ring
  have e3 : (1 + 1 / (x * y))⁻¹ = x * y / (x * y + 1) := by field_simp
  rw [e1, e2, e3]
  have : 0 < x + y := by positivity
  have : 0 < x * y + 1 := by positivity
  field_simp
  ring

/-- q(l⁰ + t) = φ′(t). -/
theorem qP_shift (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    qP α z j (lP0 α z j + t) = fl (wt₁ α j z) (wt₂ α j z) t := by
  have h := exp_shift α z hj t
  have hE := Real.exp_pos ((row α j).refH z)
  have hD := den_pos (wt_wt α j z) t
  have hv := v_pos α j
  have hu := u_pos α j hj
  have h1 := Step.chi_v_pos z hv
  have h2 := Step.chi_s_pos z (r := row α j) hv
  have h3 := chi_pos z hu
  have hH := Step.exp_refH z hv
  by_cases hd : (row α j).d = 0
  · rw [ite_eq_left hd] at h
    unfold qP thp thm
    rw [ite_eq_left hd, terminal_filling, h, fl]
    have e1 : lP0 α z j = (row α j).refE z := ite_eq_left hd
    have h6 : Real.exp (2 * ((row α j).refE z + t)) =
        Real.exp ((row α j).refE z) ^ 2 * Real.exp (2*t) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
    have e2 : 2 * Real.cosh ((row α j).gam z) * Real.exp (lP0 α z j + t) +
        2 * Real.exp (2 * (lP0 α z j + t)) = Real.exp ((row α j).refH z) *
          (wt₁ α j z * Real.exp t + 2 * wt₂ α j z * Real.exp (2*t)) := by
      rw [e1, h6, Real.exp_add, Step.exp_refE z hu hv, hH, wt₁, wt₂, ite_eq_left hd, ite_eq_left hd]
      field_simp
    rw [e2, mul_div_mul_left _ _ hE.ne']
  · rw [ite_eq_right hd] at h
    unfold qP
    rw [ite_eq_right hd, h, fl]
    have h5 : wt₂ α j z = 0 := ite_eq_right hd
    have h6 : den (wt₁ α j z) (wt₂ α j z) t = 1 - wt₁ α j z + wt₁ α j z * Real.exp t := by
      rw [h5]; unfold den; ring
    have h7 : (1 - wt₁ α j z) * Real.exp ((row α j).refH z) = 1 := by
      have h8 := wt_sum α j z
      rw [h5, sub_zero] at h8
      rw [h8, hH]; field_simp
    have e2 : Real.exp (lP0 α z j + t) = Real.exp ((row α j).refH z) *
        (wt₁ α j z * Real.exp t + 2 * wt₂ α j z * Real.exp (2*t)) := by
      rw [h6] at h
      rw [h5]
      linear_combination h + h7
    rw [e2, mul_div_mul_left _ _ hE.ne']

#print axioms hP_shift
#print axioms qP_shift
end XXZ.AnnalsGibbs.TBA.Plane
end
