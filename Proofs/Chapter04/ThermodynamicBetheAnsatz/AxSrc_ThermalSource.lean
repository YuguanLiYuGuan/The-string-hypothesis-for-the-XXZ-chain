import AnnalsGibbs.ClaudeTBAProp43

/-!
The source terms of Section 4.2 (07_thermal.tex) for Δ ≥ 1, without the transfer matrices:
the multiplicities of the factors removed from the reduced eigenvalues, the source identity
(4.13), the elimination (4.12), and the kernels X_n of (4.14) with their second differences
(5.13).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA

/-! ### Multiplicities -/

section Mult
variable {F : Type*} [Field F]

/-- P_l = (X^l - X^{-l})/(X - X^{-1}), for l ≥ 0. -/
def Pl (X : F) (l : ℕ) : F := (X ^ l - X⁻¹ ^ l) / (X - X⁻¹)

theorem Pl_zero (X : F) : Pl X 0 = 0 := by simp [Pl]

theorem Pl_one {X : F} (h : X - X⁻¹ ≠ 0) : Pl X 1 = 1 := by
  unfold Pl; rw [pow_one, pow_one, div_self h]

/-- P_l is the Laurent polynomial X^{l-1} + X^{l-3} + ... + X^{1-l}. -/
theorem Pl_sum {X : F} (h : X - X⁻¹ ≠ 0) (l : ℕ) :
    Pl X l = ∑ i ∈ Finset.range l, X ^ i * X⁻¹ ^ (l - 1 - i) := by
  unfold Pl
  rw [div_eq_iff h, (Commute.all X X⁻¹).geom_sum₂_mul]

theorem Pl_mul {X : F} (h : X - X⁻¹ ≠ 0) (l : ℕ) : Pl X l * (X - X⁻¹) = X ^ l - X⁻¹ ^ l := by
  unfold Pl; rw [div_mul_cancel₀ _ h]

/-- The multiplicities in R_j on one leg, D = j + 1 and d = k + 1.  The truncated subtraction
gives P^+. -/
theorem mult_R {X : F} (h0 : X ≠ 0) (h : X - X⁻¹ ≠ 0) (j k : ℕ) :
    (X + X⁻¹) * Pl X (k + 1 - (j + 1)) - (X ^ (j+1) + X⁻¹ ^ (j+1)) * Pl X k =
      -((X ^ (max j k + 1) + X⁻¹ ^ (max j k + 1)) * Pl X (min j k)) := by
  refine mul_right_cancel₀ h ?_
  rcases le_total k j with hk | hk
  · rw [show k + 1 - (j + 1) = 0 by omega, max_eq_left hk, min_eq_right hk, Pl_zero]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + m := ⟨k - j, by omega⟩
    rw [show j + m + 1 - (j + 1) = m by omega, max_eq_right hk, min_eq_left hk]
    have e1 := Pl_mul h m
    have e2 := Pl_mul h (j + m)
    have e3 := Pl_mul h j
    calc _ = (X + X⁻¹) * (Pl X m * (X - X⁻¹)) -
          (X ^ (j+1) + X⁻¹ ^ (j+1)) * (Pl X (j+m) * (X - X⁻¹)) := by ring
      _ = -((X ^ (j+m+1) + X⁻¹ ^ (j+m+1)) * (Pl X j * (X - X⁻¹))) := by
        rw [e1, e2, e3]
        have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ h0
        generalize X⁻¹ = Y at hx ⊢
        have e : ∀ n : ℕ, X ^ n * Y ^ n = 1 := fun n => by rw [← mul_pow, hx, one_pow]
        have h2 := e j
        simp only [pow_add, pow_one]
        generalize X ^ j = p at h2 ⊢
        generalize Y ^ j = p' at h2 ⊢
        generalize X ^ m = r
        generalize Y ^ m = r'
        linear_combination (-(X * r) + Y * r' + X * r' - Y * r) * h2
      _ = _ := by ring

/-- In B_j the first term is replaced by P^+_{d-D+1} + P^+_{d-D-1}, which adds one at j = k. -/
theorem mult_B {X : F} (h0 : X ≠ 0) (h : X - X⁻¹ ≠ 0) (j k : ℕ) :
    Pl X (k + 2 - (j + 1)) + Pl X (k - (j + 1)) =
      (X + X⁻¹) * Pl X (k + 1 - (j + 1)) + if j = k then 1 else 0 := by
  rcases lt_trichotomy k j with hk | rfl | hk
  · rw [show k + 2 - (j+1) = 0 by omega, show k - (j+1) = 0 by omega,
      show k + 1 - (j+1) = 0 by omega, ite_eq_right (by omega), Pl_zero]; ring
  · rw [show k + 2 - (k+1) = 1 by omega, show k - (k+1) = 0 by omega,
      show k + 1 - (k+1) = 0 by omega, ite_eq_left rfl, Pl_zero, Pl_one h]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, k = j + (m + 1) := ⟨k - j - 1, by omega⟩
    rw [show j + (m+1) + 2 - (j+1) = m + 2 by omega, show j + (m+1) - (j+1) = m by omega,
      show j + (m+1) + 1 - (j+1) = m + 1 by omega, ite_eq_right (by omega), add_zero]
    refine mul_right_cancel₀ h ?_
    rw [add_mul, mul_assoc, Pl_mul h, Pl_mul h, Pl_mul h]
    have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ h0
    generalize X⁻¹ = Y at hx ⊢
    simp only [pow_add, pow_one]
    linear_combination (-(X ^ m) + Y ^ m) * hx

/-- Differentiation on the two legs multiplies by (X - X^{-1})/2 and leaves the endpoints. -/
theorem legs {X : F} (h0 : X ≠ 0) (h : X - X⁻¹ ≠ 0) (j k : ℕ) :
    -((X ^ (max j k + 1) + X⁻¹ ^ (max j k + 1)) * Pl X (min j k)) * ((X - X⁻¹) / 2) =
      -((X ^ (j + k + 1) - X⁻¹ ^ (j + k + 1)) -
        (X ^ (max j k - min j k + 1) - X⁻¹ ^ (max j k - min j k + 1))) / 2 := by
  have e : j + k + 1 = max j k + 1 + min j k := by omega
  have e' : max j k + 1 = (max j k - min j k + 1) + min j k := by omega
  rw [e, e']
  obtain ⟨p, hp⟩ : ∃ p, p = max j k - min j k + 1 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = min j k := ⟨_, rfl⟩
  rw [← hp, ← hn]
  have e3 := Pl_mul h n
  calc _ = -((X ^ (p+n) + X⁻¹ ^ (p+n)) * (Pl X n * (X - X⁻¹))) / 2 := by ring
    _ = _ := by
      rw [e3]
      have hx : X * X⁻¹ = 1 := mul_inv_cancel₀ h0
      generalize X⁻¹ = Y at hx ⊢
      have h2 : X ^ n * Y ^ n = 1 := by rw [← mul_pow, hx, one_pow]
      simp only [pow_add]
      generalize X ^ n = u at h2 ⊢
      generalize Y ^ n = u' at h2 ⊢
      generalize X ^ p = v
      generalize Y ^ p = v'
      congr 1
      linear_combination (v - v') * h2

end Mult

/-! ### The source identity (4.13) -/

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Model
variable (M : Model X μ)

/-- r_j = a_{j+k+1} - a_{|j-k|+1} for the pair of dimension k + 1. -/
def srcR (k j : ℕ) (x : X) : ℝ := M.a (j + k + 1) x - M.a (max j k - min j k + 1) x

/-- b'_j = r_j - 1_{j=k} a_1. -/
def srcB (k j : ℕ) (x : X) : ℝ := M.srcR k j x - if j = k then M.a 1 x else 0

theorem srcR_zero (k : ℕ) (x : X) : M.srcR k 0 x = 0 := by
  unfold srcR
  rw [show 0 + k + 1 = k + 1 by omega, show max 0 k - min 0 k + 1 = k + 1 by omega, sub_self]

theorem srcR_bm (k j : ℕ) : BM (M.srcR k j) := (M.a_bm _).sub (M.a_bm _)

/-- (4.13): b' - K r = -2 e_k s, at every rapidity. -/
theorem massiver {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (x : X) :
    M.srcB k (n+1) x - (M.S.cv (M.srcR k n) x + M.S.cv (M.srcR k (n+2)) x) =
      if n + 1 = k then -(2 * M.S.s x) else 0 := by
  obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  have hc : ∀ i, M.S.cv (M.srcR (k+1) i) x = M.S.cv (M.a (i + (k+1) + 1)) x -
      M.S.cv (M.a (max i (k+1) - min i (k+1) + 1)) x := fun i => M.S.cv_sub (M.a_bm _) (M.a_bm _) x
  have h1 := M.step (n + k + 1) x
  rw [hc, hc]
  unfold srcB srcR
  rw [show n + 1 + (k+1) + 1 = n + k + 1 + 2 by omega, show n + (k+1) + 1 = n + k + 1 + 1 by omega,
    show n + 2 + (k+1) + 1 = n + k + 1 + 3 by omega]
  rcases lt_trichotomy n k with h | rfl | h
  · obtain ⟨m, rfl⟩ : ∃ m, k = n + (m + 1) := ⟨k - n - 1, by omega⟩
    have h2 := M.step m x
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show max (n+1) (n+(m+1)+1) - min (n+1) (n+(m+1)+1) + 1 = m + 2 by omega,
      show max n (n+(m+1)+1) - min n (n+(m+1)+1) + 1 = m + 3 by omega,
      show max (n+2) (n+(m+1)+1) - min (n+2) (n+(m+1)+1) + 1 = m + 1 by omega]
    linarith
  · have h2 := M.first x
    rw [ite_eq_left rfl, ite_eq_left rfl, show max (n+1) (n+1) - min (n+1) (n+1) + 1 = 1 by omega,
      show max n (n+1) - min n (n+1) + 1 = 2 by omega,
      show max (n+2) (n+1) - min (n+2) (n+1) + 1 = 2 by omega]
    linarith
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + (m + 1) := ⟨n - k - 1, by omega⟩
    have h2 := M.step m x
    rw [ite_eq_right (by omega), ite_eq_right (by omega),
      show max (k+(m+1)+1) (k+1) - min (k+(m+1)+1) (k+1) + 1 = m + 2 by omega,
      show max (k+(m+1)) (k+1) - min (k+(m+1)) (k+1) + 1 = m + 1 by omega,
      show max (k+(m+1)+2) (k+1) - min (k+(m+1)+2) (k+1) + 1 = m + 3 by omega]
    linarith

/-- (4.13) with the operator K of Section 4.1. -/
theorem massiver_KOp {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    M.srcB k j x - KOp μ M.S.s (M.srcR k) j x = if j = k then -(2 * M.S.s x) else 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [← M.massiver hk n x]
  congr 1
  cases n with
  | zero =>
    rw [KOp_one, funext (M.srcR_zero k), M.S.cv_const]; ring
  | succ n => rw [KOp_succ M.S n (M.srcR_bm k _) (M.srcR_bm k _)]

/-! ### The elimination (4.12) -/

/-- Reduced logarithms G_D with G_1 = 0, G_{j+1} = s * (δh_j - R_j) and
δl_j = G_j + G_{j+2} + B_j satisfy δl = K δh + B - K R. -/
theorem elimination {G δh δl R B : ℕ → X → ℝ} (hh : ∀ j, BM (δh (j+1))) (hR : ∀ j, BM (R (j+1)))
    (h1 : ∀ x, G 1 x = 0) (hG : ∀ j x, G (j+2) x = M.S.cv (fun y => δh (j+1) y - R (j+1) y) x)
    (hl : ∀ j x, δl (j+1) x = G (j+1) x + G (j+3) x + B (j+1) x) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    δl j x = KOp μ M.S.s δh j x + B j x - KOp μ M.S.s R j x := by
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  rw [hl]
  cases n with
  | zero =>
    rw [h1, hG, KOp_one, KOp_one, M.S.cv_sub (hh 1) (hR 1)]; ring
  | succ n =>
    rw [hG, hG, KOp_succ M.S n (hh _) (hh _), KOp_succ M.S n (hR _) (hR _),
      M.S.cv_sub (hh n) (hR n), M.S.cv_sub (hh (n+2)) (hR (n+2))]
    ring

/-! ### The kernels X_n of (4.14) -/

/-- f_{n+1} = s * (a_n - a_{n+2}) - 2 s * H_n, n ≥ 1. -/
def fAx (H : ℕ → X → ℝ) (n : ℕ) (x : X) : ℝ :=
  M.S.cv (fun y => M.a n y - M.a (n+2) y) x - 2 * M.S.cv (H n) x

/-- X_{n+1} = a_{n+1} + f_{n+1} for n ≥ 1, and X_1 = 0. -/
def XAx (H : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  if j ≤ 1 then 0 else M.a j x + M.fAx H (j-1) x

/-- (4.14): X_{n+1} = (a_n - H_n)/C, where 1/C is convolution with 2 s. -/
theorem XAx_eq {H : ℕ → X → ℝ} {n : ℕ} (hn : 1 ≤ n) (hH : BM (H n)) (x : X) :
    M.XAx H (n+1) x = 2 * M.S.cv (fun y => M.a n y - H n y) x := by
  obtain ⟨n, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  unfold XAx fAx
  rw [ite_eq_right (by omega), show n + 1 + 1 - 1 = n + 1 by omega, M.step,
    M.S.cv_sub (M.a_bm n) (M.a_bm (n+2)), M.S.cv_sub (M.a_bm n) hH]
  ring

/-- (5.13), last equality: ρ_j = (2C X_{j+1} - X_j - X_{j+2})/2 for every competitor, where
C X_{j+1} = a_j - H_j. -/
theorem XAx_jump {H T : ℕ → X → ℝ} (C : Comp M.S H T) (n : ℕ) (x : X) :
    T (n+1) x - H (n+1) x =
      (2 * (M.a (n+1) x - H (n+1) x) - M.XAx H (n+1) x - M.XAx H (n+3) x) / 2 := by
  have hb : ∀ i, BM (H (i+1)) := C.H_bm M.s_bm
  rw [M.XAx_eq (by omega) (hb (n+1)), M.S.cv_sub (M.a_bm (n+1)) (hb (n+1))]
  cases n with
  | zero =>
    rw [show M.XAx H (0+1) x = 0 from ite_eq_left le_rfl, C.first, M.first]; ring
  | succ n =>
    rw [M.XAx_eq (by omega) (hb n), M.S.cv_sub (M.a_bm n) (hb n), C.step, M.step]; ring

/-! ### Values at zero -/

theorem chi_two (z : ℝ) : chi z 2 = 2 * Real.cosh (z/2) := by
  have h := chi_rec z 0
  rw [chi_one, chi_zero] at h
  linarith

/-- (s * h_1^0)(0) = log (2 cosh (z/2)): the value of P at b = 0. -/
theorem P_zero (z : ℝ) : M.P z 0 = Real.log (2 * Real.cosh (z/2)) := by
  have h1 : M.h z 0 1 = fun _ => soft (lref z 1) := funext fun x => by
    unfold h; rw [M.l_zero z 0 x]
  have h2 : soft (lref z 1) = 2 * Real.log (chi z 2) := by
    rw [soft_lref z (by omega)]
  unfold P
  rw [h1, M.S.cv_const, h2, chi_two]
  ring

/-- The linear coefficient of (s * R_1)(0), k = 1: 2π g (s * (a_1 - a_3))(0) = e_* - 2π g a_2(0). -/
theorem thermal_source : 2 * π * M.g * M.S.cv (fun y => M.a 1 y - M.a 3 y) 0 =
    M.eStar - 2 * π * M.g * M.a 2 0 := by
  have h := M.step 0 0
  rw [M.S.cv_sub (M.a_bm 0) (M.a_bm 2)]
  unfold eStar
  rw [h]
  ring

end Model

/-- 2π g a_2(0) = Δ at Δ = 1. -/
theorem delta_line : 2 * π * lineModel.g * lineModel.a 2 0 = 1 := by
  change 2 * π * 1 * aLine 2 0 = 1
  unfold aLine
  have := Real.pi_ne_zero
  field_simp
  norm_num

/-- 2π g a_2(0) = Δ for Δ > 1. -/
theorem delta_circle {Δ : ℝ} (hΔ : 1 < Δ) :
    2 * π * (circleModel Δ hΔ).g * (circleModel Δ hΔ).a 2 0 = Δ := by
  change 2 * π * Real.sinh (Real.arcosh Δ) * aCirc ((2:ℕ) * Real.arcosh Δ) ((0:ℝ) : Circ) = Δ
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  rw [aCirc_coe]
  have hc : Real.cosh (Real.arcosh Δ) = Δ := Real.cosh_arcosh hΔ.le
  have hs := Real.sinh_pos_iff.2 ht
  have h2 := Real.cosh_sq (Real.arcosh Δ)
  rw [show ((2:ℕ):ℝ) * Real.arcosh Δ = 2 * Real.arcosh Δ by norm_num]
  rw [Real.sinh_two_mul, Real.cosh_two_mul, Real.cos_zero, h2, hc]
  have hπ := Real.pi_ne_zero
  have e : Real.sinh (Real.arcosh Δ) ^ 2 + 1 + Real.sinh (Real.arcosh Δ) ^ 2 - 1 =
      2 * Real.sinh (Real.arcosh Δ) ^ 2 := by ring
  rw [e]
  field_simp

#print axioms Model.P_zero
#print axioms Model.thermal_source
#print axioms delta_line
#print axioms delta_circle
#print axioms Model.massiver_KOp
#print axioms Model.elimination
#print axioms Model.XAx_eq
#print axioms Model.XAx_jump
#print axioms mult_R
#print axioms mult_B
#print axioms legs
end XXZ.AnnalsGibbs.TBA
end
