import Bridge.ExtraAxisChain

/-!
The fusion data (3.20)-(3.23) of the column with one extra pair for Δ ≥ 1, on a neighbourhood of zero displacements that does not
depend on the dimension D (07_thermal.tex:10-33).

The extra pair has the dimension k + 1 ≥ 2 and a real centre x₀, with x₀ ≠ 0 for Δ = 1 and sin(x₀/2) ≠ 0 for Δ = cosh t > 1; so
x₀ = π, which 04_inversion.tex:19-21 excludes for Δ > 1, is allowed here.  The n temperature pairs have the dimension 2 and the
centre 0, and z is real.  `fusion_isotropic` and `fusion_easyAxis` give all fields of `Column.FusionData` for the eigenvalues on
the leading eigenline (a `PairLine`), with the period 2π for Δ > 1 and the holomorphy of the reduced eigenvalues in the
displacements.  `mixed_isotropic` and `mixed_easyAxis` identify the mixed derivative of log Λ in (3.19) with the one of the
leading eigenvalue.

`respLine_pair` and `respCirc_pair` give the structures `Column.RespLine` and `Column.RespCirc` for a function d.  The premises
are the simplicity of the leading eigenvalue at zero displacement (`SimplePair`, 05_column.tex:37-46), the analyticity of d, and
the second line of (3.19) for the leading eigenvalue.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open StringsIX.QtmClose.Expansion (character)
open AxisPair

/-! ### Zeros of the weights -/

section Zeros
variable {W : Q.Weights} {t : ℝ}

theorem zero_line (v : ℂ) (h : Q.rational.s v = 0) : v = 0 := h

theorem zero_circle (t : ℝ) (v : ℂ) (h : (Q.trigonometric t).s v = 0) : ∃ k : ℤ, v = ((k*π:ℝ):ℂ) := by
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 (show Complex.sin v = 0 from h)
  exact ⟨k, by rw [hk]; push_cast; rfl⟩

theorem apart_line (x₀ : ℝ) : Apart (phi Q.rational) x₀ |x₀| := by
  intro v w hv hw
  have e : ∀ v, phi Q.rational v = 0 → v = 0 := fun v h => by
    have := zero_line (v/2) h
    simpa using this
  rw [e v hv, e w hw, sub_self, sub_zero]

theorem apart_circle (t x₀ : ℝ) : Apart (phi (Q.trigonometric t)) x₀ (2*|Real.sin (x₀/2)|) := by
  intro v w hv hw
  have e : ∀ v, phi (Q.trigonometric t) v = 0 → ∃ k : ℤ, v.re = 2*(k*π) := fun v h => by
    obtain ⟨k, hk⟩ := zero_circle t (v/2) h
    have : v = ((2*(k*π):ℝ):ℂ) := by rw [Complex.ofReal_mul, ← hk]; push_cast; ring
    exact ⟨k, by rw [this, Complex.ofReal_re]⟩
  obtain ⟨k, hk⟩ := e v hv
  obtain ⟨l, hl⟩ := e w hw
  have h1 : |Real.sin (x₀/2 - (k-l:ℤ)*π)| = |Real.sin (x₀/2)| := by
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_neg_one_zpow, one_mul]
  have h2 : |x₀ - (v.re - w.re)| = 2*|x₀/2 - (k-l:ℤ)*π| := by
    rw [hk, hl, show x₀ - (2*(k*π) - 2*(l*π)) = 2*(x₀/2 - (k-l:ℤ)*π) by push_cast; ring, abs_mul, abs_two]
  rw [h2, ← h1]
  exact mul_le_mul_of_nonneg_left Real.abs_sin_le_abs zero_le_two

/-- The scalars s(lη), l ≥ 1, do not vanish if the zeros of s are real. -/
theorem regular_ne (ht : 0 < t) (hη : W.η = t * Complex.I) (h0 : ∀ v, W.s v = 0 → v.im = 0) {m j : ℕ} (hj : j < m) :
    W.s (((m-j:ℕ):ℂ)*W.η) ≠ 0 := fun h => by
  have h1 := h0 _ h
  have e : ((m-j:ℕ):ℂ)*W.η = ((((m-j:ℕ):ℝ)*t:ℝ):ℂ) * Complex.I := by rw [hη]; push_cast; ring
  rw [e] at h1
  have h2 : (0:ℝ) < ((m-j:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hj
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h1
  exact (mul_pos h2 ht).ne' h1

/-- The scalars of the extra pair at a real centre do not vanish if the zeros of s are real. -/
theorem par_ne (ht : 0 < t) (hη : W.η = t * Complex.I) (h0 : ∀ v, W.s v = 0 → v.im = 0) (m : ℕ) (x₀ : ℝ) :
    W.s (par W m x₀) * W.s (par W m x₀ + ((m+1:ℕ):ℂ)*W.η) ≠ 0 := by
  have h1 : (0:ℝ) < (m+1)*t/2 := by positivity
  refine mul_ne_zero (fun h => ?_) fun h => ?_
  · have h2 := h0 _ h
    have e : par W m x₀ = ((x₀/2:ℝ):ℂ) + ((-((m+1)*t/2):ℝ):ℂ) * Complex.I := by
      unfold par; rw [hη]; push_cast; ring
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im] at h2
    linarith
  · have h2 := h0 _ h
    have e : par W m x₀ + ((m+1:ℕ):ℂ)*W.η = ((x₀/2:ℝ):ℂ) + (((m+1)*t/2:ℝ):ℂ) * Complex.I := by
      unfold par; rw [hη]; push_cast; ring
    rw [e, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im] at h2
    linarith

end Zeros

/-! ### Δ = 1 -/

section Isotropic
variable {n k : ℕ} {z x₀ : ℝ}

theorem eta_line : Q.rational.η = ((1:ℝ):ℂ) * Complex.I := by rw [Complex.ofReal_one, one_mul]; rfl

theorem real_line (v : ℂ) (h : Q.rational.s v = 0) : v.im = 0 := by rw [zero_line v h, Complex.zero_im]

theorem line_isotropic (hs : SimplePair Q.rational k z x₀) (n : ℕ) : Nonempty (PairLine Q.rational n k z x₀) :=
  exists_pairLine Physical.linear Complex.I_ne_zero (fun _ => regular_ne one_pos eta_line real_line)
    (par_ne one_pos eta_line real_line k x₀) hs n

theorem value_isotropic (A : PairLine Q.rational n k z x₀) : A.value 0 = character z :=
  A.value_zero Physical.linear Complex.I_ne_zero (fun _ => regular_ne one_pos eta_line real_line)
    (par_ne one_pos eta_line real_line k x₀)

/-- **(3.20)-(3.23) at Δ = 1** for n temperature pairs and one extra pair of dimension k + 1 at x₀ ≠ 0, and all real z: every
field of `Column.FusionData`, with reduced eigenvalues that are holomorphic in the displacements. -/
theorem fusion_isotropic (hk : 1 ≤ k) (hx : x₀ ≠ 0) (A : PairLine Q.rational n k z x₀) : ∃ U : Set (Fin (n+1) → ℂ),
    Column.FusionData Raw.phiR 1 z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U (pairT A) (pairR A) ∧
      ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => pairR A D lam y) U := by
  obtain ⟨ρ, H⟩ := chainData_pair A (ϕ := Raw.phiR) rfl eta_line.symm Physical.linear Complex.I_ne_zero hk
    (fun _ => regular_ne one_pos eta_line real_line) (abs_pos.2 hx) (apart_line x₀) (growthR_line (by positivity))
  obtain ⟨U, -, h⟩ := Column.fusionData_isotropic one_pos H
  exact ⟨U, h⟩

/-- The mixed derivative of log Λ in the second line of (3.19) at Δ = 1. -/
theorem mixed_isotropic (A : PairLine Q.rational n k z x₀) :
    Taylor.mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (Column.LamV Raw.phiR Complex.I (Fin.cons k fun _ => 1)
      (Fin.cons x₀ fun _ => 0) (pairR A) (Column.disp 1 w))) =
        Jets.mixed (shiftDir Q.rational n) Finset.univ (fun l => Complex.log (A.value l)) 0 :=
  mixed_pair A Physical.linear (value_isotropic A) (g := 1) (by rw [Complex.ofReal_one, mul_one]; rfl)

/-- `Column.RespLine` for a function d that is analytic in b and whose derivatives at b = 0 are the mixed derivatives of the
logarithm of the leading eigenvalue, (3.19). -/
theorem respLine_pair {d : ℝ → ℂ} (hk : 1 ≤ k) (hx : x₀ ≠ 0) (hs : SimplePair Q.rational k z x₀)
    (hd : AnalyticOnNhd ℝ d Set.univ) (hr : ∀ n (A : PairLine Q.rational n k z x₀),
      Jets.mixed (shiftDir Q.rational n) Finset.univ (fun l => Complex.log (A.value l)) 0 = iteratedDeriv n d 0) :
    Column.RespLine z k x₀ d := by
  refine ⟨hd, fun n => ?_⟩
  obtain ⟨A⟩ := line_isotropic hs n
  obtain ⟨U, h1, h2⟩ := fusion_isotropic hk hx A
  exact ⟨U, pairT A, pairR A, h1, h2, (mixed_isotropic A).trans (hr n A)⟩

end Isotropic

/-! ### Δ > 1 -/

section EasyAxis
variable {n k : ℕ} {t z x₀ : ℝ}

theorem eta_circle (t : ℝ) : (Q.trigonometric t).η = (t:ℂ) * Complex.I := mul_comm _ _

theorem real_circle (t : ℝ) (v : ℂ) (h : (Q.trigonometric t).s v = 0) : v.im = 0 := by
  obtain ⟨k, rfl⟩ := zero_circle t v h
  exact Complex.ofReal_im _

theorem line_easyAxis (ht : 0 < t) (hs : SimplePair (Q.trigonometric t) k z x₀) (n : ℕ) :
    Nonempty (PairLine (Q.trigonometric t) n k z x₀) :=
  exists_pairLine (Physical.sin t) (trig_ne ht) (fun _ => regular_ne ht (eta_circle t) (real_circle t))
    (par_ne ht (eta_circle t) (real_circle t) k x₀) hs n

theorem value_easyAxis (ht : 0 < t) (A : PairLine (Q.trigonometric t) n k z x₀) : A.value 0 = character z :=
  A.value_zero (Physical.sin t) (trig_ne ht) (fun _ => regular_ne ht (eta_circle t) (real_circle t))
    (par_ne ht (eta_circle t) (real_circle t) k x₀)

/-- The period 2π of every 𝒯_D for Δ > 1. -/
theorem period_easyAxis (A : PairLine (Q.trigonometric t) n k z x₀) (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    pairT A D lam (y + 2*π) = pairT A D lam y :=
  pairT_period A (c := π) (fun u => Complex.sin_sub_pi u) D lam y

/-- **(3.20)-(3.23) for Δ = cosh t > 1**, n temperature pairs and one extra pair of dimension k + 1 at x₀ with sin(x₀/2) ≠ 0, and
all real z: every field of `Column.FusionData`, with reduced eigenvalues that are holomorphic in the displacements. -/
theorem fusion_easyAxis (ht : 0 < t) (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) (A : PairLine (Q.trigonometric t) n k z x₀) :
    ∃ U : Set (Fin (n+1) → ℂ),
      Column.FusionData Raw.phiT t z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) U (pairT A) (pairR A) ∧
        ∀ D, 1 ≤ D → ∀ y, DifferentiableOn ℂ (fun lam => pairR A D lam y) U := by
  obtain ⟨ρ, H⟩ := chainData_pair A (ϕ := Raw.phiT) rfl (eta_circle t).symm (Physical.sin t) (trig_ne ht) hk
    (fun _ => regular_ne ht (eta_circle t) (real_circle t)) (mul_pos two_pos (abs_pos.2 hx)) (apart_circle t x₀)
    (growthR_circle ht (by positivity))
  obtain ⟨U, -, h⟩ := Column.fusionData_easyAxis ht H fun lam _ D _ y => period_easyAxis A D lam y
  exact ⟨U, h⟩

/-- The centres outside the lines x ∈ πℤ satisfy the condition of `fusion_easyAxis`. -/
theorem half_ne (h : Real.sin x₀ ≠ 0) : Real.sin (x₀/2) ≠ 0 := fun h' => h (by
  rw [show x₀ = 2*(x₀/2) by ring, Real.sin_two_mul, h', mul_zero, zero_mul])

/-- The mixed derivative of log Λ in the second line of (3.19) for Δ = cosh t > 1. -/
theorem mixed_easyAxis (ht : 0 < t) (A : PairLine (Q.trigonometric t) n k z x₀) :
    Taylor.mixed (n+1) (fun w : Fin (n+1) → ℂ => Complex.log (Column.LamV Raw.phiT (t * Complex.I) (Fin.cons k fun _ => 1)
      (Fin.cons x₀ fun _ => 0) (pairR A) (Column.disp (Real.sinh t) w))) =
        Jets.mixed (shiftDir (Q.trigonometric t) n) Finset.univ (fun l => Complex.log (A.value l)) 0 := by
  rw [← eta_circle t]
  exact mixed_pair A (Physical.sin t) (value_easyAxis ht A) (g := Real.sinh t) (sη_circle t).symm

/-- `Column.RespCirc` for a function d that is analytic in b and whose derivatives at b = 0 are the mixed derivatives of the
logarithm of the leading eigenvalue, (3.19). -/
theorem respCirc_pair {Δ : ℝ} (hΔ : 1 < Δ) {d : ℝ → ℂ} (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0)
    (hs : SimplePair (Q.trigonometric (Real.arcosh Δ)) k z x₀) (hd : AnalyticOnNhd ℝ d Set.univ)
    (hr : ∀ n (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀),
      Jets.mixed (shiftDir (Q.trigonometric (Real.arcosh Δ)) n) Finset.univ (fun l => Complex.log (A.value l)) 0 =
        iteratedDeriv n d 0) : Column.RespCirc Δ z k x₀ d := by
  have ht : 0 < Real.arcosh Δ := Real.arcosh_pos hΔ
  refine ⟨hd, fun n => ?_⟩
  obtain ⟨A⟩ := line_easyAxis ht hs n
  obtain ⟨U, h1, h2⟩ := fusion_easyAxis ht hk hx A
  exact ⟨U, pairT A, pairR A, h1, fun lam _ D _ y => period_easyAxis A D lam y, h2, (mixed_easyAxis ht A).trans (hr n A)⟩

end EasyAxis

#print axioms fusion_isotropic
#print axioms mixed_isotropic
#print axioms respLine_pair
#print axioms fusion_easyAxis
#print axioms period_easyAxis
#print axioms half_ne
#print axioms mixed_easyAxis
#print axioms respCirc_pair
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
end
