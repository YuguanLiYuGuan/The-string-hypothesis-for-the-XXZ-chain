import AnnalsGibbs.ClaudeTBAScatG
import AnnalsGibbs.ClaudeTBAAxEqm

/-!
The kernels (7.2) and (7.3) from the two-body scattering factor.  For the function φ and the shift
η = it of the paper (φ(w) = sinh(w/2), sin(w/2), w/2 for Δ < 1, Δ > 1, Δ = 1) the kernels of the
preceding files are the logarithmic derivatives of the paper, and B_ij is the logarithmic derivative
of the product over the members of the two strings.
-/

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Raw
open Scat

/-- (7.2) with η = it: a(n, φ; x) = -(2πi)⁻¹ d/dx log [ϕ(x + iφ + nη)/ϕ(x + iφ - nη)]. -/
def rawA (ϕ : ℂ → ℂ) (t : ℝ) (n : ℤ) (φ x : ℝ) : ℂ := -(1 / (2 * π * Complex.I)) *
  logDeriv (fun z : ℂ => ϕ (z + φ * Complex.I + n * (t * Complex.I)) /
    ϕ (z + φ * Complex.I - n * (t * Complex.I))) x

/-- (7.3): B = Σ_{l=0}^m w_{m,l} a(|n - n'| + 2l, φ + φ'), m = min(n, n'), with weights 1 at the
endpoints and 2 inside. -/
def rawB (ϕ : ℂ → ℂ) (t : ℝ) (n n' : ℕ) (φ φ' x : ℝ) : ℂ :=
  ∑ l ∈ range (min n n' + 1), (w (min n n') l : ℂ) * rawA ϕ t (|(n:ℤ) - n'| + 2*l) (φ + φ') x

/-- -(2πi)⁻¹ times the logarithmic derivative of the product of the scattering factors over the
members of two strings of lengths n ≥ m, where [l] = ϕ(x + i(φ - φ') + lη). -/
def rawS (ϕ : ℂ → ℂ) (t : ℝ) (n m : ℕ) (φ φ' x : ℝ) : ℂ := -(1 / (2 * π * Complex.I)) *
  logDeriv (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
    (ϕ (z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * (t * Complex.I)) /
      ϕ (z + (φ - φ' : ℝ) * Complex.I + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * (t * Complex.I)))) x

theorem rawA_eq (ϕ : ℂ → ℂ) (t : ℝ) (n : ℤ) (φ x : ℝ) :
    rawA ϕ t n φ x = aLog ϕ (t * Complex.I) n φ x := rfl

/-- The double product gives (7.3) as soon as the kernels are unchanged by φ' ↦ -φ'. -/
theorem rawS_eq {ϕ : ℂ → ℂ} (hd : Differentiable ℂ ϕ) (t : ℝ) {φ φ' : ℝ} {n m : ℕ} (hm : 1 ≤ m)
    (hnm : m ≤ n) {x : ℝ}
    (hx : ∀ l : ℤ, ϕ (x + (φ - φ' : ℝ) * Complex.I + l * (t * Complex.I)) ≠ 0)
    (hs : ∀ l : ℤ, rawA ϕ t l (φ - φ') x = rawA ϕ t l (φ + φ') x) :
    rawS ϕ t n m φ φ' x = rawB ϕ t n m φ φ' x := by
  unfold rawS rawB
  rw [kernel_of_product hd (t * Complex.I) (φ - φ') hm hx, min_eq_right hnm]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 := hs (n - m + 2*l)
  rw [rawA_eq] at h1
  have h2 : |(n:ℤ) - m| = n - m := abs_of_nonneg (by omega)
  rw [h2, ← h1]

theorem cast_gap (i j l : ℕ) : ((|(i:ℤ) - j| + 2*l : ℤ) : ℝ) = ((Axis.gap i j + 2*l : ℕ) : ℝ) := by
  have h : (|(i:ℤ) - j| + 2*l : ℤ) = ((Axis.gap i j + 2*l : ℕ) : ℤ) := by
    unfold Axis.gap
    rcases le_total i j with h | h
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega
  rw [h]; norm_cast

/-! ### Δ = 1 -/

/-- φ(w) = w/2. -/
def phiR (w : ℂ) : ℂ := w / 2

theorem rawA_line (n : ℤ) (x : ℝ) : rawA phiR 1 n 0 x = (aLine n x : ℂ) := by
  have h := aLog_line n x
  have e : (((1:ℝ):ℂ) * Complex.I) = Complex.I := by rw [Complex.ofReal_one, one_mul]
  rw [rawA_eq, e]
  exact h

theorem a0_line (n : ℕ) (x : ℝ) : Axis.a0 lineModel n x = aLine n x := by
  cases n with
  | zero => rw [Axis.a0_zero]; unfold aLine; simp
  | succ n => rw [Axis.a0_succ]; rfl

theorem rawB_line {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (x : ℝ) :
    rawB phiR 1 i j 0 0 x = (Axis.Bk lineModel i j x : ℂ) := by
  rw [Axis.Bk_eq lineModel hi hj]
  unfold rawB
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_zero, rawA_line, a0_line, cast_gap]

/-- The product of the scattering factors of two strings, Δ = 1. -/
theorem rawS_line {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) {x : ℝ} (hx : x ≠ 0) :
    rawS phiR 1 i j 0 0 x = (Axis.Bk lineModel i j x : ℂ) := by
  rw [rawS_eq (ϕ := phiR) (by unfold phiR; fun_prop) 1 hj hij (fun l h => ?_) (fun l => by simp),
    rawB_line (hj.trans hij) hj]
  have h1 := congrArg Complex.re h
  unfold phiR at h1
  apply hx
  have h2 : ((x:ℂ) + ((0 - 0 : ℝ):ℂ) * Complex.I + l * (((1:ℝ):ℂ) * Complex.I)) / 2 =
      ((x/2 : ℝ) : ℂ) + ((l/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h2] at h1
  simp at h1
  exact h1

/-! ### Δ > 1 -/

/-- φ(w) = sin(w/2). -/
def phiT (w : ℂ) : ℂ := Complex.sin (w / 2)

theorem rawA_circle {t : ℝ} (ht : 0 < t) (n : ℤ) (x : ℝ) :
    rawA phiT t n 0 x = (aCirc (n * t) (x : Circ) : ℂ) := aLog_circle ht n x

theorem a0_circle {Δ : ℝ} (hΔ : 1 < Δ) (n : ℕ) (x : ℝ) :
    Axis.a0 (circleModel Δ hΔ) n (x : Circ) = aCirc (n * Real.arcosh Δ) (x : Circ) := by
  cases n with
  | zero => rw [Axis.a0_zero, aCirc_coe]; simp
  | succ n => rw [Axis.a0_succ]; rfl

theorem rawB_circle {Δ : ℝ} (hΔ : 1 < Δ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (x : ℝ) :
    rawB phiT (Real.arcosh Δ) i j 0 0 x = (Axis.Bk (circleModel Δ hΔ) i j (x : Circ) : ℂ) := by
  rw [Axis.Bk_eq (circleModel Δ hΔ) hi hj]
  unfold rawB
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [add_zero, rawA_circle (Real.arcosh_pos hΔ), a0_circle, cast_gap]

/-- The product of the scattering factors of two strings, Δ > 1. -/
theorem rawS_circle {Δ : ℝ} (hΔ : 1 < Δ) {i j : ℕ} (hj : 1 ≤ j) (hij : j ≤ i) {x : ℝ}
    (hx : (x : Circ) ≠ 0) :
    rawS phiT (Real.arcosh Δ) i j 0 0 x = (Axis.Bk (circleModel Δ hΔ) i j (x : Circ) : ℂ) := by
  rw [rawS_eq (ϕ := phiT) (by unfold phiT; fun_prop) _ hj hij (fun l h => ?_) (fun l => by simp),
    rawB_circle hΔ (hj.trans hij) hj]
  unfold phiT at h
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h
  apply hx
  have h1 := congrArg Complex.re hk
  have h2 : ((x:ℂ) + ((0 - 0 : ℝ):ℂ) * Complex.I + l * ((Real.arcosh Δ:ℂ) * Complex.I)) / 2 =
      ((x/2 : ℝ) : ℂ) + ((l * Real.arcosh Δ/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have h3 : (k:ℂ) * π = ((k * π : ℝ) : ℂ) := by push_cast; ring
  rw [h2, h3] at h1
  simp at h1
  refine (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨k, ?_⟩
  rw [zsmul_eq_mul]
  linarith

/-! ### Δ < 1 -/

/-- φ(w) = sinh(w/2). -/
def phiH (w : ℂ) : ℂ := Complex.sinh (w / 2)

open Plane in
theorem rawA_plane (α : ℝ) (i : Species) (x : ℝ) :
    rawA phiH (π * α) (i.len α) (i.phase α) x = (i.a α x : ℂ) := by
  obtain ⟨m, hm⟩ := i.phase_int (α := α)
  have h := aLog_eq_aK α (i.len α) m x
  rw [← hm] at h
  exact h

open Plane in
theorem rawB_plane (α : ℝ) (i j : Species) (x : ℝ) :
    rawB phiH (π * α) (i.len α) (j.len α) (i.phase α) (j.phase α) x = (Species.B α i j x : ℂ) := by
  obtain ⟨m1, h1⟩ := i.phase_int (α := α)
  obtain ⟨m2, h2⟩ := j.phase_int (α := α)
  have e : i.phase α + j.phase α = ((m1 + m2 : ℤ) : ℝ) * π := by rw [h1, h2]; push_cast; ring
  unfold rawB Species.B bK
  push_cast
  refine Finset.sum_congr rfl fun l _ => ?_
  congr 1
  rw [e]
  have h := aLog_eq_aK α (|((i.len α : ℕ):ℤ) - (j.len α : ℕ)| + 2*l) (m1 + m2) x
  exact h

open Plane in
/-- The product of the scattering factors of two strings, Δ < 1. -/
theorem rawS_plane (α : ℝ) {i j : Species} (hj : 1 ≤ j.len α) (hij : j.len α ≤ i.len α) {x : ℝ}
    (hx : x ≠ 0) :
    rawS phiH (π * α) (i.len α) (j.len α) (i.phase α) (j.phase α) x = (Species.B α i j x : ℂ) := by
  obtain ⟨m1, h1⟩ := i.phase_int (α := α)
  obtain ⟨m2, h2⟩ := j.phase_int (α := α)
  rw [rawS_eq (ϕ := phiH) (by unfold phiH; fun_prop) _ hj hij (fun l h => ?_) (fun l => ?_),
    rawB_plane]
  · -- the zeros of the factors lie at x = 0
    unfold phiH at h
    have h3 : Complex.sin (((x:ℂ) + ((i.phase α - j.phase α : ℝ):ℂ) * Complex.I +
        l * (((π * α : ℝ):ℂ) * Complex.I)) / 2 * Complex.I) = 0 := by
      rw [Complex.sin_mul_I, h, zero_mul]
    obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h3
    have h4 := congrArg Complex.im hk
    have h5 : ((x:ℂ) + ((i.phase α - j.phase α : ℝ):ℂ) * Complex.I +
        l * (((π * α : ℝ):ℂ) * Complex.I)) / 2 * Complex.I =
        ((-((i.phase α - j.phase α + l * (π * α))/2) : ℝ) : ℂ) + ((x/2 : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination (((i.phase α:ℂ) - j.phase α + l * (π * α))/2) * Complex.I_sq
    have h6 : (k:ℂ) * π = ((k * π : ℝ) : ℂ) := by push_cast; ring
    rw [h5, h6] at h4
    simp at h4
    exact hx h4
  · -- φ_j ∈ πℤ
    have e1 : i.phase α - j.phase α = ((m1 - m2 : ℤ) : ℝ) * π := by rw [h1, h2]; push_cast; ring
    have e2 : i.phase α + j.phase α = ((m1 + m2 : ℤ) : ℝ) * π := by rw [h1, h2]; push_cast; ring
    have a1 := aLog_eq_aK α l (m1 - m2) x
    have a2 := aLog_eq_aK α l (m1 + m2) x
    have e4 : aK α l (((m1 - m2 : ℤ) : ℝ) * π) x = aK α l (((m1 + m2 : ℤ) : ℝ) * π) x := by
      unfold aK
      have e3 : ((m1 + m2 : ℤ) : ℝ) * π + l * (π * α) =
          (((m1 - m2 : ℤ) : ℝ) * π + l * (π * α)) + m2 * (2 * π) := by push_cast; ring
      rw [e3, Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]
    rw [e1, e2]
    exact (a1.trans (congrArg (fun r : ℝ => (r : ℂ)) e4)).trans a2.symm

#print axioms rawS_line
#print axioms rawS_circle
#print axioms rawS_plane
end XXZ.AnnalsGibbs.TBA.Raw
end
