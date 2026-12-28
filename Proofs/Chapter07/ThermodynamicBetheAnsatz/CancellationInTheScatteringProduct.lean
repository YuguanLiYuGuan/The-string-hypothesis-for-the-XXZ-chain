import AnnalsGibbs.ClaudeTBAArc
import AnnalsGibbs.ClaudeTBACircle
import Mathlib.Analysis.Calculus.LogDeriv

/-!
Cancellation in the scattering factor of two ideal strings.  The double product over the members
of strings of lengths n ≥ m reduces to m + 1 factors with weights 1, 2, …, 2, 1.
-/

noncomputable section
open Finset

namespace XXZ.AnnalsGibbs.TBA.Scat

variable {M : Type*} [CommMonoid M]

/-- The weights w_{m,l}: one at the ends, two inside. -/
def w (m l : ℕ) : ℕ := if l = 0 ∨ l = m then 1 else 2

theorem w_zero (m : ℕ) : w m 0 = 1 := ite_eq_left (Or.inl rfl)
theorem w_last (m : ℕ) : w m m = 1 := ite_eq_left (Or.inr rfl)
theorem w_inside {m l : ℕ} (h1 : 0 < l) (h2 : l < m) : w m l = 2 := ite_eq_right (by omega)

/-- The weighted product as a product over edges. -/
theorem prod_w (h : ℕ → M) {m : ℕ} (hm : 1 ≤ m) :
    ∏ l ∈ range (m+1), h l ^ w m l = ∏ l ∈ range m, (h l * h (l+1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Finset.prod_range_succ, Finset.prod_range_succ', w_zero, w_last, pow_one, pow_one]
  have h1 : ∏ l ∈ range n, h (l+1) ^ w (n+1) (l+1) = ∏ l ∈ range n, (h (l+1) * h (l+1)) :=
    Finset.prod_congr rfl fun l hl => by
      have := Finset.mem_range.1 hl
      rw [w_inside (by omega) (by omega), pow_two]
  rw [h1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_range_succ' h n,
    Finset.prod_range_succ (fun l => h (l+1)) n]
  simp only [mul_assoc, mul_comm, mul_left_comm]

/-- Telescoping with step two. -/
theorem prod_shift (g : ℕ → M) (n : ℕ) :
    (∏ r ∈ range n, g (r+2)) * (g 0 * g 1) = (∏ r ∈ range n, g r) * (g n * g (n+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc (∏ r ∈ range n, g (r+2)) * g (n+2) * (g 0 * g 1) =
        ((∏ r ∈ range n, g (r+2)) * (g 0 * g 1)) * g (n+2) := by
          simp only [mul_assoc, mul_comm, mul_left_comm]
      _ = ((∏ r ∈ range n, g r) * (g n * g (n+1))) * g (n+2) := by rw [ih]
      _ = _ := by simp only [mul_assoc]

/-- The cancellation in the double product, valid in every commutative monoid.  Here
r = r' + 1 and k = k' + 1 run over 1, …, n and 1, …, m. -/
theorem cancel (f : ℤ → M) {n m : ℕ} (hm : 1 ≤ m) :
    (∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m + 2)) *
      ∏ l ∈ range (m+1), f (-(n - m + 2*l)) ^ w m l =
    (∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m - 2)) *
      ∏ l ∈ range (m+1), f (n - m + 2*l) ^ w m l := by
  rw [prod_w _ hm, prod_w _ hm]
  have h1 : ∏ l ∈ range m, (f (n - m + 2*(l:ℕ)) * f (n - m + 2*((l+1:ℕ):ℤ))) =
      ∏ k ∈ range m, (f (n + m - 2*(k+1)) * f (n + m - 2*k)) := by
    rw [← Finset.prod_range_reflect]
    refine Finset.prod_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    congr 2 <;> · push_cast [Nat.cast_sub (show 1 ≤ m by omega), show m - 1 - k = m - (k+1) by omega,
        Nat.cast_sub (show k+1 ≤ m by omega)]; ring
  rw [h1, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h2 := prod_shift (fun r : ℕ => f (2*r - 2*(k+1) - n + m)) n
  have e1 : ∀ r : ℕ, f (2*(r+1) - 2*(k+1) - n + m + 2) =
      f (2*((r+2:ℕ):ℤ) - 2*(k+1) - n + m) := fun r => by congr 1; push_cast; ring
  have e2 : ∀ r : ℕ, f (2*(r+1) - 2*(k+1) - n + m - 2) = f (2*(r:ℤ) - 2*(k+1) - n + m) :=
    fun r => by congr 1; ring
  simp only [e1, e2]
  convert h2 using 2
  · rw [mul_comm]
    congr 1 <;> · congr 1; push_cast; ring
  · congr 1 <;> · congr 1; push_cast; ring

/-- The weighted sum over vertices as a sum over edges. -/
theorem sum_w (h : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ l ∈ range (m+1), w m l * h l = Plane.trap h m := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold Plane.trap
  rw [Finset.sum_range_succ, Finset.sum_range_succ', w_zero, w_last]
  have h1 : ∑ l ∈ range n, (w (n+1) (l+1) : ℝ) * h (l+1) = ∑ l ∈ range n, (h (l+1) + h (l+1)) :=
    Finset.sum_congr rfl fun l hl => by
      have := Finset.mem_range.1 hl
      rw [w_inside (by omega) (by omega)]; push_cast; ring
  rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' h n,
    Finset.sum_range_succ (fun l => h (l+1)) n]
  push_cast; ring

/-! ### Logarithmic derivatives -/

/-- a(n, φ; x) of (7.2): -(2πi)⁻¹ d/dx log(ϕ(x + iφ + nη)/ϕ(x + iφ - nη)). -/
def aLog (ϕ : ℂ → ℂ) (η : ℂ) (n : ℤ) (φ x : ℝ) : ℂ := -(1 / (2 * Real.pi * Complex.I)) *
  logDeriv (fun z : ℂ => ϕ (z + φ * Complex.I + n * η) / ϕ (z + φ * Complex.I - n * η)) x

section Pair
variable {ϕ : ℂ → ℂ} (hd : Differentiable ℂ ϕ) (η p : ℂ)
include hd

theorem diff_shift (l : ℤ) (x : ℂ) : DifferentiableAt ℂ (fun z => ϕ (z + p + l * η)) x := by
  have h1 : DifferentiableAt ℂ (fun z : ℂ => z + p + l * η) x := by fun_prop
  exact (hd _).comp x h1

/-- The logarithmic derivative of the scattering factor of two strings with lengths n and m, away
from the zeros of its factors. -/
theorem pair_factor {n m : ℕ} (hm : 1 ≤ m) {x : ℂ} (hx : ∀ l : ℤ, ϕ (x + p + l * η) ≠ 0) :
    logDeriv (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
      (ϕ (z + p + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * η) /
        ϕ (z + p + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * η))) x =
      ∑ l ∈ range (m+1), (w m l : ℂ) *
        (logDeriv (fun z => ϕ (z + p + ((n - m + 2*l : ℤ) : ℂ) * η)) x -
          logDeriv (fun z => ϕ (z + p + ((-(n - m + 2*l) : ℤ) : ℂ) * η)) x) := by
  have hD := diff_shift hd η p
  set f : ℤ → ℂ → ℂ := fun l z => ϕ (z + p + l * η) with hf
  have hf0 : ∀ l, f l x ≠ 0 := hx
  have hfd : ∀ l, DifferentiableAt ℂ (f l) x := fun l => hD l x
  -- the four products
  set A : ℂ → ℂ := fun z => ∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m + 2) z with hA
  set B : ℂ → ℂ := fun z => ∏ k ∈ range m, ∏ r ∈ range n, f (2*(r+1) - 2*(k+1) - n + m - 2) z with hB
  set P : ℂ → ℂ := fun z => ∏ l ∈ range (m+1), f (n - m + 2*l) z ^ w m l with hP
  set Q : ℂ → ℂ := fun z => ∏ l ∈ range (m+1), f (-(n - m + 2*l)) z ^ w m l with hQ
  have key : ∀ z, A z * Q z = B z * P z := fun z => cancel (fun l => f l z) hm
  have dA : DifferentiableAt ℂ A x := by
    refine DifferentiableAt.fun_finsetProd fun k _ => DifferentiableAt.fun_finsetProd fun r _ => hfd _
  have dB : DifferentiableAt ℂ B x := by
    refine DifferentiableAt.fun_finsetProd fun k _ => DifferentiableAt.fun_finsetProd fun r _ => hfd _
  have dP : DifferentiableAt ℂ P x :=
    DifferentiableAt.fun_finsetProd fun l _ => (hfd _).fun_pow _
  have dQ : DifferentiableAt ℂ Q x :=
    DifferentiableAt.fun_finsetProd fun l _ => (hfd _).fun_pow _
  have nA : A x ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun r _ => hf0 _
  have nB : B x ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => Finset.prod_ne_zero_iff.2 fun r _ => hf0 _
  have nP : P x ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hf0 _)
  have nQ : Q x ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (hf0 _)
  have e1 : (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
      (ϕ (z + p + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * η) /
        ϕ (z + p + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * η))) = fun z => A z / B z := by
    funext z
    simp only [Finset.prod_div_distrib]
    rfl
  have e2 : logDeriv A x + logDeriv Q x = logDeriv B x + logDeriv P x := by
    rw [← logDeriv_mul x nA nQ dA dQ, ← logDeriv_mul x nB nP dB dP]
    exact congrArg (fun g => logDeriv g x) (funext key)
  have lP : logDeriv P x = ∑ l ∈ range (m+1), (w m l : ℂ) * logDeriv (f (n - m + 2*l)) x := by
    have h1 := logDeriv_fun_prod (s := range (m+1)) (x := x)
      (f := fun (l : ℕ) (z : ℂ) => f (n - m + 2*l) z ^ w m l)
      (fun l _ => pow_ne_zero _ (hf0 _)) (fun l _ => (hfd _).fun_pow _)
    rw [hP, h1]
    exact Finset.sum_congr rfl fun l _ => logDeriv_fun_pow (hfd _) _
  have lQ : logDeriv Q x = ∑ l ∈ range (m+1), (w m l : ℂ) * logDeriv (f (-(n - m + 2*l))) x := by
    have h1 := logDeriv_fun_prod (s := range (m+1)) (x := x)
      (f := fun (l : ℕ) (z : ℂ) => f (-(n - m + 2*l)) z ^ w m l)
      (fun l _ => pow_ne_zero _ (hf0 _)) (fun l _ => (hfd _).fun_pow _)
    rw [hQ, h1]
    exact Finset.sum_congr rfl fun l _ => logDeriv_fun_pow (hfd _) _
  rw [e1, logDeriv_fun_div x nA nB dA dB]
  have e3 : logDeriv A x - logDeriv B x = logDeriv P x - logDeriv Q x := by linear_combination e2
  rw [e3, lP, lQ, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

end Pair

/-! ### The kernels a(n, φ; x) in the three regimes -/

/-- At zero angle the quotient in (7.2) is constant, which gives zero, also at its zeros. -/
theorem logDeriv_const_quot {g f : ℂ → ℂ} (hg : Continuous g) (c : ℂ) (h : ∀ z, f z = c * g z)
    (x : ℂ) : logDeriv (fun z => f z / g z) x = 0 := by
  by_cases hx : g x = 0
  · rw [logDeriv_apply, hx, div_zero, div_zero]
  · have h1 : (fun z => f z / g z) =ᶠ[nhds x] fun _ => c := by
      filter_upwards [hg.continuousAt.eventually_ne hx] with z hz
      rw [h z, mul_div_assoc, div_self hz, mul_one]
    rw [logDeriv_apply, h1.deriv_eq, deriv_const, zero_div]

theorem logDeriv_quot {f g : ℂ → ℂ} {f' g' x : ℂ} (hf : HasDerivAt f f' x) (hg : HasDerivAt g g' x)
    (h1 : f x ≠ 0) (h2 : g x ≠ 0) :
    logDeriv (fun z => f z / g z) x = (f' * g x - f x * g') / (f x * g x) := by
  rw [logDeriv_fun_div x h1 h2 hf.differentiableAt hg.differentiableAt, logDeriv_apply,
    logDeriv_apply, hf.deriv, hg.deriv, div_sub_div _ _ h1 h2]

theorem two_pi_I_ne : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
  have : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp [this]

/-- Δ = 1: a(n, 0; x) = n/(π(x² + n²)), and zero for n = 0. -/
theorem aLog_line (n : ℤ) (x : ℝ) :
    aLog (fun w => w / 2) Complex.I n 0 x = (aLine n x : ℂ) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold aLog
  rcases eq_or_ne n 0 with rfl | hn
  · rw [logDeriv_const_quot (g := fun z : ℂ => (z + (0:ℝ) * Complex.I - ((0:ℤ):ℂ) * Complex.I) / 2)
      (by fun_prop) 1 (fun z => by push_cast; ring)]
    unfold aLine; simp
  · have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
    have h1 : HasDerivAt (fun z : ℂ => (z + (0:ℝ) * Complex.I + n * Complex.I) / 2) (1/2) (x:ℂ) :=
      (((hasDerivAt_id (x:ℂ)).add_const _).add_const _).div_const 2
    have h2 : HasDerivAt (fun z : ℂ => (z + (0:ℝ) * Complex.I - n * Complex.I) / 2) (1/2) (x:ℂ) :=
      (((hasDerivAt_id (x:ℂ)).add_const _).sub_const _).div_const 2
    have im1 : ((x:ℂ) + (0:ℝ) * Complex.I + n * Complex.I) / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this; exact hn this
    have im2 : ((x:ℂ) + (0:ℝ) * Complex.I - n * Complex.I) / 2 ≠ 0 := by
      intro h
      have := congrArg Complex.im h
      simp at this; exact hn this
    rw [logDeriv_quot h1 h2 im1 im2]
    have hden : ((x:ℂ)^2 + (n:ℂ)^2) ≠ 0 := by
      have : (0:ℝ) < x^2 + (n:ℝ)^2 := by positivity
      exact_mod_cast this.ne'
    have hprod : ((x:ℂ) + (0:ℝ) * Complex.I + n * Complex.I) / 2 *
        (((x:ℂ) + (0:ℝ) * Complex.I - n * Complex.I) / 2) = ((x:ℂ)^2 + (n:ℂ)^2) / 4 := by
      push_cast; linear_combination (-(n:ℂ)^2/4) * Complex.I_sq
    rw [hprod]
    unfold aLine
    push_cast
    field_simp
    ring

/-- Δ > 1, with x a representative of the point of the circle. -/
theorem aLog_circle {t : ℝ} (ht : 0 < t) (n : ℤ) (x : ℝ) :
    aLog (fun w => Complex.sin (w / 2)) (t * Complex.I) n 0 x =
      ((aCirc (n * t) (x : Circ) : ℝ) : ℂ) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  unfold aLog
  rw [aCirc_coe]
  rcases eq_or_ne n 0 with rfl | hn
  · rw [logDeriv_const_quot
      (g := fun z : ℂ => Complex.sin ((z + (0:ℝ) * Complex.I - ((0:ℤ):ℂ) * (t * Complex.I)) / 2))
      (by fun_prop) 1 (fun z => by push_cast; ring_nf)]
    simp
  · have hn' : (n:ℝ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast hn) ht.ne'
    set p : ℂ := ((x:ℂ) + (0:ℝ) * Complex.I + n * (t * Complex.I)) / 2 with hp
    set q : ℂ := ((x:ℂ) + (0:ℝ) * Complex.I - n * (t * Complex.I)) / 2 with hq
    have h1 : HasDerivAt (fun z : ℂ => Complex.sin ((z + (0:ℝ) * Complex.I + n * (t * Complex.I)) / 2))
        (Complex.cos p * (1/2)) (x:ℂ) :=
      ((((hasDerivAt_id (x:ℂ)).add_const _).add_const _).div_const 2).csin
    have h2 : HasDerivAt (fun z : ℂ => Complex.sin ((z + (0:ℝ) * Complex.I - n * (t * Complex.I)) / 2))
        (Complex.cos q * (1/2)) (x:ℂ) :=
      ((((hasDerivAt_id (x:ℂ)).add_const _).sub_const _).div_const 2).csin
    have hD : 0 < Real.cosh (n*t) - Real.cos x :=
      sub_pos.2 ((Real.cos_le_one x).trans_lt (Real.one_lt_cosh.2 hn'))
    have hD' : (Complex.cosh (n*t) - Complex.cos x) ≠ 0 := by
      have : ((Real.cosh (n*t) - Real.cos x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      push_cast at this; exact this
    have hprod : 2 * (Complex.sin p * Complex.sin q) = Complex.cosh (n*t) - Complex.cos x := by
      have e1 := Complex.cos_add p q
      have e2 := Complex.cos_sub p q
      rw [show p + q = x by rw [hp, hq]; push_cast; ring] at e1
      rw [show p - q = (n*t : ℂ) * Complex.I by rw [hp, hq]; ring, Complex.cos_mul_I] at e2
      rw [e1, e2]; ring
    have hs : Complex.sin p * Complex.sin q ≠ 0 := by
      intro h; rw [h, mul_zero] at hprod; exact hD' hprod.symm
    have hnum : Complex.cos p * (1/2) * Complex.sin q - Complex.sin p * (Complex.cos q * (1/2)) =
        -(Complex.sinh (n*t) * Complex.I) / 2 := by
      have e2 := Complex.sin_sub p q
      rw [show p - q = (n*t : ℂ) * Complex.I by rw [hp, hq]; ring, Complex.sin_mul_I] at e2
      linear_combination ((1:ℂ)/2) * e2
    have e : logDeriv (fun z : ℂ => Complex.sin ((z + (0:ℝ) * Complex.I + n * (t * Complex.I)) / 2) /
        Complex.sin ((z + (0:ℝ) * Complex.I - n * (t * Complex.I)) / 2)) x =
        -(Complex.sinh (n*t) * Complex.I) / (Complex.cosh (n*t) - Complex.cos x) := by
      refine (logDeriv_quot h1 h2 (left_ne_zero_of_mul hs) (right_ne_zero_of_mul hs)).trans ?_
      change (Complex.cos p * (1/2) * Complex.sin q - Complex.sin p * (Complex.cos q * (1/2))) /
        (Complex.sin p * Complex.sin q) = _
      rw [hnum, ← hprod, div_div]
    rw [e]
    push_cast
    field_simp

/-- Δ < 1: (7.4).  For φ ∈ πℤ and θ = φ + nπα the kernel is sin θ/(2π(cosh x - cos θ)), and zero
at zero angle. -/
theorem aLog_plane (α : ℝ) (n m : ℤ) (x : ℝ) :
    aLog (fun w => Complex.sinh (w / 2)) ((Real.pi * α : ℝ) * Complex.I) n (m * Real.pi) x =
      ((Real.sin (m * Real.pi + n * (Real.pi * α)) /
        (2 * Real.pi * (Real.cosh x - Real.cos (m * Real.pi + n * (Real.pi * α)))) : ℝ) : ℂ) := by
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set θ : ℝ := m * Real.pi + n * (Real.pi * α) with hθ
  unfold aLog
  -- the second factor is a sign times ϕ(z - iθ)
  have hsign : ∀ w : ℂ, Complex.sinh (w + ((m * Real.pi : ℝ) : ℂ) * Complex.I) =
      Complex.cos ((m * Real.pi : ℝ) : ℂ) * Complex.sinh w := by
    intro w
    have : Complex.sin ((m * Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_int_mul_pi]; rfl
    rw [Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, this]; ring
  set κ : ℂ := Complex.cos ((m * Real.pi : ℝ) : ℂ) with hκ
  have hκ2 : κ * κ = 1 := by
    have h1 : Complex.sin ((m * Real.pi : ℝ) : ℂ) = 0 := by
      rw [← Complex.ofReal_sin, Real.sin_int_mul_pi]; rfl
    have h2 := Complex.sin_sq_add_cos_sq ((m * Real.pi : ℝ) : ℂ)
    rw [h1] at h2; rw [hκ]; linear_combination h2
  have hκ0 : κ ≠ 0 := left_ne_zero_of_mul (hκ2 ▸ one_ne_zero)
  have e1 : ∀ z : ℂ, (z + ((m * Real.pi : ℝ) : ℂ) * Complex.I + n * ((Real.pi * α : ℝ) * Complex.I)) / 2 =
      (z + θ * Complex.I) / 2 := fun z => by rw [hθ]; push_cast; ring
  have e2 : ∀ z : ℂ, (z + ((m * Real.pi : ℝ) : ℂ) * Complex.I - n * ((Real.pi * α : ℝ) * Complex.I)) / 2 =
      (z - θ * Complex.I) / 2 + ((m * Real.pi : ℝ) : ℂ) * Complex.I := fun z => by
    rw [hθ]; push_cast; ring
  simp only [e1, e2, hsign]
  by_cases hz : Real.sin θ = 0 ∧ Real.cos θ = 1
  · -- zero angle
    have h3 : ∀ z : ℂ, Complex.sinh ((z + θ * Complex.I) / 2) =
        κ * (κ * Complex.sinh ((z - θ * Complex.I) / 2)) := by
      intro z
      have h4 : (z + θ * Complex.I) / 2 = (z - θ * Complex.I) / 2 + θ * Complex.I := by ring
      have h6 : ∀ S : ℂ, κ * (κ * S) = S := fun S => by rw [← mul_assoc, hκ2, one_mul]
      rw [h4, Complex.sinh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_sin,
        ← Complex.ofReal_cos, hz.1, hz.2, h6]
      push_cast; ring
    have h5 : Continuous fun z : ℂ => κ * Complex.sinh ((z - θ * Complex.I) / 2) := by fun_prop
    rw [logDeriv_const_quot h5 κ h3, hz.1]
    simp
  · set p : ℂ := ((x:ℂ) + θ * Complex.I) / 2 with hp
    set q : ℂ := ((x:ℂ) - θ * Complex.I) / 2 with hq
    have h1 : HasDerivAt (fun z : ℂ => Complex.sinh ((z + θ * Complex.I) / 2))
        (Complex.cosh p * (1/2)) (x:ℂ) :=
      (((hasDerivAt_id (x:ℂ)).add_const _).div_const 2).csinh
    have h2 : HasDerivAt (fun z : ℂ => κ * Complex.sinh ((z - θ * Complex.I) / 2))
        (κ * (Complex.cosh q * (1/2))) (x:ℂ) :=
      ((((hasDerivAt_id (x:ℂ)).sub_const _).div_const 2).csinh).const_mul κ
    have hc1 : Real.cos θ ≠ 1 := fun h => hz ⟨by
      have := Real.sin_sq_add_cos_sq θ
      rw [h] at this
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith), h⟩
    have hD : 0 < Real.cosh x - Real.cos θ :=
      sub_pos.2 ((lt_of_le_of_ne (Real.cos_le_one θ) hc1).trans_le (Real.one_le_cosh x))
    have hD' : (Complex.cosh x - Complex.cos θ) ≠ 0 := by
      have : ((Real.cosh x - Real.cos θ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
      push_cast at this; exact this
    have hprod : 2 * (Complex.sinh p * Complex.sinh q) = Complex.cosh x - Complex.cos θ := by
      have a1 := Complex.cosh_add p q
      have a2 := Complex.cosh_sub p q
      rw [show p + q = x by rw [hp, hq]; ring] at a1
      rw [show p - q = (θ:ℂ) * Complex.I by rw [hp, hq]; ring, Complex.cosh_mul_I] at a2
      rw [a1, a2]; ring
    have hs : Complex.sinh p * Complex.sinh q ≠ 0 := by
      intro h; rw [h, mul_zero] at hprod; exact hD' hprod.symm
    have hnum : Complex.sinh p * Complex.cosh q - Complex.cosh p * Complex.sinh q =
        Complex.sin θ * Complex.I := by
      have a2 := Complex.sinh_sub p q
      rw [show p - q = (θ:ℂ) * Complex.I by rw [hp, hq]; ring, Complex.sinh_mul_I] at a2
      rw [a2]
    have e : logDeriv (fun z : ℂ => Complex.sinh ((z + θ * Complex.I) / 2) /
        (κ * Complex.sinh ((z - θ * Complex.I) / 2))) x =
        -(Complex.sin θ * Complex.I) / (Complex.cosh x - Complex.cos θ) := by
      have hs1 := left_ne_zero_of_mul hs
      have hs2 := right_ne_zero_of_mul hs
      refine (logDeriv_quot h1 h2 hs1 (mul_ne_zero hκ0 hs2)).trans ?_
      change (Complex.cosh p * (1/2) * (κ * Complex.sinh q) -
        Complex.sinh p * (κ * (Complex.cosh q * (1/2)))) / (Complex.sinh p * (κ * Complex.sinh q)) = _
      rw [← hnum, ← hprod]
      generalize Complex.sinh p = a at hs1 ⊢
      generalize Complex.sinh q = b at hs2 ⊢
      field_simp
      ring
    rw [e]
    push_cast
    field_simp

/-- The scattering kernel of two strings from the double product: for x away from the zeros of the
factors, -(2πi)⁻¹ times the logarithmic derivative of the product over the members equals
Σ_l w_{m,l} a(n - m + 2l, φ; x). -/
theorem kernel_of_product {ϕ : ℂ → ℂ} (hd : Differentiable ℂ ϕ) (η : ℂ) (φ : ℝ) {n m : ℕ}
    (hm : 1 ≤ m) {x : ℝ} (hx : ∀ l : ℤ, ϕ (x + φ * Complex.I + l * η) ≠ 0) :
    -(1 / (2 * Real.pi * Complex.I)) *
      logDeriv (fun z => ∏ k ∈ range m, ∏ r ∈ range n,
        (ϕ (z + φ * Complex.I + ((2*(r+1) - 2*(k+1) - n + m + 2 : ℤ) : ℂ) * η) /
          ϕ (z + φ * Complex.I + ((2*(r+1) - 2*(k+1) - n + m - 2 : ℤ) : ℂ) * η))) x =
      ∑ l ∈ range (m+1), (w m l : ℂ) * aLog ϕ η (n - m + 2*l) φ x := by
  rw [pair_factor hd η _ hm hx, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hD := diff_shift hd η (φ * Complex.I)
  have e : ∀ z : ℂ, z + φ * Complex.I - ((n - m + 2*l : ℤ) : ℂ) * η =
      z + φ * Complex.I + ((-(n - m + 2*l) : ℤ) : ℂ) * η := fun z => by push_cast; ring
  unfold aLog
  simp only [e]
  rw [logDeriv_fun_div (x:ℂ) (hx _) (hx _) (hD _ _) (hD _ _)]
  ring

#print axioms aLog_line
#print axioms aLog_circle
#print axioms aLog_plane
#print axioms kernel_of_product
#print axioms pair_factor
#print axioms cancel
#print axioms sum_w
end XXZ.AnnalsGibbs.TBA.Scat
end
