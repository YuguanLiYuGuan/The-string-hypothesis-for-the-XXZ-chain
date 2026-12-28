import AnnalsGibbs.ClaudeTBARaw
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
The algebra behind the linear terminal equation in the proof of Proposition 5.6 (12_endpoints.tex:145-210).

1. The product F(r) = ∏_{j<s} φ(r + (2j+1-s)η) over a period is proportional to sinh(s(r + (s-1)η)/2), so F'/F = 𝒥.
2. In a commutative ring the three-term relation (3.24) on an orbit y + ℤη, with units 𝒯_1, represents every 𝒯_D as a
determinant of two solutions of a recursion of second order.  This gives (3.21) for all v, and (4.29) for all v from the
relation for 𝒯_{s+1}, also if the coefficient of 𝒯_1 depends on the point.
3. The relations with the extra site, (3.24) with the multiplier φ(r-(D-1)η-ε)/φ(r-(D-1)η) and the relation for 𝒯_{s+1} with
the ratio R(r,ε) and the two end weights, are differentiated at ε = 0 for the sources z and -z.  In the difference δ_* the
derivatives of the multiplier and of R cancel, and 𝒯_D + e δ_*𝒯_D satisfies (3.24) and (3.21) in ℂ[e]/(e²).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane

namespace Term

/-! ### The product over a period -/

/-- F(r) = ∏_{j=0}^{s-1} φ(r + (2j+1-s)η). -/
def FF (s : ℕ) (η r : ℂ) : ℂ := ∏ j ∈ Finset.range s, Raw.phiH (r + (2 * (j:ℂ) + 1 - s) * η)

/-- 𝒥(r) = (s/2) coth(s(r + (s-1)η)/2). -/
def JJ (s : ℕ) (η r : ℂ) : ℂ :=
  s / 2 * (Complex.cosh (s * (r + (s - 1) * η) / 2) / Complex.sinh (s * (r + (s - 1) * η) / 2))

theorem phiH_exp (w : ℂ) : Raw.phiH w = Complex.exp (-w/2) / 2 * (Complex.exp w - 1) := by
  have h : Complex.exp w = Complex.exp (w/2) * Complex.exp (w/2) := by rw [← Complex.exp_add, add_halves]
  have h1 : Complex.exp (-w/2) * Complex.exp (w/2) = 1 := by
    rw [← Complex.exp_add, show -w/2 + w/2 = 0 by ring, Complex.exp_zero]
  unfold Raw.phiH Complex.sinh
  rw [h, show -(w/2) = -w/2 by ring]
  linear_combination (-(1/2) * Complex.exp (w/2)) * h1

theorem sum_edges (s : ℕ) : ∑ j ∈ Finset.range s, (2 * (j:ℂ) + 1 - s) = 0 := by
  have h : ∀ n : ℕ, ∑ j ∈ Finset.range n, (2 * (j:ℂ) + 1) = (n:ℂ)^2 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

/-- F is proportional to sinh(s(r + (s-1)η)/2), since e^{2η} has order s. -/
theorem FF_eq {s : ℕ} (hs : 0 < s) {η : ℂ} (h : IsPrimitiveRoot (Complex.exp (2 * η)) s) (r : ℂ) :
    FF s η r = (-1) ^ (s+1) * (2 / 2 ^ s * Complex.exp (s * (s - 1) * η / 2)) * Complex.sinh (s * (r + (s - 1) * η) / 2) := by
  set X := Complex.exp (r + (1 - s) * η) with hX
  have e1 : ∀ j ∈ Finset.range s, Raw.phiH (r + (2 * (j:ℂ) + 1 - s) * η) =
      Complex.exp (-(r + (2 * (j:ℂ) + 1 - s) * η)/2) / 2 * (-1) * (1 - Complex.exp (2 * η) ^ j * X) := fun j _ => by
    rw [phiH_exp, hX, ← Complex.exp_nat_mul, ← Complex.exp_add,
      show (j:ℂ) * (2 * η) + (r + (1 - s) * η) = r + (2 * (j:ℂ) + 1 - s) * η by ring]
    ring
  have e2 : ∏ j ∈ Finset.range s, (1 - Complex.exp (2 * η) ^ j * X) = 1 - X ^ s := by
    have h1 := h.pow_sub_pow_eq_prod_sub_mul 1 X hs
    rw [one_pow] at h1
    rw [h1]
    refine Finset.prod_nbij (fun j => Complex.exp (2 * η) ^ j) (fun j _ => ?_) (fun i hi j hj hij => ?_) (fun ξ hξ => ?_)
      fun _ _ => rfl
    · rw [Polynomial.mem_nthRootsFinset hs, ← pow_mul, mul_comm j s, pow_mul, h.pow_eq_one, one_pow]
    · exact h.pow_inj (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij
    · haveI : NeZero s := ⟨hs.ne'⟩
      obtain ⟨i, hi, e⟩ := h.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hs 1).1 hξ)
      exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), e⟩
  have e3 : ∏ j ∈ Finset.range s, Complex.exp (-(r + (2 * (j:ℂ) + 1 - s) * η)/2) = Complex.exp (-(s * r)/2) := by
    rw [← Complex.exp_sum]
    congr 1
    have h1 : ∀ j ∈ Finset.range s, -(r + (2 * (j:ℂ) + 1 - s) * η)/2 = -r/2 + (2 * (j:ℂ) + 1 - s) * (-η/2) := fun j _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.sum_mul, sum_edges, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  have e4 : X ^ s = Complex.exp (s * (r + (s - 1) * η)) := by
    have h1 : Complex.exp (2 * η) ^ (s * (s - 1)) = 1 := by rw [pow_mul, h.pow_eq_one, one_pow]
    rw [hX, ← Complex.exp_nat_mul]
    have h2 : (s:ℂ) * (r + (s - 1) * η) = s * (r + (1 - s) * η) + ((s * (s - 1) : ℕ) : ℂ) * (2 * η) := by
      rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ s from hs)]; push_cast; ring
    rw [h2, Complex.exp_add, Complex.exp_nat_mul _ (s * (s - 1)), h1, mul_one]
  unfold FF
  rw [Finset.prod_congr rfl e1, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_div_distrib, e2, e3, e4,
    Finset.prod_const, Finset.prod_const, Finset.card_range]
  set S := (s:ℂ) * (r + (s - 1) * η) with hS
  have h5 : Complex.exp S = Complex.exp (S/2) * Complex.exp (S/2) := by rw [← Complex.exp_add, add_halves]
  have h6 : Complex.exp (S/2) * Complex.exp (-(S/2)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h7 : Complex.exp (-(s * r)/2) * Complex.exp (S/2) = Complex.exp (s * (s - 1) * η / 2) := by
    rw [← Complex.exp_add]; congr 1; rw [hS]; ring
  rw [← h7, h5]
  unfold Complex.sinh
  have h8 : (2:ℂ) ^ s ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  rw [pow_succ]
  linear_combination (-(-1:ℂ)^s) * h6

/-! ### The determinant relations on an orbit -/

/-- Values t_D(m) = 𝒯_D(y + mη) in a commutative ring, t_0 = 0, with units t_1(m), that satisfy the three-term relation (3.24). -/
structure Orbit {R : Type*} [CommRing R] (t : ℕ → ℤ → R) : Prop where
  zero : ∀ m, t 0 m = 0
  unit : ∀ m, IsUnit (t 1 m)
  three : ∀ D : ℕ, 2 ≤ D → ∀ m : ℤ, t D (m - 1) * t 2 (m + D - 1) = t (D+1) m * t 1 (m + D - 2) + t (D-1) (m - 2) * t 1 (m + D)

section Ring
variable {R : Type*} [CommRing R]

/-- The solution of h_n X_{n+2} = w_n X_{n+1} - h_{n+1} X_n with X_0 = a, X_1 = b. -/
def rsol (h w : ℕ → R) (a b : R) : ℕ → R
  | 0 => a
  | 1 => b
  | (n+2) => Ring.inverse (h n) * (w n * rsol h w a b (n+1) - h (n+1) * rsol h w a b n)

theorem rsol_rec {h w : ℕ → R} (hh : ∀ n, IsUnit (h n)) (a b : R) (n : ℕ) :
    h n * rsol h w a b (n+2) = w n * rsol h w a b (n+1) - h (n+1) * rsol h w a b n := by
  rw [rsol, ← mul_assoc, Ring.mul_inverse_cancel _ (hh n), one_mul]

/-- X_i Y_j - X_j Y_i for the solutions with (X_0,X_1) = (h_0,0) and (Y_0,Y_1) = (0,1). -/
def rdet (h w : ℕ → R) (i j : ℕ) : R :=
  rsol h w (h 0) 0 i * rsol h w 0 1 j - rsol h w (h 0) 0 j * rsol h w 0 1 i

variable {h w : ℕ → R} (hh : ∀ n, IsUnit (h n))

theorem rdet_self (i : ℕ) : rdet h w i i = 0 := by unfold rdet; ring

include hh

theorem rdet_upper (i n : ℕ) : h n * rdet h w i (n+2) = w n * rdet h w i (n+1) - h (n+1) * rdet h w i n := by
  have h1 := rsol_rec (w := w) hh (h 0) 0 n
  have h2 := rsol_rec (w := w) hh 0 1 n
  unfold rdet
  linear_combination rsol h w (h 0) 0 i * h2 - rsol h w 0 1 i * h1

theorem rdet_lower (n j : ℕ) : h n * rdet h w (n+2) j = w n * rdet h w (n+1) j - h (n+1) * rdet h w n j := by
  have h1 := rsol_rec (w := w) hh (h 0) 0 n
  have h2 := rsol_rec (w := w) hh 0 1 n
  unfold rdet
  linear_combination rsol h w 0 1 j * h1 - rsol h w (h 0) 0 j * h2

theorem rdet_succ (n : ℕ) : rdet h w n (n+1) = h n := by
  induction n with
  | zero => simp [rdet, rsol]
  | succ n ih =>
    refine (hh n).mul_left_cancel ?_
    have h1 := rdet_upper (w := w) hh (n+1) n
    have h2 : rdet h w (n+1) n = - rdet h w n (n+1) := by unfold rdet; ring
    rw [rdet_self, h2, ih] at h1
    rw [show n + 1 + 1 = n + 2 by omega, h1]; ring

end Ring

namespace Orbit
variable {R : Type*} [CommRing R] {t : ℕ → ℤ → R} (H : Orbit t)
include H

/-- t_k(m + 2i + k) is the determinant of the segment from i to i + k. -/
theorem eq_det (m : ℤ) (k : ℕ) : ∀ i : ℕ, t k (m + 2 * i + k) =
    rdet (fun n => t 1 (m + 2 * n + 1)) (fun n => t 2 (m + 2 * n + 2)) i (i + k) := by
  have hh : ∀ n : ℕ, IsUnit ((fun n : ℕ => t 1 (m + 2 * n + 1)) n) := fun n => H.unit _
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro i
    rcases k with _ | _ | k
    · rw [H.zero, Nat.add_zero, rdet_self]
    · rw [rdet_succ hh]; push_cast; ring_nf
    · refine (hh (i + k)).mul_left_cancel ?_
      have r := rdet_upper (w := fun n => t 2 (m + 2 * n + 2)) hh i (i + k)
      rw [show i + (k + 1 + 1) = i + k + 2 by omega, r, show i + k + 1 = i + (k + 1) by omega, ← ih (k+1) (by omega) i,
        ← ih k (by omega) i]
      beta_reduce
      rcases k with _ | k
      · rw [H.zero, mul_zero, sub_zero, mul_comm]; push_cast; ring_nf
      · have h3 := H.three (k+1+1) (by omega) (m + 2 * i + (k+1+1+1:ℕ))
        rw [show k + 1 + 1 - 1 = k + 1 by omega,
          show m + 2 * (i:ℤ) + (k+1+1+1:ℕ) - 1 = m + 2 * i + (k+1+1:ℕ) by push_cast; ring,
          show m + 2 * (i:ℤ) + (k+1+1+1:ℕ) + (k+1+1:ℕ) - 1 = m + 2 * (i+(k+1):ℕ) + 2 by push_cast; ring,
          show m + 2 * (i:ℤ) + (k+1+1+1:ℕ) + (k+1+1:ℕ) - 2 = m + 2 * (i+(k+1):ℕ) + 1 by push_cast; ring,
          show m + 2 * (i:ℤ) + (k+1+1+1:ℕ) - 2 = m + 2 * i + (k+1:ℕ) by push_cast; ring,
          show m + 2 * (i:ℤ) + (k+1+1+1:ℕ) + (k+1+1:ℕ) = m + 2 * (i+(k+1+1):ℕ) + 1 by push_cast; ring] at h3
        linear_combination -h3

/-- **(3.21)** on the orbit, for 0 ≤ v ≤ D. -/
theorem plucker {D v : ℕ} (hv : v ≤ D) (m : ℤ) :
    t D (m + v) * t D (m - v) = t (D+v) m * t (D-v) m + t v (m + D) * t v (m - D) := by
  have e := H.eq_det (m - D - v)
  have e1 := e D v
  have e2 := e D 0
  have e3 := e (D+v) 0
  have e4 := e (D-v) v
  have e5 := e v D
  have e6 := e v 0
  have c : ((D - v : ℕ) : ℤ) = D - v := by push_cast [hv]; ring
  rw [show m - D - v + 2 * (v:ℤ) + D = m + v by ring] at e1
  rw [show m - D - v + 2 * ((0:ℕ):ℤ) + D = m - v by push_cast; ring] at e2
  rw [show m - D - v + 2 * ((0:ℕ):ℤ) + (D+v:ℕ) = m by push_cast; ring] at e3
  rw [show m - D - v + 2 * (v:ℤ) + (D-v:ℕ) = m by rw [c]; ring, show v + (D - v) = D by omega] at e4
  rw [show m - D - v + 2 * (D:ℤ) + v = m + D by ring] at e5
  rw [show m - D - v + 2 * ((0:ℕ):ℤ) + v = m - D by push_cast; ring] at e6
  rw [e1, e2, e3, e4, e5, e6, zero_add, zero_add, zero_add, add_comm v D]
  unfold rdet
  ring

/-- **(4.29)** on the orbit with a coefficient that depends on the point: from t_{s+1}(m) = t_{s-1}(m) + κ(m) t_1(m+s) and the
period 2s of t_1 and t_2.  The coefficient for the length v is taken at the middle of the segment of length s + 1 that
starts at the same edge as the segment of length s + v. -/
theorem closure {s : ℕ} (hs : 1 ≤ s) (p1 : ∀ m, t 1 (m + 2 * s) = t 1 m) (p2 : ∀ m, t 2 (m + 2 * s) = t 2 m) {κ : ℤ → R}
    (h1 : ∀ m, t (s+1) m = t (s-1) m + κ m * t 1 (m + s)) {v : ℕ} (hv : v ≤ s) (m : ℤ) :
    t (s+v) m = t (s-v) m + κ (m - v + 1) * t v (m + s) := by
  set m₀ : ℤ := m - s - v with hm₀
  set h : ℕ → R := fun n => t 1 (m₀ + 2 * n + 1) with hh'
  set w : ℕ → R := fun n => t 2 (m₀ + 2 * n + 2) with hw'
  have hh : ∀ n : ℕ, IsUnit (h n) := fun n => H.unit _
  have e : ∀ k i : ℕ, t k (m₀ + 2 * i + k) = rdet h w i (i + k) := H.eq_det m₀
  have key : ∀ v : ℕ, v ≤ s → rdet h w 0 (s+v) = rdet h w v s + κ (m₀ + s + 1) * rdet h w s (s+v) := by
    intro v
    induction v using Nat.strong_induction_on with
    | _ v ih =>
      intro hv
      rcases v with _ | _ | v
      · rw [Nat.add_zero, rdet_self, mul_zero, add_zero]
      · have a := h1 (m₀ + s + 1)
        have b1 := e (s+1) 0
        have b2 := e (s-1) 1
        have b3 := e 1 s
        rw [show m₀ + 2 * ((0:ℕ):ℤ) + (s+1:ℕ) = m₀ + s + 1 by push_cast; ring, zero_add] at b1
        rw [show m₀ + 2 * ((1:ℕ):ℤ) + (s-1:ℕ) = m₀ + s + 1 by push_cast [hs]; ring, show 1 + (s - 1) = s by omega] at b2
        rw [show m₀ + 2 * (s:ℤ) + (1:ℕ) = m₀ + s + 1 + s by push_cast; ring] at b3
        rw [b1, b2, b3] at a
        exact a
      · have a1 := ih (v+1) (by omega) (by omega)
        have a2 := ih v (by omega) (by omega)
        have q1 : h (s+v) = h v := by
          rw [hh']; beta_reduce; rw [← p1 (m₀ + 2 * (v:ℤ) + 1)]; congr 1; push_cast; ring
        have q2 : h (s+v+1) = h (v+1) := by
          rw [hh']; beta_reduce; rw [← p1 (m₀ + 2 * ((v+1:ℕ):ℤ) + 1)]; congr 1; push_cast; ring
        have q3 : w (s+v) = w v := by
          rw [hw']; beta_reduce; rw [← p2 (m₀ + 2 * (v:ℤ) + 2)]; congr 1; push_cast; ring
        have r1 := rdet_upper (w := w) hh 0 (s+v)
        have r2 := rdet_upper (w := w) hh s (s+v)
        have r3 := rdet_lower (w := w) hh v s
        refine (hh (s+v)).mul_left_cancel ?_
        rw [show s + (v + 1 + 1) = s + v + 2 by omega, show v + 1 + 1 = v + 2 by omega]
        rw [show s + (v + 1) = s + v + 1 by omega] at a1
        rw [← q1, ← q2, ← q3] at r3
        linear_combination r1 - r3 - κ (m₀ + s + 1) * r2 + w (s+v) * a1 - h (s+v+1) * a2
  have k := key v hv
  have b1 := e (s+v) 0
  have b2 := e (s-v) v
  have b3 := e v s
  rw [show m₀ + 2 * ((0:ℕ):ℤ) + (s+v:ℕ) = m by rw [hm₀]; push_cast; ring, zero_add] at b1
  rw [show m₀ + 2 * (v:ℤ) + (s-v:ℕ) = m by rw [hm₀]; push_cast [hv]; ring, show v + (s - v) = s by omega] at b2
  rw [show m₀ + 2 * (s:ℤ) + (v:ℕ) = m + s by rw [hm₀]; ring] at b3
  rw [b1, b2, b3, k, show m₀ + s + 1 = m - v + 1 by rw [hm₀]; ring]

end Orbit

/-! ### The odd variation at ε = 0 -/

theorem phiH_deriv (w : ℂ) : HasDerivAt Raw.phiH (Complex.cosh (w/2) / 2) w := by
  have h : HasDerivAt (fun w : ℂ => Complex.sinh (w/2)) (Complex.cosh (w/2) * (1/2)) w :=
    HasDerivAt.csinh ((hasDerivAt_id' w).div_const 2)
  exact h.congr_deriv (by ring)

theorem phiH_diff' : Differentiable ℂ Raw.phiH := fun w => (phiH_deriv w).differentiableAt

theorem FF_diff (s : ℕ) (η : ℂ) : Differentiable ℂ (FF s η) := by
  unfold FF
  exact Differentiable.fun_finsetProd fun j _ => phiH_diff'.comp (differentiable_id.add_const _)

/-- F'/F = (s/2) coth(s(r + (s-1)η)/2). -/
theorem FF_logDeriv {s : ℕ} (hs : 0 < s) {η : ℂ} (h : IsPrimitiveRoot (Complex.exp (2 * η)) s) {r : ℂ} (hr : FF s η r ≠ 0) :
    HasDerivAt (FF s η) (JJ s η r * FF s η r) r ∧ logDeriv (FF s η) r = JJ s η r := by
  set c : ℂ := (-1) ^ (s+1) * (2 / 2 ^ s * Complex.exp (s * (s - 1) * η / 2)) with hc
  have e : FF s η = fun r => c * Complex.sinh (s * (r + (s - 1) * η) / 2) := funext (FF_eq hs h)
  have hS : Complex.sinh (s * (r + (s - 1) * η) / 2) ≠ 0 := fun h0 => hr (by rw [e]; beta_reduce; rw [h0, mul_zero])
  have h1 : HasDerivAt (fun r : ℂ => (s:ℂ) * (r + (s - 1) * η) / 2) (s / 2) r := by
    have := (((hasDerivAt_id r).add_const ((s - 1) * η)).const_mul (s:ℂ)).div_const 2
    exact this.congr_deriv (by ring)
  have h2 : HasDerivAt (FF s η) (JJ s η r * FF s η r) r := by
    have h3 := ((Complex.hasDerivAt_sinh _).comp r h1).const_mul c
    rw [e]
    refine h3.congr_deriv ?_
    unfold JJ
    field_simp
  exact ⟨h2, by rw [logDeriv_apply, h2.deriv, mul_div_assoc, div_self hr, mul_one]⟩

/-- The ratio φ(r - ε)/φ(r). -/
def mulR (r ε : ℂ) : ℂ := Raw.phiH (r - ε) / Raw.phiH r

theorem mulR_zero {r : ℂ} (h : Raw.phiH r ≠ 0) : mulR r 0 = 1 := by unfold mulR; rw [sub_zero, div_self h]

theorem mulR_diff (r : ℂ) : DifferentiableAt ℂ (mulR r) 0 :=
  ((phiH_diff' _).comp (0:ℂ) ((differentiableAt_const r).sub differentiableAt_id)).div_const _

/-- The coefficient e^{-γ} + e^{γ} F(r - ε)/F(r) of 𝒯_1(y + sη). -/
def endW (s : ℕ) (η γ r ε : ℂ) : ℂ := Complex.exp (-γ) + Complex.exp γ * (FF s η (r - ε) / FF s η r)

theorem endW_deriv {s : ℕ} (hs : 0 < s) {η : ℂ} (h : IsPrimitiveRoot (Complex.exp (2 * η)) s) {r : ℂ} (hr : FF s η r ≠ 0)
    (γ : ℂ) :
    HasDerivAt (endW s η γ r) (-(Complex.exp γ * JJ s η r)) 0 := by
  have h1 : HasDerivAt (fun ε : ℂ => r - ε) (-1) 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_sub r
  have h2 : HasDerivAt (FF s η) (JJ s η r * FF s η r) (r - 0) := by rw [sub_zero]; exact (FF_logDeriv hs h hr).1
  have h3 := (((h2.comp (0:ℂ) h1).div_const (FF s η r)).const_mul (Complex.exp γ)).const_add (Complex.exp (-γ))
  refine h3.congr_deriv ?_
  field_simp

theorem endW_zero {s : ℕ} {η r : ℂ} (hr : FF s η r ≠ 0) (γ : ℂ) : endW s η γ r 0 = 2 * Complex.cosh γ := by
  unfold endW Complex.cosh; rw [sub_zero, div_self hr]; ring

/-- The part of the coefficient that is odd in the source has the derivative -2 sinh(γ) 𝒥(r). -/
theorem endW_odd {s : ℕ} (hs : 0 < s) {η : ℂ} (h : IsPrimitiveRoot (Complex.exp (2 * η)) s) {r : ℂ} (hr : FF s η r ≠ 0) (γ : ℂ) :
    deriv (endW s η γ r) 0 - deriv (endW s η (-γ) r) 0 = -2 * Complex.sinh γ * JJ s η r := by
  rw [(endW_deriv hs h hr γ).deriv, (endW_deriv hs h hr (-γ)).deriv]
  unfold Complex.sinh; ring

/-- Identities for the scalar functions 𝒯_D(y;ε) at one value of the source, on a set S that is invariant under translations
by η: they are differentiable in ε at 0, equal to T_D at ε = 0, and satisfy (3.24) with the multiplier φ(r-(D-1)η-ε)/φ(r-(D-1)η),
r = w - y, and the relation for 𝒯_{s+1} with the two end weights. -/
structure Branch (s : ℕ) (η γ w εs : ℂ) (T : ℕ → ℂ → ℂ) (P : ℕ → ℂ → ℂ → ℂ) (S : Set ℂ) : Prop where
  shift : ∀ y ∈ S, ∀ m : ℤ, y + m * η ∈ S
  good : ∀ y ∈ S, Raw.phiH (w - y) ≠ 0
  diff : ∀ D, 1 ≤ D → ∀ y ∈ S, DifferentiableAt ℂ (fun ε => P D ε y) 0
  zero : ∀ D, 1 ≤ D → ∀ y ∈ S, P D 0 y = T D y
  first : ∀ y ∈ S, ∀ ε, P 1 ε y = T 1 y
  three : ∀ D, 2 ≤ D → ∀ y ∈ S, ∀ᶠ ε in 𝓝 0, P D ε (y - η) * P 2 ε (y + (D - 1) * η) =
    P (D+1) ε y * P 1 ε (y + (D - 2) * η) + mulR (w - y - (D - 1) * η) ε * P (D-1) ε (y - 2 * η) * P 1 ε (y + D * η)
  last : ∀ y ∈ S, ∀ᶠ ε in 𝓝 0, P (s+1) ε y = mulR (w - y + (s - 1) * η) ε * P (s-1) ε y +
    εs * endW s η γ (w - y) ε * T 1 (y + s * η)

/-- δ_*𝒯_D = [ε](𝒯_D(ε,z) - 𝒯_D(ε,-z)). -/
def odd (P Q : ℕ → ℂ → ℂ → ℂ) (D : ℕ) (y : ℂ) : ℂ := deriv (fun ε => P D ε y) 0 - deriv (fun ε => Q D ε y) 0

/-- 𝒯_D + e δ𝒯_D at the point y + mη, e² = 0, for D ≥ 1. -/
def dual (η : ℂ) (T dT : ℕ → ℂ → ℂ) (y : ℂ) (D : ℕ) (m : ℤ) : DualNumber ℂ :=
  if D = 0 then 0 else TrivSqZeroExt.inl (T D (y + m * η)) + TrivSqZeroExt.inr (dT D (y + m * η))

namespace Branch
variable {s : ℕ} {η γ w εs : ℂ} {T : ℕ → ℂ → ℂ} {P Q : ℕ → ℂ → ℂ → ℂ} {S : Set ℂ}
  (HP : Branch s η γ w εs T P S) (HQ : Branch s η (-γ) w εs T Q S)

theorem shift' (HP : Branch s η γ w εs T P S) {y : ℂ} (hy : y ∈ S) (c : ℂ) (m : ℤ) (h : c = m * η) : y + c ∈ S := by
  rw [h]; exact HP.shift y hy m

theorem good' (HP : Branch s η γ w εs T P S) {y : ℂ} (hy : y ∈ S) (c : ℂ) (m : ℤ) (h : c = m * η) : Raw.phiH (w - y + c) ≠ 0 := by
  have h1 := HP.good _ (HP.shift y hy (-m))
  rw [show w - y + c = w - (y + (-m : ℤ) * η) by rw [h]; push_cast; ring]
  exact h1

theorem FF_ne (HP : Branch s η γ w εs T P S) {y : ℂ} (hy : y ∈ S) : FF s η (w - y) ≠ 0 := by
  unfold FF
  exact Finset.prod_ne_zero_iff.2 fun j _ => HP.good' hy _ (2 * j + 1 - s) (by push_cast; ring)

/-- The derivative at ε = 0 of the three-term relation. -/
theorem three_deriv (HP : Branch s η γ w εs T P S) {D : ℕ} (hD : 2 ≤ D) {y : ℂ} (hy : y ∈ S) :
    deriv (fun ε => P D ε (y - η)) 0 * T 2 (y + (D - 1) * η) + T D (y - η) * deriv (fun ε => P 2 ε (y + (D - 1) * η)) 0 =
      deriv (fun ε => P (D+1) ε y) 0 * T 1 (y + (D - 2) * η) + deriv (mulR (w - y - (D - 1) * η)) 0 *
        T (D-1) (y - 2 * η) * T 1 (y + D * η) + deriv (fun ε => P (D-1) ε (y - 2 * η)) 0 * T 1 (y + D * η) := by
  have m1 : y - η ∈ S := by have := HP.shift' hy (-η) (-1) (by push_cast; ring); rwa [← sub_eq_add_neg] at this
  have m2 : y + (D - 1) * η ∈ S := HP.shift' hy _ (D - 1) (by push_cast; ring)
  have m3 : y + (D - 2) * η ∈ S := HP.shift' hy _ (D - 2) (by push_cast; ring)
  have m4 : y - 2 * η ∈ S := by
    have := HP.shift' hy (-2*η) (-2) (by push_cast; ring); rwa [show y + -2*η = y - 2*η by ring] at this
  have m5 : y + D * η ∈ S := HP.shift' hy _ D (by push_cast; ring)
  have g : Raw.phiH (w - y - (D - 1) * η) ≠ 0 := by
    have := HP.good' hy (-((D - 1) * η)) (-(D - 1)) (by push_cast; ring); rwa [← sub_eq_add_neg] at this
  have d1 := (HP.diff D (by omega) _ m1).hasDerivAt
  have d2 := (HP.diff 2 (by omega) _ m2).hasDerivAt
  have d3 := (HP.diff (D+1) (by omega) _ hy).hasDerivAt
  have d4 := (HP.diff (D-1) (by omega) _ m4).hasDerivAt
  have dM := (mulR_diff (w - y - (D - 1) * η)).hasDerivAt
  have e := HP.three D hD y hy
  simp only [HP.first _ m3, HP.first _ m5] at e
  have h1 := d1.mul d2
  have h2 := (d3.mul_const (T 1 (y + (D - 2) * η))).add ((dM.mul d4).mul_const (T 1 (y + D * η)))
  have h3 := (h2.congr_of_eventuallyEq e).unique h1
  rw [HP.zero D (by omega) _ m1, HP.zero 2 (by omega) _ m2, HP.zero (D-1) (by omega) _ m4, mulR_zero g] at h3
  linear_combination -h3

theorem three_zero (HP : Branch s η γ w εs T P S) {D : ℕ} (hD : 2 ≤ D) {y : ℂ} (hy : y ∈ S) :
    T D (y - η) * T 2 (y + (D - 1) * η) = T (D+1) y * T 1 (y + (D - 2) * η) + T (D-1) (y - 2 * η) * T 1 (y + D * η) := by
  have m1 : y - η ∈ S := by have := HP.shift' hy (-η) (-1) (by push_cast; ring); rwa [← sub_eq_add_neg] at this
  have m2 : y + (D - 1) * η ∈ S := HP.shift' hy _ (D - 1) (by push_cast; ring)
  have m3 : y + (D - 2) * η ∈ S := HP.shift' hy _ (D - 2) (by push_cast; ring)
  have m4 : y - 2 * η ∈ S := by
    have := HP.shift' hy (-2*η) (-2) (by push_cast; ring); rwa [show y + -2*η = y - 2*η by ring] at this
  have m5 : y + D * η ∈ S := HP.shift' hy _ D (by push_cast; ring)
  have g : Raw.phiH (w - y - (D - 1) * η) ≠ 0 := by
    have := HP.good' hy (-((D - 1) * η)) (-(D - 1)) (by push_cast; ring); rwa [← sub_eq_add_neg] at this
  have e := (HP.three D hD y hy).self_of_nhds
  rw [HP.zero D (by omega) _ m1, HP.zero 2 (by omega) _ m2, HP.zero (D+1) (by omega) _ hy, HP.zero 1 le_rfl _ m3,
    HP.zero (D-1) (by omega) _ m4, HP.zero 1 le_rfl _ m5, mulR_zero g, one_mul] at e
  exact e

theorem last_deriv (HP : Branch s η γ w εs T P S) (hs : 2 ≤ s) (hr : IsPrimitiveRoot (Complex.exp (2 * η)) s) {y : ℂ}
    (hy : y ∈ S) :
    deriv (fun ε => P (s+1) ε y) 0 = deriv (mulR (w - y + (s - 1) * η)) 0 * T (s-1) y + deriv (fun ε => P (s-1) ε y) 0 +
      εs * deriv (endW s η γ (w - y)) 0 * T 1 (y + s * η) := by
  have g : Raw.phiH (w - y + (s - 1) * η) ≠ 0 := HP.good' hy _ (s - 1) (by push_cast; ring)
  have d1 := (HP.diff (s+1) (by omega) _ hy).hasDerivAt
  have d2 := (HP.diff (s-1) (by omega) _ hy).hasDerivAt
  have dM := (mulR_diff (w - y + (s - 1) * η)).hasDerivAt
  have dW := (endW_deriv (by omega) hr (HP.FF_ne hy) γ).differentiableAt.hasDerivAt
  have h2 := (dM.mul d2).add ((dW.const_mul εs).mul_const (T 1 (y + s * η)))
  have h3 := (h2.congr_of_eventuallyEq (HP.last y hy)).unique d1
  rw [HP.zero (s-1) (by omega) _ hy, mulR_zero g] at h3
  linear_combination -h3

theorem last_zero (HP : Branch s η γ w εs T P S) (hs : 2 ≤ s) {y : ℂ} (hy : y ∈ S) :
    T (s+1) y = T (s-1) y + εs * (2 * Complex.cosh γ) * T 1 (y + s * η) := by
  have g : Raw.phiH (w - y + (s - 1) * η) ≠ 0 := HP.good' hy _ (s - 1) (by push_cast; ring)
  have e := (HP.last y hy).self_of_nhds
  rw [HP.zero (s+1) (by omega) _ hy, HP.zero (s-1) (by omega) _ hy, mulR_zero g, one_mul, endW_zero (HP.FF_ne hy)] at e
  exact e

include HP HQ

theorem odd_one {y : ℂ} (hy : y ∈ S) : odd P Q 1 y = 0 := by
  unfold odd
  simp only [HP.first y hy, HQ.first y hy, deriv_const, sub_self]

/-- **The odd variation of (3.24)**: the derivative of the multiplier cancels since it is independent of the source. -/
theorem odd_three {D : ℕ} (hD : 2 ≤ D) {y : ℂ} (hy : y ∈ S) :
    odd P Q D (y - η) * T 2 (y + (D - 1) * η) + T D (y - η) * odd P Q 2 (y + (D - 1) * η) =
      odd P Q (D+1) y * T 1 (y + (D - 2) * η) + odd P Q (D-1) (y - 2 * η) * T 1 (y + D * η) := by
  have h1 := HP.three_deriv hD hy
  have h2 := HQ.three_deriv hD hy
  unfold odd
  linear_combination h1 - h2

/-- **The odd variation of the relation for 𝒯_{s+1}**: the derivative of R cancels and the coefficient of 𝒯_1(y + sη) contributes
-2 ε_* sinh(γ) 𝒥(w - y). -/
theorem odd_last (hs : 2 ≤ s) (hr : IsPrimitiveRoot (Complex.exp (2 * η)) s) {y : ℂ} (hy : y ∈ S) :
    odd P Q (s+1) y = odd P Q (s-1) y - 2 * εs * Complex.sinh γ * JJ s η (w - y) * T 1 (y + s * η) := by
  have h1 := HP.last_deriv hs hr hy
  have h2 := HQ.last_deriv hs hr hy
  have h3 := endW_odd (by omega) hr (HP.FF_ne hy) γ
  unfold odd
  linear_combination h1 - h2 + εs * T 1 (y + s * η) * h3

/-- **𝒯_D + e δ_*𝒯_D satisfies (3.24) modulo e².** -/
theorem orbit {y : ℂ} (hy : y ∈ S) (hne : ∀ m : ℤ, T 1 (y + m * η) ≠ 0) : Orbit (dual η T (odd P Q) y) where
  zero m := by unfold dual; rw [ite_eq_left rfl]
  unit m := by
    unfold dual
    rw [ite_eq_right one_ne_zero, TrivSqZeroExt.isUnit_iff_isUnit_fst]
    simpa using hne m
  three D hD m := by
    have hm := HP.shift y hy m
    have e0 := HP.three_zero hD hm
    have e1 := odd_three HP HQ hD hm
    have q1 := odd_one HP HQ (HP.shift y hy (m + D - 2))
    have q2 := odd_one HP HQ (HP.shift y hy (m + D))
    unfold dual
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega), q1, q2, show y + ((m - 1 : ℤ) : ℂ) * η = y + m * η - η by push_cast; ring,
      show y + ((m + D - 1 : ℤ) : ℂ) * η = y + m * η + (D - 1) * η by push_cast; ring,
      show y + ((m + D - 2 : ℤ) : ℂ) * η = y + m * η + (D - 2) * η by push_cast; ring,
      show y + ((m - 2 : ℤ) : ℂ) * η = y + m * η - 2 * η by push_cast; ring,
      show y + ((m + D : ℤ) : ℂ) * η = y + m * η + D * η by push_cast; ring]
    refine TrivSqZeroExt.ext ?_ ?_
    · simpa using e0
    · simp
      linear_combination e1

/-- **𝒯_D + e δ_*𝒯_D satisfies (3.21) modulo e²**, for 1 ≤ v < D: the coefficient of e. -/
theorem odd_plucker {y : ℂ} (hy : y ∈ S) (hne : ∀ m : ℤ, T 1 (y + m * η) ≠ 0) {D v : ℕ} (h1 : 1 ≤ v) (hv : v < D) :
    T D (y + v * η) * T D (y - v * η) = T (D+v) y * T (D-v) y + T v (y + D * η) * T v (y - D * η) ∧
    odd P Q D (y + v * η) * T D (y - v * η) + T D (y + v * η) * odd P Q D (y - v * η) =
      odd P Q (D+v) y * T (D-v) y + T (D+v) y * odd P Q (D-v) y +
        (odd P Q v (y + D * η) * T v (y - D * η) + T v (y + D * η) * odd P Q v (y - D * η)) := by
  have h := (orbit HP HQ hy hne).plucker hv.le 0
  unfold dual at h
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), show y + ((0 + v : ℤ) : ℂ) * η = y + v * η by push_cast; ring,
    show y + ((0 - v : ℤ) : ℂ) * η = y - v * η by push_cast; ring, show y + ((0 : ℤ) : ℂ) * η = y by push_cast; ring,
    show y + ((0 + D : ℤ) : ℂ) * η = y + D * η by push_cast; ring,
    show y + ((0 - D : ℤ) : ℂ) * η = y - D * η by push_cast; ring] at h
  have h2 := congrArg TrivSqZeroExt.fst h
  have h3 := congrArg TrivSqZeroExt.snd h
  simp at h2 h3
  exact ⟨h2, by linear_combination h3⟩

/-- **The odd variation of (4.29)** for all 1 ≤ v < s.  The derivative 𝒥 is evaluated at r = w - y + (v-1)η, since the segments of
lengths s + 1 and s + v in the determinant start at the same edge. -/
theorem odd_closure (hs : 2 ≤ s) (hr : IsPrimitiveRoot (Complex.exp (2 * η)) s) {y : ℂ} (hy : y ∈ S)
    (hne : ∀ m : ℤ, T 1 (y + m * η) ≠ 0) (p1 : ∀ y ∈ S, T 1 (y + 2 * s * η) = T 1 y) (p2 : ∀ y ∈ S, T 2 (y + 2 * s * η) = T 2 y)
    (p3 : ∀ y ∈ S, odd P Q 2 (y + 2 * s * η) = odd P Q 2 y) {v : ℕ} (h1 : 1 ≤ v) (hv : v < s) :
    T (s+v) y = T (s-v) y + 2 * εs * Complex.cosh γ * T v (y + s * η) ∧
    odd P Q (s+v) y = odd P Q (s-v) y + 2 * εs * Complex.cosh γ * odd P Q v (y + s * η) -
      2 * εs * Complex.sinh γ * JJ s η (w - y + (v - 1) * η) * T v (y + s * η) := by
  have h := (orbit HP HQ hy hne).closure (s := s) (by omega) (fun m => ?_) (fun m => ?_)
    (κ := fun m => TrivSqZeroExt.inl (2 * εs * Complex.cosh γ) +
      TrivSqZeroExt.inr (-(2 * εs * Complex.sinh γ * JJ s η (w - (y + m * η))))) (fun m => ?_) hv.le 0
  · unfold dual at h
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      show y + ((0 : ℤ) : ℂ) * η = y by push_cast; ring, show y + ((0 + s : ℤ) : ℂ) * η = y + s * η by push_cast; ring,
      show w - (y + ((0 - v + 1 : ℤ) : ℂ) * η) = w - y + (v - 1) * η by push_cast; ring] at h
    have h2 := congrArg TrivSqZeroExt.fst h
    have h3 := congrArg TrivSqZeroExt.snd h
    simp at h2 h3
    exact ⟨h2, by linear_combination h3⟩
  · have hm := HP.shift y hy m
    have hm' : y + (m * η + 2 * s * η) ∈ S := HP.shift' hy _ (m + 2 * s) (by push_cast; ring)
    rw [← add_assoc] at hm'
    unfold dual
    rw [ite_eq_right one_ne_zero, ite_eq_right one_ne_zero,
      show y + ((m + 2 * s : ℤ) : ℂ) * η = y + m * η + 2 * s * η by push_cast; ring, p1 _ hm, odd_one HP HQ hm, odd_one HP HQ hm']
  · have hm := HP.shift y hy m
    unfold dual
    rw [ite_eq_right two_ne_zero, ite_eq_right two_ne_zero,
      show y + ((m + 2 * s : ℤ) : ℂ) * η = y + m * η + 2 * s * η by push_cast; ring, p2 _ hm, p3 _ hm]
  · have hm := HP.shift y hy m
    have hm' : y + (m * η + s * η) ∈ S := HP.shift' hy _ (m + s) (by push_cast; ring)
    rw [← add_assoc] at hm'
    have e0 := HP.last_zero hs hm
    have e1 := odd_last HP HQ hs hr hm
    have q := odd_one HP HQ hm'
    unfold dual
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right one_ne_zero,
      show y + ((m + s : ℤ) : ℂ) * η = y + m * η + s * η by push_cast; ring, q]
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
      linear_combination e0
    · simp
      linear_combination e1

end Branch

#print axioms FF_eq
#print axioms FF_logDeriv
#print axioms Orbit.plucker
#print axioms Orbit.closure
#print axioms Branch.odd_plucker
#print axioms Branch.odd_closure
end Term
end XXZ.AnnalsGibbs.TBA.Plane
end
