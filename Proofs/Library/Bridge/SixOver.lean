import AnnalsGibbs.ClaudeTBAAsgW
import Bridge.SixCoord
import Bridge.SixCount

/-!
The numbers of the zeros of the translates of the Baxter polynomial in a compact set are numbers of roots,
13b_precision.tex:216-219 and 293-310.

The number q_l of `cntQ` is the number of the roots over D at the height Im a + (2l-1)t (`rootsOver`); the real part of a
position is taken modulo 2π for Δ > 1, the imaginary part for 0 ≤ Δ < 1 (`overP`).

Main results: `line_zero`, `circ_zero`, `plane_zero` and `line_simple`, `circ_simple`, `plane_simple` on the zeros of the factors
of Q; `cntQ_line`, `cntQ_circ`, `cntQ_plane` on their numbers.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Trunc Lim
open XXZ.Step70.Angles

/-! ### The roots over a compact set -/

section Over
open XXZ.AnnalsGibbs.TBA.Asg (posR posC posP)
variable {n : ℕ} {D : Set ℂ} {b : ℂ}

/-- The roots over D at the height θ modulo 2π, 0 ≤ Δ < 1. -/
def overP (r : Fin n → ℂ ⊕ Bool) (D : Set ℂ) (θ : ℝ) : Set (Fin n) :=
  rootsOver id (fun y : ℝ => (y : Circ)) (fun i => posP (r i)) D (θ : Circ)

/-- Two numbers of one class modulo 2π at a distance less than 2π are equal. -/
theorem circ_inj {x x' : ℝ} (h : ((x : ℝ) : Circ) = ((x' : ℝ) : Circ)) (h' : |x - x'| < 2 * π) : x = x' := by
  have hπ := Real.pi_pos
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  rw [zsmul_eq_mul] at hk
  rw [← hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * π)] at h'
  have h1 : |(k:ℝ)| < 1 := by
    by_contra h2
    nlinarith [not_lt.1 h2]
  have h2 : |k| < 1 := by rw [← Int.cast_abs] at h1; exact_mod_cast h1
  rw [Int.abs_lt_one_iff.1 h2, Int.cast_zero, zero_mul] at hk
  linarith

theorem line_zero (hb : b.re = 0) (x : OnePoint ℂ) (u : ℂ) :
    x.elim (1:ℂ) (fun w' => (u + b - w') / 2) = 0 ↔ posR x = some (u.re, u.im + b.im) := by
  induction x using OnePoint.rec with
  | infty => exact iff_of_false one_ne_zero (by simp [posR])
  | coe w' =>
    change (u + b - w') / 2 = 0 ↔ some (w'.re, w'.im) = some (u.re, u.im + b.im)
    rw [div_eq_zero_iff, or_iff_left two_ne_zero, Option.some_inj, Prod.mk.injEq, sub_eq_zero]
    constructor
    · rintro rfl; simp [hb]
    · rintro ⟨h1, h2⟩; exact Complex.ext (by simp [hb, h1]) (by simp [h2])

theorem circ_zero (hb : b.re = 0) (x : ℂ ⊕ Bool) (u : ℂ) :
    facC (u + b) x = 0 ↔ posC x = some (((u.re : ℝ) : Circ), u.im + b.im) := by
  rcases x with w' | c
  · change Complex.sin ((u + b - w') / 2) = 0 ↔ some (((w'.re : ℝ) : Circ), w'.im) = some _
    rw [Complex.sin_eq_zero_iff, Option.some_inj, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : w' = u + b - ((k * (2 * π) : ℝ) : ℂ) := by push_cast; linear_combination -2 * hk
      have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      rw [Complex.sub_re, Complex.add_re, hb, add_zero, Complex.ofReal_re] at h2
      rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, sub_zero] at h3
      refine ⟨?_, h3⟩
      rw [h2, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by rw [zsmul_eq_mul]⟩
    · rintro ⟨h1, h2⟩
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h1
      obtain ⟨k, hk⟩ := h1
      rw [zsmul_eq_mul] at hk
      refine ⟨-k, ?_⟩
      have h3 : u + b - w' = ((-(k * (2 * π)) : ℝ) : ℂ) := Complex.ext (by
        rw [Complex.sub_re, Complex.add_re, hb, Complex.ofReal_re]; linarith) (by
        rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im]; linarith)
      rw [h3]; push_cast; ring
  · exact iff_of_false (Complex.exp_ne_zero _) (by simp [posC])

theorem plane_zero (hb : b.re = 0) (x : ℂ ⊕ Bool) (u : ℂ) :
    facP (u + b) x = 0 ↔ posP x = some (u.re, ((u.im + b.im : ℝ) : Circ)) := by
  have h0 : ∀ z : ℂ, Complex.sinh (z / 2) = 0 ↔ ∃ n : ℤ, z = n * (2 * π) * Complex.I := fun z => by
    have e : Complex.sinh (z / 2) = 0 ↔ Complex.sin (z / 2 * Complex.I) = 0 := by
      rw [Complex.sin_mul_I, _root_.mul_eq_zero, or_iff_left Complex.I_ne_zero]
    rw [e, Complex.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      exact ⟨-n, by push_cast; linear_combination (-2 * Complex.I) * hn + z * Complex.I_sq⟩
    · rintro ⟨n, rfl⟩
      exact ⟨-n, by push_cast; linear_combination (n * π : ℂ) * Complex.I_sq⟩
  rcases x with w' | c
  · change Complex.sinh ((u + b - w') / 2) = 0 ↔ some (w'.re, ((w'.im : ℝ) : Circ)) = some _
    rw [h0, Option.some_inj, Prod.mk.injEq]
    constructor
    · rintro ⟨k, hk⟩
      have h1 : w' = u + b - ((k * (2 * π) : ℝ) : ℂ) * Complex.I := by push_cast; linear_combination -hk
      have h2 := congrArg Complex.re h1
      have h3 := congrArg Complex.im h1
      rw [Complex.sub_re, Complex.add_re, hb, add_zero, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero] at h2
      rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one] at h3
      refine ⟨h2, ?_⟩
      rw [h3, AddCircle.coe_sub, sub_eq_self, AddCircle.coe_eq_zero_iff]
      exact ⟨k, by rw [zsmul_eq_mul]⟩
    · rintro ⟨h1, h2⟩
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at h2
      obtain ⟨k, hk⟩ := h2
      rw [zsmul_eq_mul] at hk
      refine ⟨-k, ?_⟩
      have h3 : u + b - w' = ((-(k * (2 * π)) : ℝ) : ℂ) * Complex.I := Complex.ext (by
        rw [Complex.sub_re, Complex.add_re, hb, Complex.re_ofReal_mul, Complex.I_re]; linarith) (by
        rw [Complex.sub_im, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im]; linarith)
      rw [h3]; push_cast; ring
  · exact iff_of_false (Complex.exp_ne_zero _) (by simp [posP])

/-! ### The factors of the Baxter polynomials -/

/-- The factors of `Qline` are entire functions with simple zeros. -/
theorem line_simple (b : ℂ) (x : OnePoint ℂ) : Differentiable ℂ (fun z => x.elim (1:ℂ) fun w' => (z + b - w') / 2) ∧
    ∀ u, x.elim (1:ℂ) (fun w' => (u + b - w') / 2) = 0 → deriv (fun z => x.elim (1:ℂ) fun w' => (z + b - w') / 2) u ≠ 0 := by
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => (w + b - w') / 2) (1/2) w := fun w' w =>
    (((hasDerivAt_id w).add_const b).sub_const w').div_const 2
  induction x using OnePoint.rec with
  | infty => exact ⟨differentiable_const _, fun u hu => absurd hu one_ne_zero⟩
  | coe w' => exact ⟨fun w => (hd w' w).differentiableAt, fun u _ => ((hd w' u).deriv).trans_ne (by norm_num)⟩

/-- The factors of `Qcirc` are entire functions with simple zeros. -/
theorem circ_simple (b : ℂ) (x : ℂ ⊕ Bool) : Differentiable ℂ (fun z => facC (z + b) x) ∧
    ∀ u, facC (u + b) x = 0 → deriv (fun z => facC (z + b) x) u ≠ 0 := by
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => Complex.sin ((w + b - w') / 2)) (Complex.cos ((w + b - w') / 2) * (1/2)) w :=
    fun w' w => ((((hasDerivAt_id w).add_const b).sub_const w').div_const 2).csin
  rcases x with w' | c
  · refine ⟨fun w => (hd w' w).differentiableAt, fun u hu => ?_⟩
    have h1 : Complex.sin ((u + b - w') / 2) = 0 := hu
    refine ((hd w' u).deriv).trans_ne (mul_ne_zero (fun h2 => ?_) (by norm_num))
    have h3 := Complex.sin_sq_add_cos_sq ((u + b - w') / 2)
    rw [h1, h2] at h3
    norm_num at h3
  · refine ⟨?_, fun u hu => absurd hu (Complex.exp_ne_zero _)⟩
    change Differentiable ℂ fun w => Complex.exp (cond c 1 (-1) * (Complex.I * (w + b) / 2)); fun_prop

/-- The factors of `Qplane` are entire functions with simple zeros. -/
theorem plane_simple (b : ℂ) (x : ℂ ⊕ Bool) : Differentiable ℂ (fun z => facP (z + b) x) ∧
    ∀ u, facP (u + b) x = 0 → deriv (fun z => facP (z + b) x) u ≠ 0 := by
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => Complex.sinh ((w + b - w') / 2)) (Complex.cosh ((w + b - w') / 2) * (1/2)) w :=
    fun w' w => ((((hasDerivAt_id w).add_const b).sub_const w').div_const 2).csinh
  rcases x with w' | c
  · refine ⟨fun w => (hd w' w).differentiableAt, fun u hu => ?_⟩
    have h1 : Complex.sinh ((u + b - w') / 2) = 0 := hu
    refine ((hd w' u).deriv).trans_ne (mul_ne_zero (fun h2 => ?_) (by norm_num))
    have h3 := Complex.cosh_sq_sub_sinh_sq ((u + b - w') / 2)
    rw [h1, h2] at h3
    norm_num at h3
  · refine ⟨?_, fun u hu => absurd hu (Complex.exp_ne_zero _)⟩
    change Differentiable ℂ fun w => Complex.exp (cond c (-1) 1 * ((w + b) / 2)); fun_prop

/-! ### The numbers of the zeros -/

/-- **The number of the zeros of a translate of the Baxter polynomial in D is the number of the roots over D**, Δ = 1. -/
theorem count_line (hD : IsCompact D) (hb : b.re = 0) (r : Fin n → OnePoint ℂ) (h : ∀ z ∈ frontier D, Qline r (z + b) ≠ 0) :
    Rouche.count (fun z => Qline r (z + b)) D = ((rootsOver id id (fun i => posR (r i)) D b.im).ncard : ℤ) := by
  refine (count_roots (f := fun i z => (r i).elim (1:ℂ) fun w' => (z + b - w') / 2) hD (fun i => (line_simple b (r i)).1)
    (fun i => (line_simple b (r i)).2) (fun i u _ u' _ h1 h2 => ?_) h).trans ?_
  · have h3 := Option.some_injective _ (((line_zero hb _ _).1 h1).symm.trans ((line_zero hb _ _).1 h2))
    rw [Prod.mk.injEq] at h3
    exact Complex.ext h3.1 (by linarith [h3.2])
  · congr 2; ext i
    exact ⟨fun ⟨u, hu, h1⟩ => ⟨u, hu, (line_zero hb _ _).1 h1⟩, fun ⟨u, hu, h1⟩ => ⟨u, hu, (line_zero hb _ _).2 h1⟩⟩

/-- The same for Δ > 1 and a set of width less than 2π. -/
theorem count_circ (hD : IsCompact D) (hb : b.re = 0) (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.re - u'.re| < 2 * π) (r : Fin n → ℂ ⊕ Bool)
    (h : ∀ z ∈ frontier D, Qcirc r (z + b) ≠ 0) :
    Rouche.count (fun z => Qcirc r (z + b)) D =
      ((rootsOver (fun x : ℝ => (x : Circ)) id (fun i => posC (r i)) D b.im).ncard : ℤ) := by
  refine (count_roots (f := fun i z => facC (z + b) (r i)) hD (fun i => (circ_simple b (r i)).1)
    (fun i => (circ_simple b (r i)).2) (fun i u hu u' hu' h1 h2 => ?_) h).trans ?_
  · have h3 := Option.some_injective _ (((circ_zero hb _ _).1 h1).symm.trans ((circ_zero hb _ _).1 h2))
    rw [Prod.mk.injEq] at h3
    exact Complex.ext (circ_inj h3.1 (hw u hu u' hu')) (by linarith [h3.2])
  · congr 2; ext i
    exact ⟨fun ⟨u, hu, h1⟩ => ⟨u, hu, (circ_zero hb _ _).1 h1⟩, fun ⟨u, hu, h1⟩ => ⟨u, hu, (circ_zero hb _ _).2 h1⟩⟩

/-- The same for 0 ≤ Δ < 1 and a set of height less than 2π. -/
theorem count_plane (hD : IsCompact D) (hb : b.re = 0) (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.im - u'.im| < 2 * π) (r : Fin n → ℂ ⊕ Bool)
    (h : ∀ z ∈ frontier D, Qplane r (z + b) ≠ 0) :
    Rouche.count (fun z => Qplane r (z + b)) D = ((overP r D b.im).ncard : ℤ) := by
  refine (count_roots (f := fun i z => facP (z + b) (r i)) hD (fun i => (plane_simple b (r i)).1)
    (fun i => (plane_simple b (r i)).2) (fun i u hu u' hu' h1 h2 => ?_) h).trans ?_
  · have h3 := Option.some_injective _ (((plane_zero hb _ _).1 h1).symm.trans ((plane_zero hb _ _).1 h2))
    rw [Prod.mk.injEq] at h3
    have h4 := circ_inj h3.2 (by rw [add_sub_add_right_eq_sub]; exact hw u hu u' hu')
    exact Complex.ext h3.1 (by linarith)
  · congr 2; ext i
    exact ⟨fun ⟨u, hu, h1⟩ => ⟨u, hu, (plane_zero hb _ _).1 h1⟩, fun ⟨u, hu, h1⟩ => ⟨u, hu, (plane_zero hb _ _).2 h1⟩⟩

/-- The count q_l of `row_counts` is the number of the roots over D at the height Im a + (2l-1)t. -/
theorem cntQ_line {t : ℝ} {a : ℂ} (hD : IsCompact D) (ha : a.re = 0) (r : Fin n → OnePoint ℂ) (l : ℕ)
    (h : ∀ z ∈ frontier D, Qline r (z + a + sh t l) ≠ 0) :
    cntQ (Qline r) t a D l = (rootsOver id id (fun i => posR (r i)) D (a.im + (2*(l:ℝ) - 1) * t)).ncard := by
  have h1 := count_line hD (b := a + sh t l) (by simp [sh, ha]) r fun z hz => by rw [← add_assoc]; exact h z hz
  unfold cntQ
  simp only [← add_assoc] at h1
  rw [h1, Int.toNat_natCast]
  congr 2; simp [sh]

theorem cntQ_circ {t : ℝ} {a : ℂ} (hD : IsCompact D) (ha : a.re = 0) (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.re - u'.re| < 2 * π)
    (r : Fin n → ℂ ⊕ Bool) (l : ℕ) (h : ∀ z ∈ frontier D, Qcirc r (z + a + sh t l) ≠ 0) :
    cntQ (Qcirc r) t a D l =
      (rootsOver (fun x : ℝ => (x : Circ)) id (fun i => posC (r i)) D (a.im + (2*(l:ℝ) - 1) * t)).ncard := by
  have h1 := count_circ hD (b := a + sh t l) (by simp [sh, ha]) hw r fun z hz => by rw [← add_assoc]; exact h z hz
  unfold cntQ
  simp only [← add_assoc] at h1
  rw [h1, Int.toNat_natCast]
  congr 2; simp [sh]

theorem cntQ_plane {t : ℝ} {a : ℂ} (hD : IsCompact D) (ha : a.re = 0) (hw : ∀ u ∈ D, ∀ u' ∈ D, |u.im - u'.im| < 2 * π)
    (r : Fin n → ℂ ⊕ Bool) (l : ℕ) (h : ∀ z ∈ frontier D, Qplane r (z + a + sh t l) ≠ 0) :
    cntQ (Qplane r) t a D l = (overP r D (a.im + (2*(l:ℝ) - 1) * t)).ncard := by
  have h1 := count_plane hD (b := a + sh t l) (by simp [sh, ha]) hw r fun z hz => by rw [← add_assoc]; exact h z hz
  unfold cntQ
  simp only [← add_assoc] at h1
  rw [h1, Int.toNat_natCast]
  congr 2; simp [sh]

end Over

#print axioms cntQ_line
#print axioms cntQ_circ
#print axioms cntQ_plane

end XXZ.AnnalsGibbs.TBA.Bridge.Six
