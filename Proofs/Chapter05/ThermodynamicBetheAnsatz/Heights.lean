import AnnalsGibbs.ClaudeTBAChars
import AnnalsGibbs.ClaudeTBAKi
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
Section 5.2 (10_axisroots.tex), the functions of the displacement y.  For the two geometries with
Δ ≥ 1 the kernels a are extended to real heights, κ_y = s(· + iy) + s(· - iy) is the kernel of
C_y/C, K_y = ∫₀^y κ, and 𝓗(x,u) = log |φ(x+iu)| with ∂_u 𝓗 = π a_{u/t}.  From
C a_{n-1} = (a_n + a_{n-2})/2 one gets
  𝓗((n-1)t+y) - 𝓗((n-1)t-y) = π K_y * (a_n + a_{n-2}),
hence G_n = π K_y * (H_n + H_{n-2}) > 0 and I_{n+1} + G_n = π K_y * (a_n + H_{n-2}), with
a_0 = H_0 = δ_0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Real heights: a_Y for Y > 0, κ_y and K_y for |y| < t, and 𝓗(x,u) for u > 0. -/
structure Heights (M : Model X μ) (Γ : Chars X μ) where
  t : ℝ
  t_pos : 0 < t
  A : ℝ → X → ℝ
  A_reg : ∀ {Y : ℝ}, 0 < Y → Reg μ (A Y)
  A_tr : ∀ {Y : ℝ}, 0 < Y → ∀ k, Γ.tr (A Y) k = ((Real.exp (-(Y * Γ.τ k)) : ℝ) : ℂ)
  A_row : ∀ n : ℕ, M.a (n+1) = A (((n+1 : ℕ) : ℝ) * t)
  s_tr : ∀ k, Γ.tr M.S.s k = ((1 / (2 * Real.cosh (t * Γ.τ k)) : ℝ) : ℂ)
  κ : ℝ → X → ℝ
  κ_reg : ∀ {y : ℝ}, |y| < t → Reg μ (κ y)
  κ_pos : ∀ {y : ℝ}, |y| < t → ∀ x, 0 < κ y x
  κ_tr : ∀ {y : ℝ}, |y| < t → ∀ k,
    Γ.tr (κ y) k = ((Real.cosh (y * Γ.τ k) / Real.cosh (t * Γ.τ k) : ℝ) : ℂ)
  κ_le : ∀ {y₀ : ℝ}, y₀ < t → ∃ C, ∀ y, |y| ≤ y₀ → ∀ x, κ y x ≤ C * M.S.s x
  Ki : ℝ → X → ℝ
  Ki_cont : ∀ {y : ℝ}, |y| < t → Continuous (Ki y)
  Ki_zero : ∀ x, Ki 0 x = 0
  Ki_deriv : ∀ {y : ℝ}, |y| < t → ∀ x, HasDerivAt (fun y => Ki y x) (κ y x) y
  Ki_le : ∀ {y : ℝ}, |y| < t → ∃ C, ∀ x, |Ki y x| ≤ C * M.S.s x
  Ki_ge : ∀ {y : ℝ}, 0 ≤ y → y < t → ∀ x,
    4 * t / π * Real.sin (π / (2*t) * y) * M.S.s x ≤ Ki y x
  U : X → ℝ → ℝ
  U_deriv : ∀ x {u : ℝ}, 0 < u → HasDerivAt (U x) (π * A u x) u

namespace Heights
variable {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

theorem Ki_reg {y : ℝ} (hy : |y| < h.t) : Reg μ (h.Ki y) := by
  obtain ⟨C, hC⟩ := h.Ki_le hy
  obtain ⟨D, hD⟩ := M.s_bm.bdd
  refine ⟨h.Ki_cont hy, (M.S.int.const_mul C).mono' (h.Ki_cont hy).aestronglyMeasurable
    (Eventually.of_forall hC), |C| * D, fun x => (hC x).trans ?_⟩
  have h1 := hD x
  rw [Real.norm_of_nonneg (M.S.pos x).le] at h1
  exact (mul_le_mul_of_nonneg_right (le_abs_self C) (M.S.pos x).le).trans
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))

theorem Ki_pos {y : ℝ} (h0 : 0 < y) (hy : y < h.t) (x : X) : 0 < h.Ki y x := by
  refine lt_of_lt_of_le ?_ (h.Ki_ge h0.le hy x)
  have ht := h.t_pos
  have h1 : 0 < Real.sin (π / (2 * h.t) * y) := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    calc π / (2 * h.t) * y < π / (2 * h.t) * h.t := by gcongr
      _ = π / 2 := by field_simp
      _ < π := by linarith [Real.pi_pos]
  have := M.S.pos x
  positivity

/-- ∂_y (K_y * f) = κ_y * f for bounded f. -/
theorem hasDerivAt_conv {f : X → ℝ} (hf : BM f) {y : ℝ} (hy : |y| < h.t) (x : X) :
    HasDerivAt (fun y => conv μ (h.Ki y) f x) (conv μ (h.κ y) f x) y := by
  obtain ⟨y₀, h1, h2⟩ := exists_between hy
  obtain ⟨C, hC⟩ := h.κ_le h2
  obtain ⟨D, hD, hfD⟩ := hf.exists_nonneg
  have hm : AEStronglyMeasurable (fun u => f (x - u)) μ :=
    (hf.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hU : {z : ℝ | |z| < y₀} ∈ 𝓝 y := (isOpen_lt continuous_abs continuous_const).mem_nhds h1
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (𝕜 := ℝ)
    (F := fun y u => h.Ki y u * f (x - u)) (F' := fun y u => h.κ y u * f (x - u))
    (x₀ := y) (s := {z : ℝ | |z| < y₀}) (bound := fun u => C * M.S.s u * D) hU
    ?_ ?_ ?_ ?_ ?_ ?_
  · exact key.2
  · filter_upwards [hU] with z hz
    exact (h.Ki_cont (lt_trans hz h2)).aestronglyMeasurable.mul hm
  · exact (h.Ki_reg hy).int.mul_bdd (c := D) hm (Eventually.of_forall fun u => hfD _)
  · exact (h.κ_reg hy).cont.aestronglyMeasurable.mul hm
  · refine Eventually.of_forall fun u z hz => ?_
    rw [norm_mul, Real.norm_of_nonneg (h.κ_pos (lt_trans hz h2) u).le]
    exact mul_le_mul (hC z (le_of_lt hz) u) (hfD _) (norm_nonneg _)
      ((h.κ_pos (lt_trans hz h2) u).le.trans (hC z (le_of_lt hz) u))
  · exact (M.S.int.const_mul C).mul_const D
  · exact Eventually.of_forall fun u z hz => (h.Ki_deriv (lt_trans hz h2) u).mul_const _

variable (M) in
theorem row_reg (n : ℕ) : Reg μ (M.a (n+1)) := (ker_a M n).reg

/-- C a_{n+1} = (a_n + a_{n+2})/2 after the multiplier C_y/C, with a_0 = δ_0:
κ_y * (a_n + a_{n+2}) = a((n+1)t + y) + a((n+1)t - y). -/
theorem kernel_identity (n : ℕ) {y : ℝ} (hy : |y| < h.t) (x : X) :
    conv μ (h.κ y) (M.a (n+2)) x + (if n = 0 then h.κ y x else conv μ (h.κ y) (M.a n) x) =
      h.A (((n+1 : ℕ) : ℝ) * h.t + y) x + h.A (((n+1 : ℕ) : ℝ) * h.t - y) x := by
  have ht := h.t_pos
  have hy' := abs_lt.1 hy
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have p1 : 0 < ((n+1 : ℕ) : ℝ) * h.t + y := by push_cast; nlinarith
  have p2 : 0 < ((n+1 : ℕ) : ℝ) * h.t - y := by push_cast; nlinarith
  have hκ := h.κ_reg hy
  have r2 : Reg μ (conv μ (h.κ y) (M.a (n+2))) := Reg.conv hκ.int (row_reg M (n+1))
  have r0 : Reg μ fun x => if n = 0 then h.κ y x else conv μ (h.κ y) (M.a n) x := by
    rcases n with _ | m
    · simpa using hκ
    · simpa using Reg.conv hκ.int (row_reg M m)
  refine congrFun (Γ.ext (r2.add r0) ((h.A_reg p1).add (h.A_reg p2)) fun k => ?_) x
  rw [Γ.tr_add r2.int r0.int, Γ.tr_add (h.A_reg p1).int (h.A_reg p2).int, h.A_tr p1, h.A_tr p2,
    Γ.tr_conv hκ.int (row_reg M (n+1)).int, h.κ_tr hy, h.A_row (n+1), h.A_tr (by positivity)]
  have e0 : Γ.tr (fun x => if n = 0 then h.κ y x else conv μ (h.κ y) (M.a n) x) k =
      ((Real.cosh (y * Γ.τ k) / Real.cosh (h.t * Γ.τ k) * Real.exp (-(n * h.t * Γ.τ k)) : ℝ) : ℂ) := by
    rcases n with _ | m
    · simp only [ite_true]
      rw [show Γ.tr (fun x => h.κ y x) k = Γ.tr (h.κ y) k from rfl, h.κ_tr hy]
      simp
    · simp only [Nat.succ_ne_zero, ite_false]
      rw [show Γ.tr (fun x => conv μ (h.κ y) (M.a (m+1)) x) k = Γ.tr (conv μ (h.κ y) (M.a (m+1))) k
        from rfl, Γ.tr_conv hκ.int (row_reg M m).int, h.κ_tr hy, h.A_row m, h.A_tr (by positivity)]
      push_cast; ring
  rw [e0]
  have hc : Real.cosh (h.t * Γ.τ k) ≠ 0 := (Real.cosh_pos _).ne'
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hc, Real.cosh_eq, Real.cosh_eq]
  have q1 : Real.exp (-(((n+1+1 : ℕ) : ℝ) * h.t * Γ.τ k)) =
      Real.exp (-(((n+1 : ℕ) : ℝ) * h.t * Γ.τ k)) * Real.exp (-(h.t * Γ.τ k)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have q2 : Real.exp (-((n:ℝ) * h.t * Γ.τ k)) =
      Real.exp (-(((n+1 : ℕ) : ℝ) * h.t * Γ.τ k)) * Real.exp (h.t * Γ.τ k) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have q3 : Real.exp (-((((n+1 : ℕ) : ℝ) * h.t + y) * Γ.τ k)) =
      Real.exp (-(((n+1 : ℕ) : ℝ) * h.t * Γ.τ k)) * Real.exp (-(y * Γ.τ k)) := by
    rw [← Real.exp_add]; congr 1; ring
  have q4 : Real.exp (-((((n+1 : ℕ) : ℝ) * h.t - y) * Γ.τ k)) =
      Real.exp (-(((n+1 : ℕ) : ℝ) * h.t * Γ.τ k)) * Real.exp (y * Γ.τ k) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [q1, q2, q3, q4]
  ring

/-- K_y * a_n with a_0 = δ_0. -/
def KA (n : ℕ) (y : ℝ) (x : X) : ℝ := if n = 0 then h.Ki y x else conv μ (h.Ki y) (M.a n) x

/-- 𝓗((n+1)t+y) - 𝓗((n+1)t-y) = π K_y * (a_{n+2} + a_n). -/
theorem U_diff (n : ℕ) {y : ℝ} (hy : |y| < h.t) (x : X) :
    h.U x (((n+1 : ℕ) : ℝ) * h.t + y) - h.U x (((n+1 : ℕ) : ℝ) * h.t - y) =
      π * (conv μ (h.Ki y) (M.a (n+2)) x + h.KA n y x) := by
  have ht := h.t_pos
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hd : ∀ y : ℝ, |y| < h.t → HasDerivAt (fun y =>
      h.U x (((n+1 : ℕ) : ℝ) * h.t + y) - h.U x (((n+1 : ℕ) : ℝ) * h.t - y) -
        π * (conv μ (h.Ki y) (M.a (n+2)) x + h.KA n y x)) 0 y := by
    intro y hy
    have hy' := abs_lt.1 hy
    have p1 : 0 < ((n+1 : ℕ) : ℝ) * h.t + y := by push_cast; nlinarith
    have p2 : 0 < ((n+1 : ℕ) : ℝ) * h.t - y := by push_cast; nlinarith
    have d1 := (h.U_deriv x p1).comp_const_add (((n+1 : ℕ) : ℝ) * h.t) y
    have d2 := (h.U_deriv x p2).comp_const_sub (((n+1 : ℕ) : ℝ) * h.t) y
    have d3 := h.hasDerivAt_conv (row_reg M (n+1)).bm hy x
    have d4 : HasDerivAt (fun y => h.KA n y x)
        (if n = 0 then h.κ y x else conv μ (h.κ y) (M.a n) x) y := by
      unfold KA
      rcases n with _ | m
      · simpa using h.Ki_deriv hy x
      · simpa using h.hasDerivAt_conv (row_reg M m).bm hy x
    refine ((d1.sub d2).sub ((d3.add d4).const_mul π)).congr_deriv ?_
    rw [h.kernel_identity n hy x]
    ring
  have hU : IsOpen (Ioo (-h.t) h.t) := isOpen_Ioo
  have hm : ∀ {z : ℝ}, z ∈ Ioo (-h.t) h.t → |z| < h.t := fun hz => abs_lt.2 hz
  have key := hU.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z (hm hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z (hm hz)).deriv) (abs_lt.1 hy) (show (0:ℝ) ∈ Ioo (-h.t) h.t from ⟨by linarith, ht⟩)
  have z1 : conv μ (h.Ki 0) (M.a (n+2)) x = 0 := by
    rw [show h.Ki 0 = fun _ => 0 from funext h.Ki_zero, conv_zero_left]
  have z2 : h.KA n 0 x = 0 := by
    unfold KA
    split_ifs
    · exact h.Ki_zero x
    · rw [show h.Ki 0 = fun _ => 0 from funext h.Ki_zero, conv_zero_left]
  simp only [z1, z2, add_zero, sub_zero, sub_self, mul_zero] at key
  linarith

/-! ### I_n, G_n and E_n -/

theorem conv_int {k f : X → ℝ} (hk : Reg μ k) (hf : BM f) (x : X) :
    Integrable (fun u => k u * f (x - u)) μ := by
  obtain ⟨D, _, hfD⟩ := hf.exists_nonneg
  exact hk.int.mul_bdd (c := D)
    (hf.meas.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
    (Eventually.of_forall fun u => hfD _)

theorem conv_sub {k f g : X → ℝ} (hk : Reg μ k) (hf : BM f) (hg : BM g) (x : X) :
    conv μ k (fun u => f u - g u) x = conv μ k f x - conv μ k g x := by
  have h1 := integral_sub (conv_int hk hf x) (conv_int hk hg x)
  have e : (fun u => k u * f (x - u) - k u * g (x - u)) = fun u => k u * (f (x - u) - g (x - u)) := by
    funext u; ring
  rw [e] at h1
  exact h1

variable (H : ℕ → X → ℝ)

/-- K_y * H_n with H_0 = δ_0. -/
def KH (n : ℕ) (y : ℝ) (x : X) : ℝ := if n = 0 then h.Ki y x else conv μ (h.Ki y) (H n) x

/-- (4.14): I_1 = 0, I_{n+1}(x,0) = 0 and ∂_y I_{n+1} = π (C_y/C)(a_n - H_n) for n ≥ 1. -/
structure Momentum (I : ℕ → X → ℝ → ℝ) : Prop where
  one : ∀ x y, I 1 x y = 0
  zero : ∀ n x, I (n+2) x 0 = 0
  deriv : ∀ n x {y : ℝ}, |y| < h.t → HasDerivAt (I (n+2) x)
    (π * conv μ (h.κ y) (fun u => M.a (n+1) u - H (n+1) u) x) y

/-- G_n(x,y), (5.5). -/
def G (I : ℕ → X → ℝ → ℝ) (n : ℕ) (x : X) (y : ℝ) : ℝ :=
  h.U x (((n:ℝ) - 1) * h.t + y) - h.U x (((n:ℝ) - 1) * h.t - y) - I (n+1) x y - I (n-1) x y

/-- E_n(x,y) = I_{n+1}(x,y) - V(x,nt+y) + V(x,nt-y). -/
def E (V : X → ℝ → ℝ) (I : ℕ → X → ℝ → ℝ) (n : ℕ) (x : X) (y : ℝ) : ℝ :=
  I (n+1) x y - V x (n * h.t + y) + V x (n * h.t - y)

variable {H} {I : ℕ → X → ℝ → ℝ} (hH : ∀ n, BM (H (n+1)))
include hH

/-- I_{n+1} = π K_y * (a_n - H_n). -/
theorem Momentum.eq (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    I (n+2) x y = π * (conv μ (h.Ki y) (M.a (n+1)) x - conv μ (h.Ki y) (H (n+1)) x) := by
  have ht := h.t_pos
  have hb : BM fun u => M.a (n+1) u - H (n+1) u := (row_reg M n).bm.sub (hH n)
  have hm : ∀ {z : ℝ}, z ∈ Ioo (-h.t) h.t → |z| < h.t := fun hz => abs_lt.2 hz
  have hd : ∀ y : ℝ, |y| < h.t → HasDerivAt (fun y =>
      I (n+2) x y - π * conv μ (h.Ki y) (fun u => M.a (n+1) u - H (n+1) u) x) 0 y := by
    intro y hy
    refine ((hI.deriv n x hy).sub ((h.hasDerivAt_conv hb hy x).const_mul π)).congr_deriv ?_
    ring
  have key := (isOpen_Ioo (a := -h.t) (b := h.t)).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz => (hd z (hm hz)).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z (hm hz)).deriv) (abs_lt.1 hy) (show (0:ℝ) ∈ Ioo (-h.t) h.t from ⟨by linarith, ht⟩)
  have z1 : conv μ (h.Ki 0) (fun u => M.a (n+1) u - H (n+1) u) x = 0 := by
    rw [show h.Ki 0 = fun _ => 0 from funext h.Ki_zero, conv_zero_left]
  simp only [z1, hI.zero n x, mul_zero, sub_zero] at key
  rw [← conv_sub (h.Ki_reg hy) (row_reg M n).bm (hH n)]
  linarith

/-- G_n = π K_y * (H_n + H_{n-2}), H_0 = δ_0. -/
theorem G_eq (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    h.G I (n+2) x y = π * (conv μ (h.Ki y) (H (n+2)) x + h.KH H n y x) := by
  have h1 := h.U_diff n hy x
  have h2 := hI.eq h hH (n+1) x hy
  have h3 : I (n+1) x y = π * (h.KA n y x - h.KH H n y x) := by
    rcases n with _ | m
    · rw [hI.one]; simp [KA, KH]
    · rw [hI.eq h hH m x hy]; simp [KA, KH]
  unfold G
  rw [show (((n+2 : ℕ) : ℝ) - 1) = ((n+1 : ℕ) : ℝ) by push_cast; ring, h1,
    show n + 2 - 1 = n + 1 from rfl, h2, h3]
  ring

/-- (5.7) integrated: I_{n+1} + G_n = π K_y * (a_n + H_{n-2}). -/
theorem I_add_G (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    I (n+3) x y + h.G I (n+2) x y = π * (conv μ (h.Ki y) (M.a (n+2)) x + h.KH H n y x) := by
  rw [h.G_eq hH hI n x hy, hI.eq h hH (n+1) x hy]
  ring

theorem hasDerivAt_KH (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    HasDerivAt (fun y => h.KH H n y x)
      (if n = 0 then h.κ y x else conv μ (h.κ y) (H n) x) y := by
  unfold KH
  rcases n with _ | m
  · simpa using h.Ki_deriv hy x
  · simpa using h.hasDerivAt_conv (hH m) hy x

/-- ∂_y G_n = π (C_y/C)(H_n + H_{n-2}). -/
theorem hasDerivAt_G (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    HasDerivAt (h.G I (n+2) x) (π * (conv μ (h.κ y) (H (n+2)) x +
      if n = 0 then h.κ y x else conv μ (h.κ y) (H n) x)) y := by
  have h1 := ((h.hasDerivAt_conv (hH (n+1)) hy x).add (h.hasDerivAt_KH hH n x hy)).const_mul π
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with z hz
  exact h.G_eq hH hI n x hz

/-- (5.7): ∂_y (I_{n+1} + G_n) = π (C_y/C)(a_n + H_{n-2}). -/
theorem hasDerivAt_I_add_G (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (hy : |y| < h.t) :
    HasDerivAt (fun y => I (n+3) x y + h.G I (n+2) x y) (π * (conv μ (h.κ y) (M.a (n+2)) x +
      if n = 0 then h.κ y x else conv μ (h.κ y) (H n) x)) y := by
  have h1 := ((h.hasDerivAt_conv (row_reg M (n+1)).bm hy x).add
    (h.hasDerivAt_KH hH n x hy)).const_mul π
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hy] with z hz
  exact h.I_add_G hH hI n x hz

omit hH in
/-- K_y * f ≥ (4t/π) sin(πy/2t) s * f for f ≥ 0. -/
theorem conv_Ki_ge {f : X → ℝ} (hb : BM f) (hf : ∀ x, 0 ≤ f x) {y : ℝ} (h0 : 0 ≤ y) (hy : y < h.t)
    (x : X) : 4 * h.t / π * Real.sin (π / (2 * h.t) * y) * conv μ M.S.s f x ≤ conv μ (h.Ki y) f x := by
  have hs : Reg μ M.S.s := (ker_s M).reg
  have h1 : 4 * h.t / π * Real.sin (π / (2 * h.t) * y) * conv μ M.S.s f x =
      ∫ u, 4 * h.t / π * Real.sin (π / (2 * h.t) * y) * (M.S.s u * f (x - u)) ∂μ :=
    (integral_const_mul _ _).symm
  rw [h1]
  refine integral_mono ((conv_int hs hb x).const_mul _)
    (conv_int (h.Ki_reg (by rwa [abs_of_nonneg h0])) hb x) fun u => ?_
  have h2 := mul_le_mul_of_nonneg_right (h.Ki_ge h0 hy u) (hf (x - u))
  rw [mul_assoc (4 * h.t / π * Real.sin (π / (2 * h.t) * y))] at h2
  exact h2

omit hH in
theorem sin_pos {y : ℝ} (h0 : 0 < y) (hy : y < h.t) : 0 < Real.sin (π / (2 * h.t) * y) := by
  have ht := h.t_pos
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  calc π / (2 * h.t) * y < π / (2 * h.t) * h.t := by gcongr
    _ = π / 2 := by field_simp
    _ < π := by linarith [Real.pi_pos]

omit hH in
theorem conv_Ki_pos {f : X → ℝ} (hb : BM f) (hf : ∀ x, 0 < f x) {y : ℝ} (h0 : 0 < y) (hy : y < h.t)
    (x : X) : 0 < conv μ (h.Ki y) f x := by
  refine lt_of_lt_of_le ?_ (h.conv_Ki_ge hb (fun x => (hf x).le) h0.le hy x)
  have h1 : 0 < conv μ M.S.s f x := by
    have := M.S.cv_pos hb hf x
    rwa [M.S.cv_eq_convolution] at this
  have h2 := h.sin_pos h0 hy
  have h3 := h.t_pos
  positivity

variable (hp : ∀ n x, 0 < H (n+1) x)
include hp

theorem KH_pos (n : ℕ) (x : X) {y : ℝ} (h0 : 0 < y) (hy : y < h.t) : 0 < h.KH H n y x := by
  unfold KH
  rcases n with _ | m
  · simpa using h.Ki_pos h0 hy x
  · simpa using h.conv_Ki_pos (hH m) (hp m) h0 hy x

/-- (5.5): G_n > 0 for n ≥ 2 and 0 < y < t. -/
theorem G_pos (hI : h.Momentum H I) (n : ℕ) (x : X) {y : ℝ} (h0 : 0 < y) (hy : y < h.t) :
    0 < h.G I (n+2) x y := by
  rw [h.G_eq hH hI n x (by rwa [abs_of_pos h0])]
  have h1 := h.conv_Ki_pos (hH (n+1)) (hp (n+1)) h0 hy x
  have h2 := h.KH_pos hH hp n x h0 hy
  positivity

/-! ### The wrong branch -/

omit hH hp in
/-- y_n = y if n ≡ n₀ mod 2 and t - y otherwise. -/
def alt (n₀ n : ℕ) (y : ℝ) : ℝ := if Even (n + n₀) then y else h.t - y

omit hH hp in
theorem alt_self (n₀ : ℕ) (y : ℝ) : h.alt n₀ n₀ y = y := ite_eq_left (Even.add_self n₀)

omit hH hp in
theorem alt_succ (n₀ n : ℕ) (y : ℝ) : h.alt n₀ (n+1) y = h.t - h.alt n₀ n y := by
  unfold alt
  by_cases h1 : Even (n + n₀)
  · have h2 : ¬ Even (n + 1 + n₀) := by
      rw [show n + 1 + n₀ = n + n₀ + 1 by ring, Nat.even_add_one]; exact fun h => h h1
    rw [ite_eq_left h1, ite_eq_right h2]
  · have h2 : Even (n + 1 + n₀) := by
      rw [show n + 1 + n₀ = n + n₀ + 1 by ring, Nat.even_add_one]; exact h1
    rw [ite_eq_right h1, ite_eq_left h2]; ring

omit hH hp in
theorem alt_mem (n₀ n : ℕ) (y : ℝ) : h.alt n₀ n y = y ∨ h.alt n₀ n y = h.t - y := by
  unfold alt; split_ifs <;> simp

omit hH hp in
/-- The property of Lemma 5.2 at the point (x,y), for every n ≥ 2. -/
def Propagates (V : X → ℝ → ℝ) (I : ℕ → X → ℝ → ℝ) (x : X) (y : ℝ) : Prop :=
  ∀ n, 2 ≤ n → (h.E V I (n-1) x (h.t - y) ≠ 0 → h.E V I n x y ≤ -h.G I n x y) ∧
    (h.E V I (n-1) x (h.t - y) < 0 → h.E V I n x y = -h.G I n x y)

/-- (5.6): if E_{n₀}(x,y) ≠ 0 and the property of Lemma 5.2 holds at (x,y) and (x,t-y), then
V(nt + y_n) - V(nt - y_n) = I_{n+1}(x,y_n) + G_n(y_n) for all n ≥ n₀ + 2. -/
theorem wrong_branch (hI : h.Momentum H I) {V : X → ℝ → ℝ} {x : X} {y : ℝ} (h0 : 0 < y)
    (hy : y < h.t) (h1 : h.Propagates V I x y) (h2 : h.Propagates V I x (h.t - y)) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hE : h.E V I n₀ x y ≠ 0) (m : ℕ) :
    V x (((n₀ + 2 + m : ℕ) : ℝ) * h.t + h.alt n₀ (n₀ + 2 + m) y) -
      V x (((n₀ + 2 + m : ℕ) : ℝ) * h.t - h.alt n₀ (n₀ + 2 + m) y) =
        π * (conv μ (h.Ki (h.alt n₀ (n₀ + 2 + m) y)) (M.a (n₀ + 2 + m)) x +
          h.KH H (n₀ + m) (h.alt n₀ (n₀ + 2 + m) y) x) := by
  have hP : ∀ n, h.Propagates V I x (h.alt n₀ n y) := fun n => by
    rcases h.alt_mem n₀ n y with e | e <;> rw [e] <;> assumption
  have ha : ∀ n, 0 < h.alt n₀ n y ∧ h.alt n₀ n y < h.t := fun n => by
    rcases h.alt_mem n₀ n y with e | e <;> rw [e] <;> constructor <;> linarith
  have hback : ∀ n, h.t - h.alt n₀ (n+1) y = h.alt n₀ n y := fun n => by rw [h.alt_succ]; ring
  have hG : ∀ n, 2 ≤ n → 0 < h.G I n x (h.alt n₀ n y) := fun n hn => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact h.G_pos hH hp hI k x (ha _).1 (ha _).2
  have s1 : h.E V I (n₀+1) x (h.alt n₀ (n₀+1) y) < 0 := by
    have h3 := (hP (n₀+1) (n₀+1) (by omega)).1
    rw [Nat.add_sub_cancel, hback, h.alt_self] at h3
    linarith [h3 hE, hG (n₀+1) (by omega)]
  have s2 : ∀ m, h.E V I (n₀+2+m) x (h.alt n₀ (n₀+2+m) y) = -h.G I (n₀+2+m) x (h.alt n₀ (n₀+2+m) y) := by
    intro m
    induction m with
    | zero =>
      have h3 := (hP (n₀+2) (n₀+2) (by omega)).2
      rw [show n₀ + 2 - 1 = n₀ + 1 from rfl, hback (n₀+1)] at h3
      exact h3 s1
    | succ m ih =>
      have h3 := (hP (n₀+2+(m+1)) (n₀+2+(m+1)) (by omega)).2
      rw [show n₀ + 2 + (m+1) - 1 = n₀ + 2 + m from rfl, show n₀ + 2 + (m+1) = n₀ + 2 + m + 1 from rfl,
        hback (n₀+2+m)] at h3
      refine h3 ?_
      rw [ih]
      linarith [hG (n₀+2+m) (by omega)]
  have h4 := s2 m
  have h5 := h.I_add_G hH hI (n₀ + m) x (y := h.alt n₀ (n₀+2+m) y)
    (by rw [abs_of_pos (ha _).1]; exact (ha _).2)
  rw [show n₀ + m + 3 = n₀ + 2 + m + 1 by ring, show n₀ + m + 2 = n₀ + 2 + m by ring] at h5
  unfold E at h4
  linarith

end Heights
/-! ### The line and the circle -/

theorem log_norm_eq (z : ℂ) : Real.log ‖z‖ = Real.log (Complex.normSq z) / 2 := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  push_cast; ring

/-- 𝓗(x,u) = log |φ(x+iu)| for φ(w) = w/2. -/
def ULine (x u : ℝ) : ℝ := Real.log ‖((x:ℂ) + u * Complex.I) / 2‖

theorem ULine_eq (x u : ℝ) : ULine x u = Real.log ((x^2 + u^2) / 4) / 2 := by
  unfold ULine
  rw [log_norm_eq, map_div₀, Complex.normSq_add_mul_I]
  norm_num

theorem ULine_deriv (x : ℝ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (ULine x) (π * aLine u x) u := by
  have h1 : HasDerivAt (fun u : ℝ => (x^2 + u^2) / 4) (2 * u / 4) u := by
    simpa using ((hasDerivAt_pow 2 u).const_add (x^2)).div_const 4
  have h2 := (h1.log (by positivity)).div_const 2
  rw [show ULine x = fun u => Real.log ((x^2 + u^2) / 4) / 2 from funext (ULine_eq x)]
  refine h2.congr_deriv ?_
  have h3 : x^2 + u^2 ≠ 0 := by positivity
  unfold aLine
  field_simp

theorem normSq_sin_half (x u : ℝ) :
    Complex.normSq (Complex.sin (((x:ℂ) + u * Complex.I) / 2)) = (Real.cosh u - Real.cos x) / 2 := by
  have e : ((x:ℂ) + u * Complex.I) / 2 = ((x/2 : ℝ) : ℂ) + ((u/2 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [e, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh,
    ← Complex.ofReal_sinh, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.normSq_add_mul_I]
  have h1 := Real.cosh_sq (u/2)
  have h2 := Real.cosh_two_mul (u/2)
  have h3 := Real.cos_two_mul (x/2)
  have h4 := Real.sin_sq_add_cos_sq (x/2)
  rw [show 2 * (u/2) = u by ring] at h2
  rw [show 2 * (x/2) = x by ring] at h3
  nlinarith

/-- log |sin((x+iu)/2)| on the line, of period 2π in x. -/
def USin (u x : ℝ) : ℝ := Real.log ‖Complex.sin (((x:ℂ) + u * Complex.I) / 2)‖

theorem USin_eq (u x : ℝ) : USin u x = Real.log ((Real.cosh u - Real.cos x) / 2) / 2 := by
  unfold USin
  rw [log_norm_eq, normSq_sin_half]

theorem USin_periodic (u : ℝ) : Function.Periodic (USin u) (2 * π) := fun x => by
  rw [USin_eq, USin_eq, Real.cos_add_two_pi]

/-- 𝓗(x,u) = log |φ(x+iu)| for φ(w) = sin(w/2), x on the circle. -/
def UCirc (x : Circ) (u : ℝ) : ℝ := (USin_periodic u).lift x

theorem UCirc_coe (x u : ℝ) : UCirc (x : Circ) u = USin u x := rfl

theorem UCirc_deriv (x : Circ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (UCirc x) (π * aCirc u x) u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change HasDerivAt (UCirc (x : Circ)) (π * aCirc u (x : Circ)) u
  have h0 := den_pos hu x
  have h1 : HasDerivAt (fun u : ℝ => (Real.cosh u - Real.cos x) / 2) (Real.sinh u / 2) u :=
    ((Real.hasDerivAt_cosh u).sub_const _).div_const 2
  have h2 := (h1.log (by positivity)).div_const 2
  rw [show UCirc (x : Circ) = fun u => Real.log ((Real.cosh u - Real.cos x) / 2) / 2 from
    funext fun u => (UCirc_coe x u).trans (USin_eq u x)]
  refine h2.congr_deriv ?_
  rw [aCirc_coe]
  have h3 := h0.ne'
  have h4 := Real.pi_ne_zero
  field_simp

theorem cosh_mul_abs (t k : ℝ) : Real.cosh (t * |k|) = Real.cosh (t * k) := by
  rcases abs_choice k with e | e <;> rw [e]
  rw [mul_neg, Real.cosh_neg]

theorem line_s_tr (k : ℝ) : ∫ x : ℝ, Complex.exp (k * x * Complex.I) * ((sLine 1 x : ℝ) : ℂ) =
    ((1 / (2 * Real.cosh (1 * |k|)) : ℝ) : ℂ) := by
  rw [cosh_mul_abs, one_mul, ← (fourier_line k).1]
  simp only [sLine_one]

theorem line_κ_tr {y : ℝ} (hy : |y| < 1) (k : ℝ) :
    ∫ x : ℝ, Complex.exp (k * x * Complex.I) * ((kL 1 y x : ℝ) : ℂ) =
      ((Real.cosh (y * |k|) / Real.cosh (1 * |k|) : ℝ) : ℂ) := by
  rw [cosh_mul_abs, cosh_mul_abs]
  exact fourier_kL one_pos hy k

theorem circ_s_tr {t : ℝ} (ht : 0 < t) (k : ℤ) : ∫ x : Circ, ek k x * (sCirc t x : ℂ) =
    ((1 / (2 * Real.cosh (t * |(k:ℝ)|)) : ℝ) : ℂ) := by
  rw [cosh_mul_abs]
  exact fourier_sCirc ht k

theorem circ_κ_tr {t y : ℝ} (ht : 0 < t) (hy : |y| < t) (k : ℤ) :
    ∫ x : Circ, ek k x * (kC t y x : ℂ) =
      ((Real.cosh (y * |(k:ℝ)|) / Real.cosh (t * |(k:ℝ)|) : ℝ) : ℂ) := by
  rw [cosh_mul_abs, cosh_mul_abs]
  exact fourier_kC ht hy k

theorem line_κ_reg {y : ℝ} (hy : |y| < 1) : Reg volume (kL 1 y) := by
  obtain ⟨D, hD⟩ := lineModel.s_bm.bdd
  refine ⟨continuous_kL one_pos hy, integrable_kL one_pos hy, 2 / Real.cos (π / (2*1) * y) * D,
    fun x => ?_⟩
  rw [abs_of_pos (kL_pos one_pos hy x)]
  have h1 : ‖sLine 1 x‖ ≤ D := hD x
  rw [Real.norm_of_nonneg (sLine_pos one_pos x).le] at h1
  have h2 := cos_pos_of_lt one_pos hy
  exact (kL_le one_pos hy x).trans (mul_le_mul_of_nonneg_left h1 (by positivity))

theorem Reg.of_circ {f : Circ → ℝ} (hf : Continuous f) : Reg volume f := by
  obtain ⟨D, hD⟩ := (isCompact_range hf.abs).bddAbove
  exact ⟨hf, integrable_circ hf, D, fun x => hD ⟨x, rfl⟩⟩

theorem circ_κ_reg {t y : ℝ} (ht : 0 < t) (hy : |y| < t) : Reg volume (kC t y) :=
  Reg.of_circ (continuous_kC ht hy)

/-- The data of Section 5.2 at Δ = 1. -/
def lineHeights : Heights lineModel lineChars where
  t := 1
  t_pos := one_pos
  A := aLine
  A_reg := fun {Y} hY => ⟨continuous_aLine hY, integrable_aLine hY, 1 / (π * Y), fun x => by
    rw [abs_of_pos (aLine_pos hY x)]; exact aLine_le hY x⟩
  A_tr := fourier_aLine
  A_row := fun n => by rw [mul_one]; rfl
  s_tr := line_s_tr
  κ := kL 1
  κ_reg := line_κ_reg
  κ_pos := fun {y} hy x => kL_pos one_pos hy x
  κ_tr := line_κ_tr
  κ_le := fun {y₀} h0 => ⟨2 / Real.cos (π / (2*1) * y₀), fun y hy x => kL_le_unif one_pos h0 hy x⟩
  Ki := KiL 1
  Ki_cont := fun {y} hy => continuous_KiL one_pos hy
  Ki_zero := KiL_zero 1
  Ki_deriv := fun {y} hy x => hasDerivAt_KiL one_pos hy x
  Ki_le := fun {y} hy => ⟨_, KiL_abs_le one_pos hy⟩
  Ki_ge := fun {y} h0 hy x => (KiL_bounds one_pos h0 hy x).1
  U := ULine
  U_deriv := fun x {u} hu => ULine_deriv x hu

/-- The data of Section 5.2 for Δ > 1. -/
def circHeights (Δ : ℝ) (hΔ : 1 < Δ) : Heights (circleModel Δ hΔ) circChars where
  t := Real.arcosh Δ
  t_pos := Real.arcosh_pos hΔ
  A := aCirc
  A_reg := fun {Y} hY => Reg.of_circ (continuous_aCirc hY)
  A_tr := fourier_aCirc
  A_row := fun n => rfl
  s_tr := circ_s_tr (Real.arcosh_pos hΔ)
  κ := kC (Real.arcosh Δ)
  κ_reg := circ_κ_reg (Real.arcosh_pos hΔ)
  κ_pos := fun {y} hy x => kC_pos (Real.arcosh_pos hΔ) hy x
  κ_tr := circ_κ_tr (Real.arcosh_pos hΔ)
  κ_le := fun {y₀} h0 => ⟨2 / Real.cos (π / (2*Real.arcosh Δ) * y₀), fun y hy x =>
    kC_le_unif (Real.arcosh_pos hΔ) h0 hy x⟩
  Ki := KiC (Real.arcosh Δ)
  Ki_cont := fun {y} hy => continuous_KiC (Real.arcosh_pos hΔ) hy
  Ki_zero := KiC_zero (Real.arcosh Δ)
  Ki_deriv := fun {y} hy x => hasDerivAt_KiC (Real.arcosh_pos hΔ) hy x
  Ki_le := fun {y} hy => ⟨_, KiC_abs_le (Real.arcosh_pos hΔ) hy⟩
  Ki_ge := fun {y} h0 hy x => KiC_ge (Real.arcosh_pos hΔ) h0 hy x
  U := UCirc
  U_deriv := fun x {u} hu => UCirc_deriv x hu

#print axioms Heights.kernel_identity
#print axioms Heights.hasDerivAt_G
#print axioms Heights.G_pos
#print axioms Heights.wrong_branch
#print axioms lineHeights
#print axioms circHeights
end XXZ.AnnalsGibbs.TBA.Axis
end
