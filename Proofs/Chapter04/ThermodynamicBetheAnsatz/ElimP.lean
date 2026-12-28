import AnnalsGibbs.ClaudeTBACloseP
import AnnalsGibbs.ClaudeTBASource
import AnnalsGibbs.ClaudeTBAInvert
import AnnalsGibbs.ClaudeTBAGap

/-!
The elimination at rational angles in the proof of Proposition 4.6 (08_easyplane.tex:193-243), from the relations of the finite
chain in `FusionP`.

For a finite table with J_* rows and finitely many pairs of dimensions D_k of the table with displacements λ_ν, the quotients of
the transfer eigenvalues give e^{l_j} and e^{h_j} after the common factors are cancelled.  The following is proved for all
sufficiently small λ, all rows j and all real x.

* e^{h_j} = 1 + e^{l_j} in ordinary rows by (3.21), and e^{h_j} = 1 + 2 cosh(γ) e^{l_j} + e^{2l_j} in the terminal row by (4.29),
  with the values (4.24) at λ = 0.
* With G_l = δ log 𝒯̃_l at the phase φ_l, w_j = δh_j - R_j = G_D(x + iπc) + G_D(x - iπc) - G_v(x + iπd) - G_v(x - iπd);
  δl_j - B_j = G_u + G_{D+v} - G_v(x + iπd) - G_v(x - iπd) for j < J_*, and δl_j - B_j = G_u - G_v for j = J_*.
* δl = 𝒦δh + B - 𝒦R with the operator 𝒦 of (4.21), and δ log Λ = (s_α * (δh_1 - R_1))(0).

The parts are: transforms of functions holomorphic in a strip with the decay e^{-|Re y|/2}, and the elimination for functions G_l
with G_1 = 0, whose algebra is `nearest_neighbour`; the removed factors at small displacements; the functions l_j and h_j; the
closed strips; the limits of the quotients; Λ and the conclusions `elimination_plane` and `elimination_rational`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus
open Column (LogLe sum_log card_le log_shift)

/-! ### Transforms of functions holomorphic in a strip -/

/-- ∫ exp(iκw) f(w) dw for a complex function f. -/
def cft (f : ℝ → ℂ) (κ : ℝ) : ℂ := ∫ w : ℝ, Complex.exp (κ * w * Complex.I) * f w

theorem cft_int {f : ℝ → ℂ} (hf : Integrable f) (κ : ℝ) : Integrable fun w : ℝ => Complex.exp (κ * w * Complex.I) * f w := by
  have hce : Continuous fun w : ℝ => Complex.exp (κ * w * Complex.I) := by fun_prop
  exact hf.bdd_mul (c := 1) hce.aestronglyMeasurable (Eventually.of_forall fun w => (norm_osc κ w).le)

/-- The transform of the real part. -/
theorem ft_re {f : ℝ → ℂ} (hf : Integrable f) (κ : ℝ) : ft (fun x => (f x).re) κ = (cft f κ + conj (cft f (-κ))) / 2 := by
  have h1 : conj (cft f (-κ)) = ∫ w : ℝ, Complex.exp (κ * w * Complex.I) * conj (f w) := by
    unfold cft
    rw [← integral_conj]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [map_mul, ← Complex.exp_conj]
    congr 2
    simp
  have h2 : Integrable fun w : ℝ => Complex.exp (κ * w * Complex.I) * conj (f w) := by
    refine cft_int (f := fun w => conj (f w)) ?_ κ
    exact Complex.conjCLE.toContinuousLinearMap.integrable_comp hf
  rw [h1]
  unfold cft ft
  rw [← integral_add (cft_int hf κ) h2, eq_div_iff (two_ne_zero' ℂ), ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  beta_reduce
  rw [← mul_add, Complex.add_conj]
  push_cast; ring

/-- F is holomorphic at every point of the closed strip |Im y| ≤ b and decays like e^{-|Re y|/2} there. -/
structure Dec (b : ℝ) (F : ℂ → ℂ) : Prop where
  diff : ∀ y : ℂ, |y.im| ≤ b → DifferentiableAt ℂ F y
  bdd : ∃ C, ∀ y : ℂ, |y.im| ≤ b → ‖F y‖ ≤ C * (Real.cosh (1/2 * y.re))⁻¹

namespace Dec
variable {b : ℝ} {F : ℂ → ℂ}

theorem zero (b : ℝ) : Dec b fun _ => 0 :=
  ⟨fun _ _ => differentiableAt_const _, 0, fun y _ => by rw [norm_zero, zero_mul]⟩

theorem mono (h : Dec b F) {b' : ℝ} (hb : b' ≤ b) : Dec b' F :=
  ⟨fun y hy => h.diff y (hy.trans hb), h.bdd.imp fun _ hC y hy => hC y (hy.trans hb)⟩

theorem const_mul (h : Dec b F) (a : ℂ) : Dec b fun y => a * F y := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨fun y hy => (h.diff y hy).const_mul a, ‖a‖ * C, fun y hy => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg _)

theorem mem_line {b' : ℝ} (hb : |b'| ≤ b) (x : ℝ) : |((x:ℂ) + b' * Complex.I).im| ≤ b := by simpa using hb

theorem cont (h : Dec b F) {b' : ℝ} (hb : |b'| ≤ b) : Continuous fun x : ℝ => F (x + b' * Complex.I) :=
  continuous_iff_continuousAt.2 fun x =>
    ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + b' * Complex.I) (h.diff _ (mem_line hb x)).continuousAt (by fun_prop)

theorem int (h : Dec b F) {b' : ℝ} (hb : |b'| ≤ b) : Integrable fun x : ℝ => F (x + b' * Complex.I) := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ((integrable_sech (c := 1/2) (by norm_num)).const_mul C).mono' (h.cont hb).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have := hC _ (mem_line hb x)
  simpa using this

theorem bdd' (h : Dec b F) {b' : ℝ} (hb : |b'| ≤ b) : ∃ C, ∀ x : ℝ, ‖F (x + b' * Complex.I)‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.bdd
  refine ⟨|C|, fun x => (hC _ (mem_line hb x)).trans ?_⟩
  have h1 : (Real.cosh (1/2 * ((x:ℂ) + b' * Complex.I).re))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h2 : 0 < (Real.cosh (1/2 * ((x:ℂ) + b' * Complex.I).re))⁻¹ := by positivity
  calc _ ≤ |C| * (Real.cosh (1/2 * ((x:ℂ) + b' * Complex.I).re))⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = _ := mul_one _

/-- The transform on a shifted line. -/
theorem cft_line (h : Dec b F) {b' : ℝ} (hb : |b'| ≤ b) (κ : ℝ) :
    cft (fun x => F (x + b' * Complex.I)) κ = Real.exp (b' * κ) * cft (fun x => F x) κ := by
  obtain ⟨C, hC⟩ := h.bdd
  have hd : ∀ w : ℂ, |w.im| ≤ |b'| → DifferentiableAt ℂ (fun w : ℂ => Complex.exp (κ * w * Complex.I) * F w) w := fun w hw => by
    have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (κ * w * Complex.I)) w := by fun_prop
    exact h2.fun_mul (h.diff w (hw.trans hb))
  have hB : ∀ w : ℂ, |w.im| ≤ |b'| → ‖Complex.exp (κ * w * Complex.I) * F w‖ ≤
      Real.exp (|κ| * b) * C * (Real.cosh (1/2 * w.re))⁻¹ := fun w hw => by
    rw [norm_mul]
    exact (mul_le_mul (norm_osc_factor κ (hw.trans hb)) (hC w (hw.trans hb)) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
      (mul_assoc _ _ _).symm
  have h1 := line_shift (c := 1/2) (by norm_num) hd hB
  unfold cft
  rw [← h1, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  beta_reduce
  rw [← mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
  congr 2
  push_cast
  linear_combination (-(κ:ℂ) * b') * Complex.I_mul_I

/-- The real part of F(x + ib) + F(x - ib) has the transform 2 cosh(bκ) times that of the real part of F. -/
theorem re_pair (h : Dec b F) (hb : 0 ≤ b) (κ : ℝ) :
    ft (fun x => (F (x + b * Complex.I) + F (x - b * Complex.I)).re) κ =
      (2 * Real.cosh (b * κ) : ℝ) * ft (fun x => (F x).re) κ := by
  have a1 : |b| ≤ b := (abs_of_nonneg hb).le
  have a2 : |-b| ≤ b := by rw [abs_neg]; exact a1
  have a0 : |(0:ℝ)| ≤ b := by rwa [abs_zero]
  have i1 := h.int a1
  have i2 := h.int a2
  have i0 := h.int a0
  have e0 : (fun x : ℝ => F (x + (0:ℝ) * Complex.I)) = fun x : ℝ => F x := by funext x; simp
  rw [e0] at i0
  have e2 : ∀ x : ℝ, F (x - b * Complex.I) = F (x + (-b : ℝ) * Complex.I) := fun x => by congr 1; push_cast; ring
  simp only [e2]
  have key : ∀ κ : ℝ, cft (fun x : ℝ => F (x + b * Complex.I) + F (x + (-b : ℝ) * Complex.I)) κ =
      (2 * Real.cosh (b * κ) : ℝ) * cft (fun x => F x) κ := by
    intro κ
    have h3 : cft (fun x : ℝ => F (x + b * Complex.I) + F (x + (-b : ℝ) * Complex.I)) κ =
        cft (fun x : ℝ => F (x + b * Complex.I)) κ + cft (fun x : ℝ => F (x + (-b : ℝ) * Complex.I)) κ := by
      unfold cft
      rw [← integral_add (cft_int i1 κ) (cft_int i2 κ)]
      simp only [mul_add]
    rw [h3, h.cft_line a1, h.cft_line a2, Real.cosh_eq, show -(b * κ) = -b * κ by ring]
    push_cast; ring
  have i12 : Integrable fun x : ℝ => F (x + b * Complex.I) + F (x + (-b : ℝ) * Complex.I) := i1.add i2
  rw [ft_re i12, ft_re i0, key, key, map_mul, Complex.conj_ofReal, mul_neg, Real.cosh_neg]
  ring

theorem ci_re (h : Dec b F) {b' : ℝ} (hb : |b'| ≤ b) : CI fun x : ℝ => (F (x + b' * Complex.I)).re := by
  obtain ⟨C, hC⟩ := h.bdd' hb
  exact ⟨Complex.continuous_re.comp (h.cont hb), (h.int hb).re, C, fun x => (Complex.abs_re_le_norm _).trans (hC x)⟩

theorem ci_re0 (h : Dec b F) (hb : 0 ≤ b) : CI fun x : ℝ => (F x).re := by
  have := h.ci_re (b' := 0) (by rwa [abs_zero])
  simpa using this

theorem ci_pair (h : Dec b F) (hb : 0 ≤ b) : CI fun x : ℝ => (F (x + b * Complex.I) + F (x - b * Complex.I)).re := by
  have h1 := (h.ci_re (b' := b) (abs_of_nonneg hb).le).add (h.ci_re (b' := -b) (by rw [abs_neg]; exact (abs_of_nonneg hb).le))
  have e : (fun x : ℝ => (F (x + b * Complex.I) + F (x - b * Complex.I)).re) =
      fun x : ℝ => (F (x + b * Complex.I)).re + (F (x + (-b : ℝ) * Complex.I)).re := by
    funext x
    rw [Complex.add_re, show (x:ℂ) + (-b : ℝ) * Complex.I = x - b * Complex.I by push_cast; ring]
  rw [e]; exact h1

end Dec

/-! ### The operator 𝒦 on functions with complex transforms -/

section Symbol
variable {α : ℝ} {N : ℕ∞}

/-- The transform of 𝒦h for real functions h_i with complex transforms. -/
theorem ft_KP_complex (hL : IsLen α N) {h : ℕ → ℝ → ℝ} (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (h i)) (k : ℝ)
    {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : ft (KP α N h j) k =
      (KF α N k (fun i => (ft (h i) k).re) j : ℂ) + (KF α N k (fun i => (ft (h i) k).im) j : ℂ) * Complex.I := by
  obtain ⟨p1, p2, p3⟩ := KP_parts hL hh h1 h2
  have hc := hL.c_pos h1 h2
  have q1 : CI fun x => if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (h (j-1)) x else 0 := CI.ite fun h3 => (p1 h3).smul _
  have q2 : CI fun x => if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h (j+1)) x else 0 := CI.ite p2
  have q3 : CI fun x => if (row α j).sw then conv (dP (row α j).c (row α j).d) (h j) x else 0 := CI.ite p3
  have e : KP α N h j = fun x => ((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (h (j-1)) x else 0) +
      (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (h (j+1)) x else 0)) +
      if (row α j).sw then conv (dP (row α j).c (row α j).d) (h j) x else 0 := rfl
  have hz : ∀ i, ft (h i) k = ((ft (h i) k).re : ℂ) + ((ft (h i) k).im : ℂ) * Complex.I := fun i => (Complex.re_add_im _).symm
  rw [e, ft_add (q1.add q2).int q3.int, ft_add q1.int q2.int, ft_ite, ft_ite, ft_ite]
  have t1 : (if 2 ≤ j then ft (fun x => (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (h (j-1)) x) k else 0) =
      (((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c k) * (ft (h (j-1)) k).re) else 0 : ℝ) : ℂ)) +
      ((if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (1 / (2 * Ch (row α j).c k) * (ft (h (j-1)) k).im) else 0 : ℝ) : ℂ) *
        Complex.I := by
    split_ifs with h3
    · have h4 : ((j-1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast Nat.sub_le j 1) h2
      rw [ft_smul, ft_conv (den_sP hc).int (hh (j-1) (by omega) h4).int, ft_sP hc]
      conv_lhs => rw [hz (j-1)]
      push_cast; ring
    · simp
  have t2 : (if (j:ℕ∞) < N then ft (fun x => conv (sP (row α (j+1)).c) (h (j+1)) x) k else 0) =
      ((if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c k) * (ft (h (j+1)) k).re else 0 : ℝ) : ℂ) +
      ((if (j:ℕ∞) < N then 1 / (2 * Ch (row α (j+1)).c k) * (ft (h (j+1)) k).im else 0 : ℝ) : ℂ) * Complex.I := by
    split_ifs with h3
    · have h4 := hL.succ_le h3
      have hc' := hL.c_pos (show 1 ≤ j+1 by omega) h4
      rw [ft_conv (den_sP hc').int (hh (j+1) (by omega) h4).int, ft_sP hc']
      conv_lhs => rw [hz (j+1)]
      push_cast; ring
    · simp
  have t3 : (if (row α j).sw then ft (fun x => conv (dP (row α j).c (row α j).d) (h j) x) k else 0) =
      ((if (row α j).sw then Ch ((row α j).c - (row α j).d) k / (2 * Ch (row α j).c k * Ch (row α j).d k) *
        (ft (h j) k).re else 0 : ℝ) : ℂ) +
      ((if (row α j).sw then Ch ((row α j).c - (row α j).d) k / (2 * Ch (row α j).c k * Ch (row α j).d k) *
        (ft (h j) k).im else 0 : ℝ) : ℂ) * Complex.I := by
    split_ifs with h3
    · rw [ft_conv (den_dP hc h3.1).int (hh j h1 h2).int, ft_dP hc h3.1]
      conv_lhs => rw [hz j]
      push_cast; ring
    · simp
  rw [t1, t2, t3]
  unfold KF
  push_cast
  ring

end Symbol

/-! ### The elimination -/

section Elimination
variable {α : ℝ} {J : ℕ}

/-- w_j = G_D(x + iπc) + G_D(x - iπc) - G_v(x + iπd) - G_v(x - iπd). -/
def WG (α : ℝ) (G : ℕ → ℂ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  G (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I) + G (dimD α j) (x - (π * (row α j).c : ℝ) * Complex.I) -
    (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) + G (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I))

/-- G_u + G_{D+v} - G_v(x + iπd) - G_v(x - iπd) for j < J, and G_u - G_v for j = J. -/
def VG (α : ℝ) (J : ℕ) (G : ℕ → ℂ → ℂ) (j : ℕ) (x : ℝ) : ℂ :=
  if j < J then G (row α j).u x + G (dimD α j + (row α j).v) x -
    (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) + G (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I))
  else G (row α j).u x - G (row α j).v x

/-- A function for each length of the table, zero at the length one, holomorphic with decay in the closed strip of half-width
πc_i at the length D_i. -/
structure Strips (α : ℝ) (J : ℕ) (G : ℕ → ℂ → ℂ) : Prop where
  one : ∀ y, G 1 y = 0
  dec : ∀ i, 1 ≤ i → i ≤ J → Dec (π * (row α i).c) (G (dimD α i))

namespace Strips
variable {G : ℕ → ℂ → ℂ} (S : Strips α J G) (hL : IsLen α J)
include S

theorem const_mul (a : ℂ) : Strips α J fun D y => a * G D y :=
  ⟨fun y => by rw [S.one, mul_zero], fun i h1 h2 => (S.dec i h1 h2).const_mul a⟩

include hL

theorem dec_v {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : Dec (π * (row α j).d) (G (row α j).v) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  rcases (lengths h j hj hJ).1 with h1 | ⟨i, a1, a2, a3, -, a5⟩
  · rw [h1, funext S.one]; exact Dec.zero _
  · rw [a3]
    refine (S.dec i a1 (by omega)).mono (mul_le_mul_of_nonneg_left (le_trans ?_ a5) Real.pi_pos.le)
    have := (h.inv j hJ).c_pos
    simp only [Step.d]; linarith

theorem dec_u {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : Dec 0 (G (row α j).u) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  rcases (lengths h j hj hJ).2 with h1 | ⟨i, a1, a2, a3, -⟩
  · rw [h1, funext S.one]; exact Dec.zero _
  · rw [a3]
    exact (S.dec i a1 (by omega)).mono (mul_nonneg Real.pi_pos.le (h.inv i (by omega)).c_pos.le)

theorem dec_next {j : ℕ} (hj : 1 ≤ j) (hJ : j < J) : Dec 0 (G (dimD α j + (row α j).v)) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  rw [← (next_phase hL.le_half hj).1]
  exact (S.dec (j+1) (by omega) hJ).mono (mul_nonneg Real.pi_pos.le (h.inv (j+1) hJ).c_pos.le)

/-- The real part of the elimination: 𝒦w = V. -/
theorem elim_re {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    KP α J (fun i x => (WG α G i x).re) j x = (VG α J G j x).re := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have c0 : ∀ i, i ≤ J → 0 ≤ π * (row α i).c := fun i hi => mul_nonneg Real.pi_pos.le (h.inv i hi).c_pos.le
  have d0 : ∀ i, i ≤ J → 0 ≤ π * (row α i).d := fun i hi => mul_nonneg Real.pi_pos.le (h.inv i hi).d_nonneg
  have ciW : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ J → CI fun x => (WG α G i x).re := by
    intro i h1 h2
    have h2' : i ≤ J := by exact_mod_cast h2
    have e := ((S.dec i h1 h2').ci_pair (c0 i h2')).add (((S.dec_v hL h1 h2').ci_pair (d0 i h2')).smul (-1))
    refine Eq.mp (congrArg CI (funext fun x => ?_)) e
    unfold WG
    rw [Complex.sub_re]; ring
  have hj2 : (j:ℕ∞) ≤ J := by exact_mod_cast hJ
  have cv := S.dec_v hL hj hJ
  have cu := S.dec_u hL hj hJ
  have ftW : ∀ (κ : ℝ) (i : ℕ), 1 ≤ i → i ≤ J → ft (fun x => (WG α G i x).re) κ =
      (2 * Ch (row α i).c κ : ℝ) * ft (fun x => (G (dimD α i) x).re) κ -
        (2 * Ch (row α i).d κ : ℝ) * ft (fun x => (G (row α i).v x).re) κ := by
    intro κ i h1 h2
    have p1 := S.dec i h1 h2
    have p2 := S.dec_v hL h1 h2
    have e : (fun x => (WG α G i x).re) = fun x : ℝ =>
        (G (dimD α i) (x + (π * (row α i).c : ℝ) * Complex.I) + G (dimD α i) (x - (π * (row α i).c : ℝ) * Complex.I)).re +
        (-1) * (G (row α i).v (x + (π * (row α i).d : ℝ) * Complex.I) +
          G (row α i).v (x - (π * (row α i).d : ℝ) * Complex.I)).re := by
      funext x; unfold WG; rw [Complex.sub_re]; ring
    rw [e, ft_add (p1.ci_pair (c0 i h2)).int ((p2.ci_pair (d0 i h2)).smul (-1)).int, ft_smul, p1.re_pair (c0 i h2),
      p2.re_pair (d0 i h2)]
    unfold Ch
    push_cast; ring
  have ciV : CI fun x => (VG α J G j x).re := by
    unfold VG
    split_ifs with h3
    · have e := ((cu.ci_re0 le_rfl).add ((S.dec_next hL hj h3).ci_re0 le_rfl)).add ((cv.ci_pair (d0 j hJ)).smul (-1))
      refine Eq.mp (congrArg CI (funext fun x => ?_)) e
      simp only [Complex.sub_re, Complex.add_re]; ring
    · have e := (cu.ci_re0 le_rfl).add ((cv.ci_re0 (d0 j hJ)).smul (-1))
      refine Eq.mp (congrArg CI (funext fun x => ?_)) e
      rw [Complex.sub_re]; ring
  refine congrFun (ft_inj (ci_KP hL ciW hj hj2) ciV fun κ => ?_) x
  set φ : ℕ → ℂ := fun D => ft (fun x => (G D x).re) κ with hφ
  have φ1 : φ 1 = 0 := by
    have : (fun x : ℝ => (G 1 x).re) = fun _ => 0 := by funext x; rw [S.one]; rfl
    rw [hφ]; beta_reduce; rw [this, ft_zero]
  have hw : ∀ i, 1 ≤ i → i ≤ J → (ft (fun x => (WG α G i x).re) κ).re = wG α κ (fun D => (φ D).re) i ∧
      (ft (fun x => (WG α G i x).re) κ).im = wG α κ (fun D => (φ D).im) i := by
    intro i h1 h2
    rw [ftW κ i h1 h2]
    unfold wG
    rw [ite_eq_right (by omega), ite_eq_right (by omega), Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact ⟨rfl, rfl⟩
  have n1 := nearest_neighbour hL κ (G := fun D => (φ D).re) (by rw [φ1]; rfl) hj hj2
  have n2 := nearest_neighbour hL κ (G := fun D => (φ D).im) (by rw [φ1]; rfl) hj hj2
  have hs : (j:ℕ∞) < J → j + 1 ≤ J := fun h3 => by exact_mod_cast hL.succ_le h3
  have k1 : KF α J κ (fun i => (ft (fun x => (WG α G i x).re) κ).re) j = KF α J κ (wG α κ fun D => (φ D).re) j :=
    KF_congr (fun h3 => (hw (j-1) (by omega) (by omega)).1) (fun h3 => (hw (j+1) (by omega) (hs h3)).1) (hw j hj hJ).1
  have k2 : KF α J κ (fun i => (ft (fun x => (WG α G i x).re) κ).im) j = KF α J κ (wG α κ fun D => (φ D).im) j :=
    KF_congr (fun h3 => (hw (j-1) (by omega) (by omega)).2) (fun h3 => (hw (j+1) (by omega) (hs h3)).2) (hw j hj hJ).2
  rw [ft_KP_complex hL ciW κ hj hj2, k1, k2, n1, n2]
  have hr : ∀ D, φ D = ((φ D).re : ℂ) + ((φ D).im : ℂ) * Complex.I := fun D => (Complex.re_add_im _).symm
  by_cases h3 : j < J
  · have h3' : (j:ℕ∞) < J := by exact_mod_cast h3
    rw [ite_eq_left h3', ite_eq_left h3']
    have e : (fun x => (VG α J G j x).re) = fun x : ℝ => ((G (row α j).u x).re + (G (dimD α j + (row α j).v) x).re) +
        (-1) * (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) +
          G (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I)).re := by
      funext x; unfold VG; rw [ite_eq_left h3]; simp only [Complex.sub_re, Complex.add_re]; ring
    have i1 := cu.ci_re0 le_rfl
    have i2 := (S.dec_next hL hj h3).ci_re0 le_rfl
    rw [e, ft_add (i1.add i2).int ((cv.ci_pair (d0 j hJ)).smul (-1)).int, ft_add i1.int i2.int, ft_smul, cv.re_pair (d0 j hJ)]
    change _ = φ (row α j).u + φ (dimD α j + (row α j).v) + _ * (_ * φ (row α j).v)
    conv_rhs => rw [hr (row α j).u, hr (dimD α j + (row α j).v), hr (row α j).v]
    unfold dimD Ch
    push_cast; ring
  · have h3' : ¬ (j:ℕ∞) < J := by exact_mod_cast h3
    rw [ite_eq_right h3', ite_eq_right h3']
    have e : (fun x => (VG α J G j x).re) = fun x : ℝ => (G (row α j).u x).re + (-1) * (G (row α j).v x).re := by
      funext x; unfold VG; rw [ite_eq_right h3, Complex.sub_re]; ring
    rw [e, ft_add (cu.ci_re0 le_rfl).int ((cv.ci_re0 (d0 j hJ)).smul (-1)).int, ft_smul]
    change _ = φ (row α j).u + _ * φ (row α j).v
    conv_rhs => rw [hr (row α j).u, hr (row α j).v]
    push_cast; ring

/-- **The elimination** (08_easyplane.tex:229-240): 𝒦w = V on complex functions. -/
theorem elim {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) : KPc α J (WG α G) j x = VG α J G j x := by
  have h1 := S.elim_re hL hj hJ x
  have h2 := (S.const_mul (-Complex.I)).elim_re hL hj hJ x
  have e1 : (fun i x => (WG α (fun D y => -Complex.I * G D y) i x).re) = fun i x => (WG α G i x).im := by
    funext i x
    unfold WG
    simp
  have e2 : (VG α J (fun D y => -Complex.I * G D y) j x).re = (VG α J G j x).im := by
    unfold VG
    split_ifs
    · simp
    · simp; ring
  rw [e1, e2] at h2
  exact Complex.ext h1 h2

end Strips

end Elimination

/-! ### The scalar factors for small displacements -/

section Scalars
variable {α : ℝ} {N : ℕ∞}

/-- |φ(x + iθ)| ≥ ½ |sin(θ/2)| e^{|x|/2}. -/
theorem phi_line_low (x θ : ℝ) : |Real.sin (θ/2)| / 2 * wt 1 x ≤ ‖Raw.phiH (x + θ * Complex.I)‖ := by
  have h1 : (Raw.phiH (x + θ * Complex.I)).im = Real.cosh (x/2) * Real.sin (θ/2) := by
    unfold Raw.phiH
    have e : ((x:ℂ) + θ * Complex.I)/2 = ((x/2 : ℝ) : ℂ) + ((θ/2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [e, Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I, ← Complex.ofReal_sinh, ← Complex.ofReal_cosh,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.add_im,
      Complex.ofReal_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one]
  have h2 := Complex.abs_im_le_norm (Raw.phiH (x + θ * Complex.I))
  rw [h1, abs_mul, abs_of_pos (Real.cosh_pos _)] at h2
  have h3 : wt 1 x ≤ 2 * Real.cosh (x/2) := by
    unfold wt
    rw [Complex.ofReal_re, one_mul, ← Real.cosh_abs (x/2), abs_div, abs_two, Real.cosh_eq]
    linarith [Real.exp_pos (-(|x|/2))]
  nlinarith [abs_nonneg (Real.sin (θ/2))]

/-- A scalar factor q(x, λ) with no zero at λ = 0 and with logarithm log(q(x, λ)/q(x, 0)) = o(1) e^{-|x|/2} as λ → 0, uniformly
for real x. -/
structure ScalS (q : ℂ → ℂ → ℂ) : Prop where
  ne : ∀ x : ℝ, q x 0 ≠ 0
  small : ∀ ε > 0, ∀ᶠ lam in 𝓝 (0:ℂ), ∀ x : ℝ, LogLe (q x lam / q x 0) (ε * wt (-1) x)

namespace ScalS

theorem one : ScalS fun _ _ => 1 :=
  ⟨fun _ => one_ne_zero, fun ε hε => Eventually.of_forall fun lam x => by
    rw [div_one]; exact LogLe.one.mono (mul_pos hε (wt_pos _ _)).le⟩

theorem mul {p q : ℂ → ℂ → ℂ} (hp : ScalS p) (hq : ScalS q) : ScalS fun x lam => p x lam * q x lam := by
  refine ⟨fun x => mul_ne_zero (hp.ne x) (hq.ne x), fun ε hε => ?_⟩
  filter_upwards [hp.small (ε/2) (half_pos hε), hq.small (ε/2) (half_pos hε)] with lam h1 h2 x
  rw [mul_div_mul_comm]
  exact ((h1 x).mul (h2 x)).mono (le_of_eq (by ring))

theorem prod {κ : Type*} (s : Finset κ) {q : κ → ℂ → ℂ → ℂ} (h : ∀ i ∈ s, ScalS (q i)) :
    ScalS fun x lam => ∏ i ∈ s, q i x lam := by
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- One edge angle on each of the two sites. -/
theorem pair {θ θ' : ℝ} (h : Real.sin (θ/2) ≠ 0) (h' : Real.sin (θ'/2) ≠ 0) :
    ScalS fun x lam => Raw.phiH (x + θ * Complex.I + lam/2) * Raw.phiH (x + θ' * Complex.I - lam/2) := by
  have s1 : 0 < |Real.sin (θ/2)| := abs_pos.2 h
  have s2 : 0 < |Real.sin (θ'/2)| := abs_pos.2 h'
  have n1 : ∀ (θ : ℝ), Real.sin (θ/2) ≠ 0 → ∀ x : ℝ, Raw.phiH (x + θ * Complex.I) ≠ 0 := fun θ h x =>
    norm_pos_iff.1 (lt_of_lt_of_le (mul_pos (half_pos (abs_pos.2 h)) (wt_pos _ _)) (phi_line_low x θ))
  refine ⟨fun x => ?_, fun ε hε => ?_⟩
  · rw [zero_div, add_zero, sub_zero]
    exact mul_ne_zero (n1 θ h x) (n1 θ' h' x)
  set K : ℂ → ℂ := fun lam => (Complex.cosh ((θ - θ') * Complex.I/2) - Complex.cosh ((θ - θ') * Complex.I/2 + lam/2)) / 2 with hK
  have hK0 : Tendsto K (𝓝 0) (𝓝 0) := by
    have hc : Continuous K := by rw [hK]; fun_prop
    exact hc.tendsto' 0 0 (by rw [hK]; simp)
  set m := |Real.sin (θ/2)| / 2 * (|Real.sin (θ'/2)| / 2) with hm
  have hm0 : 0 < m := by positivity
  set δ := min (ε * (2/3)) (1/2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by norm_num)
  have h1 := hK0.eventually (Metric.ball_mem_nhds (0:ℂ) (mul_pos hδ0 hm0))
  filter_upwards [h1] with lam h2 x
  rw [dist_zero_right] at h2
  have w0 := wt_pos (-1) x
  have w1 : wt (-1) x ≤ 1 := (wt_mono (by norm_num) _).trans (wt_zero _).le
  have e1 := phi_pair (x + θ * Complex.I) (x + θ' * Complex.I) (lam/2)
  rw [show (x + θ * Complex.I - (x + θ' * Complex.I))/2 = (θ - θ') * Complex.I/2 by ring] at e1
  have e2 : Raw.phiH (x + θ * Complex.I + lam/2) * Raw.phiH (x + θ' * Complex.I - lam/2) /
      (Raw.phiH (x + θ * Complex.I + 0/2) * Raw.phiH (x + θ' * Complex.I - 0/2)) - 1 =
        K lam / (Raw.phiH (x + θ * Complex.I) * Raw.phiH (x + θ' * Complex.I)) := by
    have := mul_ne_zero (n1 θ h x) (n1 θ' h' x)
    rw [zero_div, add_zero, sub_zero, e1, div_sub_one this, add_sub_cancel_left]
  have low : m * wt 2 x ≤ ‖Raw.phiH (x + θ * Complex.I) * Raw.phiH (x + θ' * Complex.I)‖ := by
    rw [norm_mul, show (2:ℝ) = 1 + 1 by norm_num, wt_add]
    calc _ = (|Real.sin (θ/2)| / 2 * wt 1 x) * (|Real.sin (θ'/2)| / 2 * wt 1 x) := by rw [hm]; ring
      _ ≤ _ := mul_le_mul (phi_line_low x θ) (phi_line_low x θ') (mul_pos (half_pos s2) (wt_pos _ _)).le (norm_nonneg _)
  have pos : 0 < m * wt 2 x := mul_pos hm0 (wt_pos _ _)
  have e3 : ‖Raw.phiH (x + θ * Complex.I + lam/2) * Raw.phiH (x + θ' * Complex.I - lam/2) /
      (Raw.phiH (x + θ * Complex.I + 0/2) * Raw.phiH (x + θ' * Complex.I - 0/2)) - 1‖ ≤ δ * wt (-1) x := by
    rw [e2, norm_div, div_le_iff₀ (pos.trans_le low)]
    calc ‖K lam‖ ≤ δ * m := h2.le
      _ = δ * m * 1 := (mul_one _).symm
      _ ≤ δ * m * wt 1 x := mul_le_mul_of_nonneg_left (wt_one _) (by positivity)
      _ = δ * wt (-1) x * (m * wt 2 x) := by
        rw [show (1:ℝ) = -1 + 2 by norm_num, wt_add]; norm_num; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left low (by positivity)
  refine (LogLe.of_near e3 ?_).mono ?_
  · calc δ * wt (-1) x ≤ δ * 1 := mul_le_mul_of_nonneg_left w1 hδ0.le
      _ ≤ 1/2 := by rw [mul_one]; exact min_le_right _ _
  · have : δ ≤ ε * (2/3) := min_le_left _ _
    nlinarith

/-- The two sites of a pair at a phase whose edge angles are not multiples of 2π. -/
theorem sites {n : ℕ} {θ δ : ℝ} (hδ : 0 < δ) (hs : ∀ i ≤ n, ∀ m : ℤ, δ ≤ |θ + ((n:ℝ) - 2 * i) * (π*α) - 2 * π * m|) :
    ScalS fun x lam => sites α x lam n θ := by
  have hne : ∀ i ≤ n, Real.sin ((θ + ((n:ℝ) - 2 * i) * (π*α))/2) ≠ 0 := by
    intro i hi h0
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.1 h0
    have h1 := hs i hi m
    rw [show θ + ((n:ℝ) - 2 * i) * (π*α) - 2 * π * m = 0 by linear_combination -2 * hm, abs_zero] at h1
    linarith
  simp only [sites_edges]
  exact prod _ fun i hi => pair (hne i (Finset.mem_range.1 hi).le) (hne (i+1) (Finset.mem_range.1 hi))

variable (hL : IsLen α N) {k j : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ N) (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N)
include hL

theorem siteU {i J : ℕ} (h3 : 1 ≤ i) (h4 : i ≤ J) (h5 : (J:ℕ∞) ≤ N) (t : ℝ) (h6 : |t| < (row α i).A) :
    ScalS fun x lam => Src.sites α x lam (row α i).u (π - phU α i + π * t) :=
  sites (mul_pos Real.pi_pos (sub_pos.2 h6)) fun _ hn m => sep_U (hL.adm (h3.trans h4) h5) h3 h4 t hn m

theorem siteUU {i J : ℕ} (h3 : 1 ≤ i) (h4 : i ≤ J) (h5 : (J:ℕ∞) ≤ N) (t : ℝ) (h6 : |t| < (row α i).A) :
    ScalS fun x lam => Src.sites α x lam (row α i).u (π - phU α i + π * t) *
      Src.sites α x lam (row α i).u (π - phU α i - π * t) := by
  have e : π - phU α i - π * t = π - phU α i + π * -t := by ring
  rw [e]
  exact (siteU hL h3 h4 h5 t h6).mul (siteU hL h3 h4 h5 (-t) (by rwa [abs_neg]))

theorem siteU0 {i J : ℕ} (h3 : 1 ≤ i) (h4 : i ≤ J) (h5 : (J:ℕ∞) ≤ N) :
    ScalS fun x lam => Src.sites α x lam (row α i).u (π - phU α i) := by
  have h := sep_pos hL h3 h4 h5
  have := siteU hL h3 h4 h5 0 (by rw [abs_zero]; exact h.1.trans_lt h.2.1)
  simpa using this

include hk hk2 h1 h2

theorem restR : ScalS (Src.restR α k j) := by
  by_cases hjk : j ≤ k
  · have hd := sep_pos hL h1 hjk hk2
    have e : Src.restR α k j = fun x lam => Src.sites α x lam (row α j).u (π - phU α j + π * (row α k).d) *
        Src.sites α x lam (row α j).u (π - phU α j - π * (row α k).d) := by
      funext x lam; unfold Src.restR; rw [ite_eq_left hjk]
    rw [e]
    exact siteUU hL h1 hjk hk2 _ (by rw [abs_of_nonneg hd.1]; exact hd.2.1)
  · by_cases hS : SameRun α k j
    · have hkj : k ≤ j := (not_le.1 hjk).le
      have hd := sep_pos hL hk hkj h2
      have e : Src.restR α k j = fun x lam => Src.sites α x lam (row α k).u (π - phU α k + π * (row α j).d) *
          Src.sites α x lam (row α k).u (π - phU α k - π * (row α j).d) := by
        funext x lam; unfold Src.restR; rw [ite_eq_right hjk, ite_eq_left hS]
      rw [e]
      exact siteUU hL hk hkj h2 _ (by rw [abs_of_nonneg hd.1]; exact hd.2.1)
    · have e : Src.restR α k j = fun _ _ => 1 := by
        funext x lam; unfold Src.restR; rw [ite_eq_right hjk, ite_eq_right hS]
      rw [e]; exact one

theorem restB : ScalS (Src.restB α N k j) := by
  by_cases hN : (j:ℕ∞) < N
  · have e : Src.restB α N k j = Src.restR α k j := by funext x lam; unfold Src.restB; rw [ite_eq_left hN]
    rw [e]; exact restR hL hk hk2 h1 h2
  · by_cases hO : j ≤ k ∨ SameRun α k j
    · have e : Src.restB α N k j = fun x lam => Src.sites α x lam (row α k).u (π - phU α k) := by
        funext x lam; unfold Src.restB; rw [ite_eq_right hN, ite_eq_left hO]
      rw [e]; exact siteU0 hL hk le_rfl hk2
    · have e : Src.restB α N k j = fun _ _ => 1 := by
        funext x lam; unfold Src.restB; rw [ite_eq_right hN, ite_eq_right hO]
      rw [e]; exact one

omit h1 h2 in
theorem restN (j : ℕ) : ScalS (Src.restN α k j) := by
  by_cases hjk : j = k
  · have e : Src.restN α k j = fun x lam => Src.sites α x lam (row α k).v (π - phV α k) := by
      funext x lam; unfold Src.restN; rw [ite_eq_left hjk]
    have hA := hL.adm hk hk2
    rw [e]
    exact sites (mul_pos Real.pi_pos (sep_pos hL hk le_rfl hk2).2.2.2.1) fun _ hn m => sep_V hA hk le_rfl hn m
  · by_cases hX : NextRun α k j
    · have e : Src.restN α k j = fun x lam => Src.sites α x lam (row α k).u (π - phU α k) := by
        funext x lam; unfold Src.restN; rw [ite_eq_right hjk, ite_eq_left hX]
      rw [e]; exact siteU0 hL hk le_rfl hk2
    · have e : Src.restN α k j = fun _ _ => 1 := by
        funext x lam; unfold Src.restN; rw [ite_eq_right hjk, ite_eq_right hX]
      rw [e]; exact one

end ScalS

end Scalars

/-! ### Sums over the pairs -/

section Sums
variable {ι : Type*} [Fintype ι]

/-- R_j, the contribution to δh_j of the factors removed in (3.22): a sum over the pairs. -/
def sumR (α : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∑ ν, Rj α (k ν) j (x₀ ν - x) (lam ν)

/-- B_j, the contribution to δl_j of the factors removed in (3.22): a sum over the pairs. -/
def sumB (α : ℝ) (J : ℕ) (k : ι → ℕ) (x₀ : ι → ℝ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ := ∑ ν, Bj α J (k ν) j (x₀ ν - x) (lam ν)

/-- Displacements for which the logarithms of the scalar factors are small, for every row and every real rapidity. -/
structure SmallS (α : ℝ) (J : ℕ) (k : ι → ℕ) (lam : ι → ℂ) : Prop where
  R : ∀ ν (j : ℕ), 1 ≤ j → j ≤ J → ∀ x : ℝ,
    LogLe (restR α (k ν) j x (lam ν) / restR α (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x)
  B : ∀ ν (j : ℕ), 1 ≤ j → j ≤ J → ∀ x : ℝ,
    LogLe (restB α J (k ν) j x (lam ν) / restB α J (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x)
  N : ∀ ν (j : ℕ), 1 ≤ j → j ≤ J → ∀ x : ℝ,
    LogLe (restN α (k ν) j x (lam ν) / restN α (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x)

variable {α : ℝ} {J : ℕ} {k : ι → ℕ} {x₀ : ι → ℝ}

theorem smallS (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), SmallS α J k lam := by
  have hε : (0:ℝ) < 1 / (2 * (Fintype.card ι + 1)) := by positivity
  have h : ∀ ν, ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ j ∈ Finset.Icc 1 J,
      (∀ x : ℝ, LogLe (restR α (k ν) j x (lam ν) / restR α (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x)) ∧
      (∀ x : ℝ, LogLe (restB α J (k ν) j x (lam ν) / restB α J (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x)) ∧
      ∀ x : ℝ, LogLe (restN α (k ν) j x (lam ν) / restN α (k ν) j x 0) (1 / (2 * (Fintype.card ι + 1)) * wt (-1) x) := by
    intro ν
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    have hj' := Finset.mem_Icc.1 hj
    have k2 : (k ν:ℕ∞) ≤ J := by exact_mod_cast (hk ν).2
    have j2 : (j:ℕ∞) ≤ J := by exact_mod_cast hj'.2
    have h3 : Tendsto (fun lam : ι → ℂ => lam ν) (𝓝 0) (𝓝 0) := (continuous_apply ν).tendsto' 0 0 rfl
    exact h3.eventually (((ScalS.restR hL (hk ν).1 k2 hj'.1 j2).small _ hε).and
      (((ScalS.restB hL (hk ν).1 k2 hj'.1 j2).small _ hε).and ((ScalS.restN hL (hk ν).1 k2 j).small _ hε)))
  filter_upwards [Filter.eventually_all.2 h] with lam hl
  exact ⟨fun ν j h1 h2 => (hl ν j (Finset.mem_Icc.2 ⟨h1, h2⟩)).1, fun ν j h1 h2 => (hl ν j (Finset.mem_Icc.2 ⟨h1, h2⟩)).2.1,
    fun ν j h1 h2 => (hl ν j (Finset.mem_Icc.2 ⟨h1, h2⟩)).2.2⟩

/-- The weight at a real centre. -/
theorem wt_centre (x₀ x : ℝ) : wt (-1) ((x₀ - x : ℝ) : ℂ) ≤ Real.exp (|x₀|/2) * wt (-1) x := by
  unfold wt
  rw [← Real.exp_add, Complex.ofReal_re, Complex.ofReal_re]
  refine Real.exp_le_exp.2 ?_
  have h := abs_sub_abs_le_abs_sub x x₀
  rw [abs_sub_comm x x₀] at h
  linarith

/-- Products over the pairs of factors with small logarithms. -/
theorem prod_log {F F0 : ι → ℂ} {x : ℝ} (h0 : ∀ ν, F0 ν ≠ 0)
    (h : ∀ ν, LogLe (F ν / F0 ν) (1 / (Fintype.card ι + 1) * wt (-1) ((x₀ ν - x : ℝ) : ℂ))) :
    ∏ ν, F ν = (∏ ν, F0 ν) * Complex.exp (∑ ν, Complex.log (F ν / F0 ν)) ∧ ‖∑ ν, Complex.log (F ν / F0 ν)‖ ≤ 1 ∧
      ‖∑ ν, Complex.log (F ν / F0 ν)‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * wt (-1) x := by
  have hc : (0:ℝ) < 1 / (Fintype.card ι + 1) := by positivity
  have h2 : ∀ ν, 1 / (Fintype.card ι + 1) * wt (-1) ((x₀ ν - x : ℝ) : ℂ) ≤ (1:ℝ) / (Fintype.card ι + 1) := fun ν => by
    have := (wt_mono (by norm_num : (-1:ℝ) ≤ 0) ((x₀ ν - x : ℝ) : ℂ)).trans (wt_zero _).le
    nlinarith
  obtain ⟨h3, h4⟩ := sum_log h0 fun ν => (h ν).mono (h2 ν)
  refine ⟨h3, h4, (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ν _ => ((h ν).log_le ?_).trans ?_
  · exact ((h2 ν).trans card_le).trans_lt (by linarith [Real.pi_gt_three])
  · calc _ ≤ 1 * wt (-1) ((x₀ ν - x : ℝ) : ℂ) := mul_le_mul_of_nonneg_right card_le (wt_pos _ _).le
      _ ≤ _ := by rw [one_mul]; exact wt_centre _ _

theorem half_card : (1:ℝ) / (2 * (Fintype.card ι + 1)) + 1 / (2 * (Fintype.card ι + 1)) = 1 / (Fintype.card ι + 1) := by
  field_simp; norm_num

namespace SmallS
variable {lam : ι → ℂ} (hS : SmallS α J k lam) (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J)
include hL hk hj hJ

omit hS in
theorem zero_ne (ν : ι) (x : ℝ) : restR α (k ν) j ((x₀ ν : ℂ) - x) 0 ≠ 0 ∧ restB α J (k ν) j ((x₀ ν : ℂ) - x) 0 ≠ 0 ∧
    restN α (k ν) j ((x₀ ν : ℂ) - x) 0 ≠ 0 := by
  have k2 : (k ν:ℕ∞) ≤ J := by exact_mod_cast (hk ν).2
  have j2 : (j:ℕ∞) ≤ J := by exact_mod_cast hJ
  have r := (ScalS.restR hL (hk ν).1 k2 hj j2).ne (x₀ ν - x)
  have b := (ScalS.restB hL (hk ν).1 k2 hj j2).ne (x₀ ν - x)
  have n := (ScalS.restN hL (hk ν).1 k2 j).ne (x₀ ν - x)
  rw [Complex.ofReal_sub] at r b n
  exact ⟨r, b, n⟩

include hS

/-- The products of the remaining factors at the displacements λ and at zero. -/
theorem rows (x : ℝ) :
    ((PR α k x₀ j lam x)⁻¹ = (PR α k x₀ j 0 x)⁻¹ * Complex.exp (sumR α k x₀ j lam x) ∧ ‖sumR α k x₀ j lam x‖ ≤ 1 ∧
      ‖sumR α k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * wt (-1) x) ∧
    (PN α k x₀ j lam x / PB α J k x₀ j lam x = PN α k x₀ j 0 x / PB α J k x₀ j 0 x * Complex.exp (sumB α J k x₀ j lam x) ∧
      ‖sumB α J k x₀ j lam x‖ ≤ 1 ∧ ‖sumB α J k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * wt (-1) x) := by
  have hz := fun ν => zero_ne (x₀ := x₀) hL hk hj hJ ν x
  have hh := half_card (ι := ι)
  constructor
  · have h := prod_log (x₀ := x₀) (x := x) (F := fun ν => (restR α (k ν) j ((x₀ ν : ℂ) - x) (lam ν))⁻¹)
      (F0 := fun ν => (restR α (k ν) j ((x₀ ν : ℂ) - x) 0)⁻¹) (fun ν => inv_ne_zero (hz ν).1) fun ν => ?_
    · rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib] at h
      exact h
    · have h1 := (hS.R ν j hj hJ (x₀ ν - x)).inv
      rw [Complex.ofReal_sub] at h1 ⊢
      rw [inv_div, ← inv_div_inv] at h1
      refine h1.mono (mul_le_mul_of_nonneg_right ?_ (wt_pos _ _).le)
      rw [← hh]; linarith [(by positivity : (0:ℝ) ≤ 1 / (2 * (Fintype.card ι + 1)))]
  · have h := prod_log (x₀ := x₀) (x := x)
      (F := fun ν => restN α (k ν) j ((x₀ ν : ℂ) - x) (lam ν) / restB α J (k ν) j ((x₀ ν : ℂ) - x) (lam ν))
      (F0 := fun ν => restN α (k ν) j ((x₀ ν : ℂ) - x) 0 / restB α J (k ν) j ((x₀ ν : ℂ) - x) 0)
      (fun ν => div_ne_zero (hz ν).2.2 (hz ν).2.1) fun ν => ?_
    · rw [Finset.prod_div_distrib, Finset.prod_div_distrib] at h
      exact h
    · have h1 := (hS.N ν j hj hJ (x₀ ν - x)).mul (hS.B ν j hj hJ (x₀ ν - x)).inv
      rw [← add_mul, hh] at h1
      rw [Complex.ofReal_sub] at h1 ⊢
      rw [div_div_div_comm, div_eq_mul_inv (restN α (k ν) j ((x₀ ν : ℂ) - x) (lam ν) / restN α (k ν) j ((x₀ ν : ℂ) - x) 0)]
      exact h1

/-- The remaining factors have no zero at a real rapidity. -/
theorem rows_ne (x : ℝ) : PR α k x₀ j lam x ≠ 0 ∧ PB α J k x₀ j lam x ≠ 0 ∧ PN α k x₀ j lam x ≠ 0 := by
  have hz := fun ν => zero_ne (x₀ := x₀) hL hk hj hJ ν x
  have key : ∀ {a b : ℂ} {t : ℝ}, LogLe (a / b) t → a ≠ 0 := fun h h0 => h.ne_zero (by rw [h0, zero_div])
  refine ⟨Finset.prod_ne_zero_iff.2 fun ν _ => ?_, Finset.prod_ne_zero_iff.2 fun ν _ => ?_,
    Finset.prod_ne_zero_iff.2 fun ν _ => ?_⟩
  · have h := key (hS.R ν j hj hJ (x₀ ν - x)); rwa [Complex.ofReal_sub] at h
  · have h := key (hS.B ν j hj hJ (x₀ ν - x)); rwa [Complex.ofReal_sub] at h
  · have h := key (hS.N ν j hj hJ (x₀ ν - x)); rwa [Complex.ofReal_sub] at h

omit hS in
theorem rows_zero (x : ℝ) : PR α k x₀ j 0 x ≠ 0 ∧ PB α J k x₀ j 0 x ≠ 0 ∧ PN α k x₀ j 0 x ≠ 0 := by
  have hz := fun ν => zero_ne (x₀ := x₀) hL hk hj hJ ν x
  exact ⟨Finset.prod_ne_zero_iff.2 fun ν _ => (hz ν).1, Finset.prod_ne_zero_iff.2 fun ν _ => (hz ν).2.1,
    Finset.prod_ne_zero_iff.2 fun ν _ => (hz ν).2.2⟩

/-- R_j and B_j are continuous on the line. -/
theorem cont : Continuous (fun x : ℝ => sumR α k x₀ j lam x) ∧ Continuous (fun x : ℝ => sumB α J k x₀ j lam x) := by
  have hz := fun ν x => zero_ne (x₀ := x₀) hL hk hj hJ ν x
  have hw : ∀ y : ℂ, wt (-1) y ≤ 1 := fun y => (wt_mono (by norm_num) y).trans (wt_zero y).le
  have hh := half_card (ι := ι)
  have hc := card_le (ι := ι)
  have p0 : (0:ℝ) ≤ 1 / (2 * (Fintype.card ι + 1)) := by positivity
  have key : ∀ {a b : ℂ} {t : ℝ}, LogLe (a / b) t → a ≠ 0 := fun h h0 => h.ne_zero (by rw [h0, zero_div])
  have cr : ∀ ν l, Continuous fun x : ℝ => restR α (k ν) j ((x₀ ν : ℂ) - x) l := fun ν l =>
    (restR_diff (α := α) (k ν) j (x₀ ν) l).continuous.comp Complex.continuous_ofReal
  have cb : ∀ ν l, Continuous fun x : ℝ => restB α J (k ν) j ((x₀ ν : ℂ) - x) l := fun ν l =>
    (restB_diff (α := α) (N := J) (k ν) j (x₀ ν) l).continuous.comp Complex.continuous_ofReal
  have cn : ∀ ν l, Continuous fun x : ℝ => restN α (k ν) j ((x₀ ν : ℂ) - x) l := fun ν l =>
    (restN_diff (α := α) (k ν) j (x₀ ν) l).continuous.comp Complex.continuous_ofReal
  unfold sumR sumB
  constructor
  · refine continuous_finsetSum _ fun ν _ => ?_
    unfold Rj
    have hR := fun x : ℝ => hS.R ν j hj hJ (x₀ ν - x)
    simp only [Complex.ofReal_sub] at hR
    refine Continuous.clog (((cr ν _).inv₀ fun x => key (hR x)).div ((cr ν _).inv₀ fun x => (hz ν x).1)
      fun x => inv_ne_zero (hz ν x).1) fun x => ?_
    rw [inv_div_inv, ← inv_div]
    refine LogLe.slit (hR x).inv ?_
    nlinarith [hw ((x₀ ν : ℂ) - x)]
  · refine continuous_finsetSum _ fun ν _ => ?_
    unfold Bj
    have hB := fun x : ℝ => hS.B ν j hj hJ (x₀ ν - x)
    have hN := fun x : ℝ => hS.N ν j hj hJ (x₀ ν - x)
    simp only [Complex.ofReal_sub] at hB hN
    refine Continuous.clog (((cn ν _).div (cb ν _) fun x => key (hB x)).div ((cn ν _).div (cb ν _) fun x => (hz ν x).2.1)
      fun x => div_ne_zero (hz ν x).2.2 (hz ν x).2.1) fun x => ?_
    have h1 := (hN x).mul (hB x).inv
    rw [← add_mul, hh, ← div_eq_mul_inv, ← div_div_div_comm] at h1
    refine LogLe.slit h1 ?_
    nlinarith [hw ((x₀ ν : ℂ) - x), (by positivity : (0:ℝ) ≤ 1 / (Fintype.card ι + 1))]

end SmallS

end Sums

/-! ### The functions l_j and h_j at complex displacements -/

section Rows
variable {ι : Type*} [Fintype ι]

/-- The quotient for e^{l_j} in 08_easyplane.tex:193-199, with F_l(x) = 𝒯_l(x + iφ_l) and the phases of the table:
F_u(x) F_{D+v}(x)/(F_v(x + iπd) F_v(x - iπd)) for j < J_*, and ε_* F_u(x)/F_v(x) in the terminal row. -/
def quoL (α : ℝ) (J p : ℕ) (k : ι → ℕ) (T : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  if j < J then T (row α j).u lam (x + phU α j * Complex.I) *
      T (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) /
      (T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
        T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
  else epsS α p k * (T (row α j).u lam (x + phU α j * Complex.I) / T (row α j).v lam (x + phV α j * Complex.I))

/-- The quotient for e^{h_j} in 08_easyplane.tex:202-204, with the numerator F_D(x + iπc) F_D(x - iπc). -/
def quoH (α : ℝ) (T : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  T (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
      T (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) /
    (T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
      T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))

/-- e^{l_j(x)} after the cancellation of the common factors in the quotient: the quotient of the reduced eigenvalues times the
remaining scalar factors. -/
def elP (α : ℝ) (J p : ℕ) (k : ι → ℕ) (x₀ : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  quoL α J p k Tr j lam x * (PN α k x₀ j lam x / PB α J k x₀ j lam x)

/-- e^{h_j} as a function of q = e^{l_j}: 1 + q in ordinary rows and 1 + 2 cosh(γ) q + q² in the terminal row, (4.23). -/
def ehP (α z : ℝ) (j : ℕ) (q : ℂ) : ℂ :=
  if (row α j).d = 0 then 1 + 2 * (Real.cosh ((row α j).gam z) : ℂ) * q + q ^ 2 else 1 + q

/-- In the terminal row e^{h} = (1 + e^{γ} e^{l})(1 + e^{-γ} e^{l}), with the weights e^{±γ} of the two terminal species. -/
theorem ehP_weights {α : ℝ} {j : ℕ} (hd : (row α j).d = 0) (z : ℝ) (q : ℂ) :
    ehP α z j q = (1 + (Real.exp ((row α j).gam z) : ℝ) * q) * (1 + (Real.exp (-(row α j).gam z) : ℝ) * q) := by
  have h : ((Real.exp ((row α j).gam z) : ℝ) : ℂ) * (Real.exp (-(row α j).gam z) : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, Complex.ofReal_one]
  unfold ehP
  rw [ite_eq_left hd, Real.cosh_eq]
  push_cast at h ⊢
  linear_combination (-q ^ 2) * h

/-- On real functions it is the function (4.23). -/
theorem ehP_exp (α z : ℝ) (j : ℕ) (t : ℝ) : ehP α z j (Real.exp t : ℝ) = (Real.exp (hP α z j t) : ℝ) := by
  unfold ehP hP
  split_ifs
  · rw [Real.exp_log (by positivity), two_mul t, Real.exp_add]; push_cast; ring
  · rw [Real.exp_log (by positivity)]; push_cast; ring

/-- In the terminal row e^{h} = e^{l+γ}/(θ̄₊ θ̄₋) with the fillings θ̄₊ = (1 + e^{l-γ})⁻¹ and θ̄₋ = (1 + e^{-l-γ})⁻¹ of (4.23). -/
theorem exp_hP_fillings {α : ℝ} {j : ℕ} (hd : (row α j).d = 0) (z t : ℝ) :
    Real.exp (hP α z j t) = Real.exp (t + (row α j).gam z) / (thp α z j t * thm α z j t) := by
  unfold hP thp thm
  have h1 : Real.exp (-(row α j).gam z) * Real.exp ((row α j).gam z) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have h2 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  rw [ite_eq_left hd, Real.exp_log (by positivity), ← mul_inv, div_inv_eq_mul, Real.cosh_eq, two_mul t, sub_eq_add_neg,
    sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add]
  generalize Real.exp (-(row α j).gam z) = a at *
  generalize Real.exp ((row α j).gam z) = b at *
  generalize Real.exp (-t) = c at *
  generalize Real.exp t = d at *
  linear_combination (-(c * d * (1 + d * a)) - d ^ 2) * h1 - (1 + d * a) * h2

/-- δl_j = l_j - l_j⁰. -/
def dlP (α : ℝ) (J p : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  Complex.log (elP α J p k x₀ Tr j lam x) - (lP0 α z j : ℝ)

/-- δh_j = h_j - h_j⁰, where h_j is the function (4.23) of l_j and h_j⁰ its value at l_j⁰. -/
def dhP (α : ℝ) (J p : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (j : ℕ) (lam : ι → ℂ) (x : ℂ) : ℂ :=
  Complex.log (ehP α z j (elP α J p k x₀ Tr j lam x)) - (hP α z j (lP0 α z j) : ℝ)

/-- Λ = 𝒯_2(y)/(∏ Q*_{m-1}(r) ∏ G_d(ζ)) at y = 0 after the cancellation, with G_d(ζ) = φ(ζ + dη) φ(ζ - dη), (3.20). -/
def LamP (α : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (lam : ι → ℂ) : ℂ :=
  Tr 2 lam 0 / ∏ ν, Raw.phiH (x₀ ν + phD α (k ν) * Complex.I + dimD α (k ν) * etaP α) *
    Raw.phiH (x₀ ν + phD α (k ν) * Complex.I - dimD α (k ν) * etaP α)

variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem epsS_sq : epsS α p k ^ 2 = 1 := by
  unfold epsS
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem PB_ord {j : ℕ} (hJ : j < J) (lam : ι → ℂ) (x : ℂ) : PB α J k x₀ j lam x = PR α k x₀ j lam x := by
  unfold PB PR
  refine Finset.prod_congr rfl fun ν _ => ?_
  unfold restB
  rw [ite_eq_left (by exact_mod_cast hJ)]

theorem PR_last (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) (lam : ι → ℂ) (x : ℂ) :
    PR α k x₀ J lam x = PB α J k x₀ J lam x ^ 2 := by
  unfold PB PR
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun ν _ => restR_last (hL.last J rfl).2 (hk ν).2 _ _

theorem d_ne (hL : IsLen α J) {j : ℕ} (hj : 1 ≤ j) (hJ : j < J) : (row α j).d ≠ 0 :=
  (hL.d_pos j hj (by exact_mod_cast hJ)).ne'

theorem hP_zero (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) : hP α z j (lP0 α z j) = (row α j).refH z := by
  have h := hP_shift α z hj 0
  rwa [add_zero, phi_zero, add_zero] at h

/-- (4.24) in the notation of the text: e^{l_j⁰}. -/
theorem lP0_exp (hL : IsLen α J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : Real.exp (lP0 α z j) =
    if j < J then chi z (row α j).u * chi z (dimD α j + (row α j).v) / chi z (row α j).v ^ 2
    else chi z (row α j).u / chi z (row α j).v := by
  have hv := chi_pos z (v_pos α j)
  have hu := chi_pos z (u_pos α j hj)
  unfold lP0
  rcases Nat.lt_or_eq_of_le hJ with h | rfl
  · rw [ite_eq_right (d_ne hL hj h), ite_eq_left h]
    have h2 : 0 < chi z ((row α j).u + 2 * (row α j).v) := chi_pos z (by have := v_pos α j; omega)
    unfold Step.refL
    rw [Real.exp_log (by positivity)]
    congr 3
    unfold dimD; ring
  · rw [ite_eq_left (hL.last j rfl).2, ite_eq_right (lt_irrefl _)]
    exact Step.exp_refE z (u_pos α j hj) (v_pos α j)

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J)
include H hL hk

/-- **The closure of the rows** (08_easyplane.tex:202-205): e^{h_j} = 1 + e^{l_j} in ordinary rows by (3.21), and
e^{h_j} = 1 + 2 cosh(γ) e^{l_j} + e^{2l_j} in the terminal row by (4.29), is the quotient with the numerator
F_D(x + iπc) F_D(x - iπc). -/
theorem eh_eq (hp : dimD α J * α = p) {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) {x : ℂ}
    (n1 : Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n2 : Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n3 : PR α k x₀ j lam x ≠ 0) : ehP α z j (elP α J p k x₀ Tr j lam x) =
      Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) *
        Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) /
      (Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
        Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) * (PR α k x₀ j lam x)⁻¹ := by
  rcases Nat.lt_or_eq_of_le hJ with h | rfl
  · unfold ehP elP quoL
    rw [ite_eq_right (d_ne hL hj h), ite_eq_left h, H.row_ord hL hk hl hj h, PB_ord h]
    generalize Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = F at *
    generalize Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = G at *
    generalize PR α k x₀ j lam x = r at *
    field_simp
    ring
  · have hd := (hL.last j rfl).2
    unfold ehP elP quoL
    rw [ite_eq_left hd, ite_eq_right (lt_irrefl _), H.row_last hL hp hk hl]
    rw [PR_last hL hk] at n3 ⊢
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at n1
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
    have n4 : PB α j k x₀ j lam x ≠ 0 := fun h0 => n3 (by rw [h0]; norm_num)
    have he := epsS_sq (α := α) (p := p) (k := k)
    have hg : (row α j).gam z = dimD α j * z / 2 := rfl
    rw [hg]
    generalize epsS α p k = e at *
    generalize Tr (row α j).v lam (x + phV α j * Complex.I) = F at *
    generalize Tr (row α j).u lam (x + phU α j * Complex.I) = C at *
    generalize PB α j k x₀ j lam x = b at *
    generalize PN α k x₀ j lam x = n at *
    generalize ((Real.cosh (dimD α j * z / 2) : ℝ) : ℂ) = κ at *
    field_simp
    linear_combination (C ^ 2 * n ^ 2) * he

/-- **(4.24)** at zero displacement, by (3.23): e^{l_j} = χ_u χ_{D+v}/χ_v² for j < J_* and χ_u/χ_v in the terminal row. -/
theorem el_zero (hp : dimD α J * α = p) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) {x : ℂ}
    (n1 : Tr (row α j).v 0 (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n2 : Tr (row α j).v 0 (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n3 : PB α J k x₀ j 0 x ≠ 0) : elP α J p k x₀ Tr j 0 x = (Real.exp (lP0 α z j) : ℝ) := by
  have hv : (chi z (row α j).v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chi_pos z (v_pos α j)).ne'
  rw [lP0_exp hL hj hJ]
  unfold elP quoL
  rcases Nat.lt_or_eq_of_le hJ with h | rfl
  · rw [ite_eq_left h, ite_eq_left h]
    have h1 := H.zero_ord hL hk hj h x
    rw [PB_ord h] at n3 ⊢
    have e : ((chi z (row α j).u * chi z (dimD α j + (row α j).v) / chi z (row α j).v ^ 2 : ℝ) : ℂ) =
        chi z (row α j).u * chi z (dimD α j + (row α j).v) / (chi z (row α j).v : ℂ) ^ 2 := by push_cast; ring
    rw [e, div_mul_div_comm, div_eq_div_iff (mul_ne_zero (mul_ne_zero n1 n2) n3) (pow_ne_zero 2 hv)]
    linear_combination h1
  · rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]
    have hd := (hL.last j rfl).2
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at n1
    have h1 := H.zero_last hL hp hk x
    rw [Complex.ofReal_div]
    rw [mul_assoc, div_mul_div_comm, mul_div_assoc', div_eq_div_iff (mul_ne_zero n1 n3) hv]
    linear_combination -h1

end FusionP

end Rows

/-! ### The closed strips -/

section Strip
variable {ι : Type*} [Fintype ι]

/-- D is a length of the table with the phase φ, and its reduced eigenvalue is controlled in the strip of half-width πb. -/
def Fit (α : ℝ) (J D : ℕ) (φ b : ℝ) : Prop :=
  D = 1 ∨ ∃ i, 1 ≤ i ∧ i ≤ J ∧ D = dimD α i ∧ φ = phD α i ∧ b ≤ (row α i).c

namespace Fit
variable {α : ℝ} {J j : ℕ}

theorem dim (hj : 1 ≤ j) (hJ : j ≤ J) : Fit α J (dimD α j) (phD α j) (row α j).c := Or.inr ⟨j, hj, hJ, rfl, rfl, le_rfl⟩

theorem v (h : Adm α J) (hj : 1 ≤ j) (hJ : j ≤ J) : Fit α J (row α j).v (phV α j) (row α j).d := by
  rcases (lengths h j hj hJ).1 with h1 | ⟨i, a1, a2, a3, a4, a5⟩
  · exact Or.inl h1
  · refine Or.inr ⟨i, a1, by omega, a3, a4, le_trans ?_ a5⟩
    have := (h.inv j hJ).c_pos
    simp only [Step.d]; linarith

theorem u (h : Adm α J) (hj : 1 ≤ j) (hJ : j ≤ J) : Fit α J (row α j).u (phU α j) 0 := by
  rcases (lengths h j hj hJ).2 with h1 | ⟨i, a1, a2, a3, a4⟩
  · exact Or.inl h1
  · exact Or.inr ⟨i, a1, by omega, a3, a4, (h.inv i (by omega)).c_pos.le⟩

theorem next (h : Adm α J) (hj : 1 ≤ j) (hJ : j < J) : Fit α J (dimD α j + (row α j).v) (phD α j + phV α j - π) 0 := by
  obtain ⟨h1, h2⟩ := next_phase h.le_half hj
  exact Or.inr ⟨j+1, by omega, hJ, h1.symm, h2.symm, (h.inv (j+1) hJ).c_pos.le⟩

end Fit

theorem dimD_inj {α : ℝ} {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (h : dimD α i = dimD α j) : i = j := by
  rcases lt_trichotomy i j with h1 | h1 | h1
  · have := dimD_lt (α := α) hi h1; have := v_pos α i; omega
  · exact h1
  · have := dimD_lt (α := α) hj h1; have := v_pos α j; omega

/-- The phase φ_l as a function of the length l. -/
def phL (α : ℝ) (J D : ℕ) : ℝ := if h : ∃ i, 1 ≤ i ∧ i ≤ J ∧ dimD α i = D then phD α h.choose else 0

theorem phL_dim {α : ℝ} {J i : ℕ} (hi : 1 ≤ i) (hJ : i ≤ J) : phL α J (dimD α i) = phD α i := by
  have h : ∃ i', 1 ≤ i' ∧ i' ≤ J ∧ dimD α i' = dimD α i := ⟨i, hi, hJ, rfl⟩
  unfold phL
  rw [dite_eq_left h]
  exact congrArg _ (dimD_inj h.choose_spec.1 hi h.choose_spec.2.2)

/-- Displacements for which the logarithms of the scalar factors are small on the line, and every reduced eigenvalue in the
closed strip of its length lies within ¼ e^{-|Re y|/2} of its value at zero displacement, as a ratio. -/
structure Good (α : ℝ) (J : ℕ) (k : ι → ℕ) (Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (lam : ι → ℂ) : Prop where
  small : SmallS α J k lam
  near : ∀ i, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c →
    ‖Tr (dimD α i) lam y / Tr (dimD α i) 0 y - 1‖ ≤ 1/4 * wt (-1) y

variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr)
include H

/-- **The closed strips** (08_easyplane.tex:213-221): the ratio of the reduced eigenvalue of dimension D_i to its value at zero
displacement tends to 1 as λ → 0, uniformly in the closed strip |Im y - φ_{D_i}| ≤ πc_i with the weight e^{-|Re y|/2}. -/
theorem near (h : Adm α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ i, 1 ≤ i → i ≤ J →
    ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c → ‖Tr (dimD α i) lam y / Tr (dimD α i) 0 y - 1‖ ≤ ε * wt (-1) y := by
  have key : ∀ i ∈ Finset.Icc 1 J, ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ∀ y ∈ {y : ℂ | |y.im - phD α i| ≤ π * (row α i).c},
      ‖Tr (dimD α i) lam y / Tr (dimD α i) 0 y - 1‖ ≤ ε * wt (-1) y := by
    intro i hi
    have hi' := Finset.mem_Icc.1 hi
    have hD : 1 ≤ dimD α i := (v_pos α i).trans (Nat.le_add_left _ _)
    refine ratio_small (f := Tr (dimD α i)) (S := T (dimD α i)) (P := remS α k x₀ (dimD α i)) (Y := |phD α i| + π * (row α i).c)
      (Filter.eventually_of_mem H.nhds fun lam hl => H.entire lam hl _ hD) (H.entire 0 H.zero_mem _ hD) (remS_diff _ 0)
      (H.T_ord hD) (H.T_low H.zero_mem hD) (remS_ord _) (remS_low _ 0) (fun y => (H.reduced 0 H.zero_mem _ hD y).symm)
      (Filter.eventually_of_mem H.nhds fun lam hl y => (H.reduced lam hl _ hD y).symm)
      (isClosed_le (by fun_prop) continuous_const) (fun y hy => ?_) (fun y hy => H.Tr_ne h hk hi'.1 hi'.2 hy) hε
    have h1 : |y.im - phD α i| ≤ π * (row α i).c := hy
    have h2 := abs_add_le (phD α i) (y.im - phD α i)
    rw [add_sub_cancel] at h2
    linarith
  filter_upwards [(Filter.eventually_all_finset _).2 key] with lam hl i h1 h2 y hy
  exact hl i (Finset.mem_Icc.2 ⟨h1, h2⟩) y hy

theorem good (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), lam ∈ U ∧ Good α J k Tr lam := by
  filter_upwards [H.nhds, smallS hL hk, H.near (hL.adm (hL.last J rfl).1 le_rfl) hk (ε := 1/4) (by norm_num)] with lam h1 h2 h3
  exact ⟨h1, h2, h3⟩

variable (h : Adm α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {lam : ι → ℂ} (hl : lam ∈ U) (hG : Good α J k Tr lam)
include h hk hl hG

theorem strip {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im - φ| ≤ π * b) :
    Tr D 0 y ≠ 0 ∧ LogLe (Tr D lam y / Tr D 0 y) (3/8 * wt (-1) y) := by
  have hw := wt_pos (-1) y
  rcases hF with rfl | ⟨i, h1, h2, rfl, rfl, h3⟩
  · rw [H.Tr_one hl, H.Tr_one H.zero_mem, div_one]
    exact ⟨one_ne_zero, LogLe.one.mono (by positivity)⟩
  · have hy' := hy.trans (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le)
    have w1 : wt (-1) y ≤ 1 := (wt_mono (by norm_num) _).trans (wt_zero _).le
    refine ⟨H.Tr_ne h hk h1 h2 hy', (LogLe.of_near (hG.near i h1 h2 y hy') (by linarith)).mono (le_of_eq (by ring))⟩

/-- 𝒯̃_D(λ) = 𝒯̃_D(0) exp G_D in the strip, with |G_D| ≤ (3/8) e^{-|Re y|/2}. -/
theorem strip_exp {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im - φ| ≤ π * b) :
    Tr D 0 y ≠ 0 ∧ Tr D lam y ≠ 0 ∧ Tr D lam y = Tr D 0 y * Complex.exp (Column.GD Tr D lam y) ∧
      ‖Column.GD Tr D lam y‖ ≤ 3/8 * wt (-1) y ∧ DifferentiableAt ℂ (Column.GD Tr D lam) y := by
  obtain ⟨h1, h2⟩ := H.strip h hk hl hG hF hy
  have w1 : wt (-1) y ≤ 1 := (wt_mono (by norm_num) _).trans (wt_zero _).le
  have hD : 1 ≤ D := by
    rcases hF with rfl | ⟨i, -, -, rfl, -⟩
    · exact le_rfl
    · exact (v_pos α i).trans (Nat.le_add_left _ _)
  refine ⟨h1, fun h0 => h2.ne_zero (by rw [h0, zero_div]), ?_, h2.log_le (by linarith [Real.pi_gt_three]), ?_⟩
  · unfold Column.GD
    rw [h2.exp_log, mul_div_cancel₀ _ h1]
  · exact (((H.entire lam hl D hD) y).div ((H.entire 0 H.zero_mem D hD) y) h1).clog (h2.slit (by linarith))

/-- The functions G_l(· + iφ_l) for the lengths l of the table. -/
theorem strips : Strips α J fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I) := by
  constructor
  · intro y
    unfold Column.GD
    rw [H.Tr_one hl, H.Tr_one H.zero_mem, div_one, Complex.log_one]
  · intro i h1 h2
    have hy : ∀ y : ℂ, |y.im| ≤ π * (row α i).c → |(y + phD α i * Complex.I).im - phD α i| ≤ π * (row α i).c := fun y hy => by
      simpa using hy
    rw [phL_dim h1 h2]
    refine ⟨fun y h3 => ?_, 3/8, fun y h3 => ?_⟩
    · have h4 := (H.strip_exp h hk hl hG (Fit.dim h1 h2) (hy y h3)).2.2.2.2
      exact DifferentiableAt.comp (g := Column.GD Tr (dimD α i) lam) (f := fun y => y + phD α i * Complex.I) y h4 (by fun_prop)
    · refine ((H.strip_exp h hk hl hG (Fit.dim h1 h2) (hy y h3)).2.2.2.1).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      have e : (y + phD α i * Complex.I).re = y.re := by simp
      unfold wt
      rw [e, neg_one_mul, Real.exp_neg]
      refine inv_anti₀ (Real.cosh_pos _) ?_
      rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), Real.cosh_eq]
      have h5 := Real.exp_le_exp.2 (show -(1/2 * |y.re|) ≤ |y.re|/2 by linarith [abs_nonneg y.re])
      rw [show 1/2 * |y.re| = |y.re|/2 by ring] at h5 ⊢
      linarith

omit h hk hl hG H in
theorem GL_fit {D : ℕ} {φ b : ℝ} (h1 : ∀ y, Column.GD Tr 1 lam y = 0) (hF : Fit α J D φ b) (y : ℂ) :
    Column.GD Tr D lam (y + phL α J D * Complex.I) = Column.GD Tr D lam (y + φ * Complex.I) := by
  rcases hF with rfl | ⟨i, h2, h3, rfl, rfl, -⟩
  · rw [h1, h1]
  · rw [phL_dim h2 h3]

omit h hk hG in
theorem GD_one (y : ℂ) : Column.GD Tr 1 lam y = 0 := by
  unfold Column.GD
  rw [H.Tr_one hl, H.Tr_one H.zero_mem, div_one, Complex.log_one]

/-- The two logarithmic relations of a row at a real rapidity: δh_j - R_j and δl_j - B_j are the sums of the functions G_l at the
shifts of 08_easyplane.tex:225-231. -/
theorem edges (hL : IsLen α J) (hp : dimD α J * α = p) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    dhP α J p z k x₀ Tr j lam x =
      WG α (fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I)) j x + sumR α k x₀ j lam x ∧
    dlP α J p z k x₀ Tr j lam x =
      VG α J (fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I)) j x + sumB α J k x₀ j lam x := by
  have hπ := Real.pi_gt_three
  have hI := h.inv j hJ
  have g1 := H.GD_one hl
  have w1 : ∀ y : ℂ, wt (-1) y ≤ 1 := fun y => (wt_mono (by norm_num) _).trans (wt_zero _).le
  have hc0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have hd0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have im : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
    simp [abs_of_nonneg hβ]
  have i0 : ∀ φ : ℝ, |((x:ℂ) + φ * Complex.I).im - φ| ≤ π * 0 := fun φ => by simp
  obtain ⟨-, -, a1, a2, -⟩ := H.strip_exp h hk hl hG (Fit.dim hj hJ) (ip _ _ hc0)
  obtain ⟨-, -, b1, b2, -⟩ := H.strip_exp h hk hl hG (Fit.dim hj hJ) (im _ _ hc0)
  obtain ⟨c0, c1, c2, c3, -⟩ := H.strip_exp h hk hl hG (Fit.v h hj hJ) (ip _ _ hd0)
  obtain ⟨e0, e1, e2, e3, -⟩ := H.strip_exp h hk hl hG (Fit.v h hj hJ) (im _ _ hd0)
  obtain ⟨-, -, f1, f2, -⟩ := H.strip_exp h hk hl hG (Fit.u h hj hJ) (i0 (phU α j))
  obtain ⟨⟨r1, r2, -⟩, ⟨s1, s2, -⟩⟩ := hG.small.rows (x₀ := x₀) hL hk hj hJ x
  obtain ⟨n1, n2, n3⟩ := hG.small.rows_ne (x₀ := x₀) hL hk hj hJ x
  obtain ⟨m1, m2, m3⟩ := SmallS.rows_zero (x₀ := x₀) hL hk hj hJ x
  have hz := H.el_zero hL hk hp hj hJ c0 e0 m2
  have p1 := GL_fit (α := α) g1 (Fit.dim hj hJ)
  have p2 := GL_fit (α := α) g1 (Fit.v h hj hJ)
  have p3 := GL_fit (α := α) g1 (Fit.u h hj hJ)
  have wa := w1 ((x:ℂ) + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I)
  have wb := w1 ((x:ℂ) - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I)
  have wc := w1 ((x:ℂ) + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)
  have we := w1 ((x:ℂ) - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)
  have wf := w1 ((x:ℂ) + phU α j * Complex.I)
  constructor
  · unfold WG
    dsimp only
    rw [p1, p1, p2, p2]
    set S := Column.GD Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
      Column.GD Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) -
      (Column.GD Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        Column.GD Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) + sumR α k x₀ j lam x with hS
    have hb : ‖S‖ < π := by
      have q1 := norm_add_le (Column.GD Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I))
        (Column.GD Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I))
      have q2 := norm_add_le (Column.GD Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
        (Column.GD Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
      refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
      linarith
    have key : ehP α z j (elP α J p k x₀ Tr j lam x) = (Real.exp (hP α z j (lP0 α z j)) : ℝ) * Complex.exp S := by
      rw [← ehP_exp, ← hz, H.eh_eq hL hk hp hl hj hJ c1 e1 n1, H.eh_eq hL hk hp H.zero_mem hj hJ c0 e0 m1, a1, b1, c2, e2, r1, hS,
        Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add]
      field_simp
    unfold dhP
    rw [key, log_shift (Real.exp_pos _) hb, Real.log_exp, add_sub_cancel_left]
  · set S := VG α J (fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I)) j x + sumB α J k x₀ j lam x with hS
    have key : elP α J p k x₀ Tr j lam x = (Real.exp (lP0 α z j) : ℝ) * Complex.exp S ∧ ‖S‖ < π := by
      rw [← hz, hS]
      rcases Nat.lt_or_eq_of_le hJ with h3 | h3
      · obtain ⟨-, -, t1, t2, -⟩ := H.strip_exp h hk hl hG (Fit.next h hj h3) (i0 (phD α j + phV α j - π))
        have p4 := GL_fit (α := α) g1 (Fit.next h hj h3)
        have wt' := w1 ((x:ℂ) + (phD α j + phV α j - π : ℝ) * Complex.I)
        unfold VG elP quoL
        dsimp only
        rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left h3, p2, p2, p3, p4]
        constructor
        · rw [f1, t1, c2, e2, s1, Complex.exp_add, Complex.exp_sub, Complex.exp_add, Complex.exp_add]
          field_simp
        · have q1 := norm_add_le (Column.GD Tr (row α j).u lam (x + phU α j * Complex.I))
            (Column.GD Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I))
          have q2 := norm_add_le (Column.GD Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
            (Column.GD Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
          refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
          linarith
      · have h4 : ¬ j < J := by omega
        have hd : (row α j).d = 0 := by rw [h3]; exact (hL.last J rfl).2
        rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at c0 c2 c3 wc
        unfold VG elP quoL
        dsimp only
        rw [ite_eq_right h4, ite_eq_right h4, ite_eq_right h4, p2, p3]
        constructor
        · rw [f1, c2, s1, Complex.exp_add, Complex.exp_sub]
          field_simp
        · refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)) ?_
          linarith
    unfold dlP
    rw [key.1, log_shift (Real.exp_pos _) key.2, Real.log_exp, add_sub_cancel_left]

end FusionP

end Strip

/-! ### The quotients of the transfer eigenvalues -/

section Quotients
variable {ι : Type*} [Fintype ι]
variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem ehP_cont (α z : ℝ) (j : ℕ) : Continuous (ehP α z j) := by
  by_cases h : (row α j).d = 0
  · rw [show ehP α z j = fun q => 1 + 2 * (Real.cosh ((row α j).gam z) : ℂ) * q + q ^ 2 from funext fun q => ite_eq_left h]
    fun_prop
  · rw [show ehP α z j = fun q => 1 + q from funext fun q => ite_eq_right h]
    fun_prop

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hp : dimD α J * α = p) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J)
include H hL hk

/-- Where the denominator of the quotients does not vanish, the quotients of 08_easyplane.tex:193-205 are e^{l_j} and
e^{h_j} = 1 + e^{l_j}, and e^{h_j} = 1 + 2 cosh(γ) e^{l_j} + e^{2l_j} in the terminal row. -/
theorem quot (hp : dimD α J * α = p) {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) {x : ℂ}
    (h1 : T (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (h2 : T (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0) :
    quoL α J p k T j lam x = elP α J p k x₀ Tr j lam x ∧ quoH α T j lam x = ehP α z j (elP α J p k x₀ Tr j lam x) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  have hR := cuts_R (x₀ := x₀) hL hk lam x hj hJ
  have hV := cuts_V (α := α) (k := k) (x₀ := x₀) (j := j) lam x
  rw [H.red hl hv] at h1 h2
  have f1 := left_ne_zero_of_mul h1
  have f2 := left_ne_zero_of_mul h2
  have f3 := right_ne_zero_of_mul h1
  have f4 := right_ne_zero_of_mul h2
  have hP : (∏ ν, denR α (k ν) j (x₀ ν) x (lam ν)) ≠ 0 := by rw [← hV]; exact mul_ne_zero f3 f4
  have hr : PR α k x₀ j lam x ≠ 0 := right_ne_zero_of_mul (hR ▸ hP)
  constructor
  · unfold elP quoL
    rcases Nat.lt_or_eq_of_le hJ with h | h
    · have hB := cuts_B (x₀ := x₀) hL hk lam x hj h
      rw [ite_eq_left h, ite_eq_left h, H.red hl hu, H.red hl (by omega), H.red hl hv, H.red hl hv, PB_ord h]
      generalize (∏ ν, cutF α (k ν) (row α j).u (phU α j) (x₀ ν) x (lam ν)) = n3 at *
      generalize (∏ ν, cutF α (k ν) (dimD α j + (row α j).v) (phD α j + phV α j - π) (x₀ ν) x (lam ν)) = n4 at *
      generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (x + (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n5 at *
      generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (x - (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n6 at *
      generalize (∏ ν, denR α (k ν) j (x₀ ν) x (lam ν)) = P at *
      generalize PR α k x₀ j lam x = r at *
      generalize PN α k x₀ j lam x = n at *
      generalize Tr (row α j).u lam (x + phU α j * Complex.I) = C at *
      generalize Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) = E at *
      generalize Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = F at *
      generalize Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = G at *
      field_simp
      linear_combination C * E * hB - C * E * n * hV
    · subst h
      have hB := cuts_B_last (x₀ := x₀) hL hk lam x
      have hW := cuts_V_last (α := α) (J := j) (k := k) (x₀ := x₀) lam x
      have hd := (hL.last j rfl).2
      have hb : PB α j k x₀ j lam x ≠ 0 := fun h0 => hr (by rw [PR_last hL hk, h0]; norm_num)
      rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at f1 f3
      rw [ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _), H.red hl hu, H.red hl hv]
      rw [← hW] at hB
      generalize (∏ ν, cutF α (k ν) (row α j).u (phU α j) (x₀ ν) x (lam ν)) = n3 at *
      generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) x (lam ν)) = n5 at *
      generalize PB α j k x₀ j lam x = b at *
      generalize PN α k x₀ j lam x = n at *
      generalize Tr (row α j).u lam (x + phU α j * Complex.I) = C at *
      generalize Tr (row α j).v lam (x + phV α j * Complex.I) = F at *
      field_simp
      linear_combination C * epsS α p k * hB
  · rw [H.eh_eq hL hk hp hl hj hJ f1 f2 hr]
    unfold quoH
    rw [H.red hl (by omega), H.red hl (by omega), H.red hl hv, H.red hl hv]
    rw [← hV] at hR
    generalize (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (x + (π * (row α j).c : ℝ) * Complex.I) (lam ν)) = n1 at *
    generalize (∏ ν, cutF α (k ν) (dimD α j) (phD α j) (x₀ ν) (x - (π * (row α j).c : ℝ) * Complex.I) (lam ν)) = n2 at *
    generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (x + (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n5 at *
    generalize (∏ ν, cutF α (k ν) (row α j).v (phV α j) (x₀ ν) (x - (π * (row α j).d : ℝ) * Complex.I) (lam ν)) = n6 at *
    generalize PR α k x₀ j lam x = r at *
    generalize Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) = A at *
    generalize Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) = B at *
    generalize Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = F at *
    generalize Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) = G at *
    field_simp
    linear_combination A * B * hR

/-- e^{l_j(x)} and e^{h_j(x)} are the limits of the quotients of the transfer eigenvalues, so common factors are cancelled before
evaluation. -/
theorem quot_tendsto (hp : dimD α J * α = p) {lam : ι → ℂ} (hl : lam ∈ U) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) {x : ℂ}
    (n1 : Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n2 : Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0)
    (n3 : PR α k x₀ j lam x ≠ 0) :
    Tendsto (quoL α J p k T j lam) (𝓝[≠] x) (𝓝 (elP α J p k x₀ Tr j lam x)) ∧
      Tendsto (quoH α T j lam) (𝓝[≠] x) (𝓝 (ehP α z j (elP α J p k x₀ Tr j lam x))) := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hD : dimD α j = (row α j).u + (row α j).v := rfl
  have c1 := (H.entire lam hl (row α j).u hu).continuous
  have c2 := (H.entire lam hl (row α j).v hv).continuous
  have c3 := (H.entire lam hl (dimD α j + (row α j).v) (by omega)).continuous
  have cN := (PN_diff (α := α) (k := k) (x₀ := x₀) j lam).continuous
  have cB := (PB_diff (α := α) (J := J) (k := k) (x₀ := x₀) j lam).continuous
  have a1 : Continuous fun x : ℂ => Tr (row α j).u lam (x + phU α j * Complex.I) := c1.comp (by fun_prop)
  have a2 : Continuous fun x : ℂ => Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) :=
    c3.comp (by fun_prop)
  have a3 : Continuous fun x : ℂ => Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) :=
    c2.comp (by fun_prop)
  have a4 : Continuous fun x : ℂ => Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) :=
    c2.comp (by fun_prop)
  have a5 : Continuous fun x : ℂ => Tr (row α j).v lam (x + phV α j * Complex.I) := c2.comp (by fun_prop)
  have key : ContinuousAt (elP α J p k x₀ Tr j lam) x := by
    rcases Nat.lt_or_eq_of_le hJ with h | rfl
    · rw [← PB_ord h] at n3
      have e : elP α J p k x₀ Tr j lam = fun x => Tr (row α j).u lam (x + phU α j * Complex.I) *
          Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) /
          (Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
            Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) *
          (PN α k x₀ j lam x / PB α J k x₀ j lam x) := by
        funext x; unfold elP quoL; rw [ite_eq_left h]
      rw [e]
      exact ((a1.mul a2).continuousAt.div (a3.mul a4).continuousAt (mul_ne_zero n1 n2)).mul
        (cN.continuousAt.div cB.continuousAt n3)
    · have hd := (hL.last j rfl).2
      have hb : PB α j k x₀ j lam x ≠ 0 := fun h0 => n3 (by rw [PR_last hL hk, h0]; norm_num)
      rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero] at n1
      have e : elP α j p k x₀ Tr j lam = fun x => epsS α p k * (Tr (row α j).u lam (x + phU α j * Complex.I) /
          Tr (row α j).v lam (x + phV α j * Complex.I)) * (PN α k x₀ j lam x / PB α j k x₀ j lam x) := by
        funext x; unfold elP quoL; rw [ite_eq_right (lt_irrefl _)]
      rw [e]
      exact (continuousAt_const.mul (a1.continuousAt.div a5.continuousAt n1)).mul
        (cN.continuousAt.div cB.continuousAt hb)
  have dT := H.T_diff hl hv
  obtain ⟨y0, hy0⟩ := (H.T_low hl hv).ne
  have ev : ∀ᶠ y in 𝓝[≠] x, T (row α j).v lam (y + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0 ∧
      T (row α j).v lam (y - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) ≠ 0 := by
    refine (punct_ne (P := fun y => T (row α j).v lam (y + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
      (dT.comp (by fun_prop)) ⟨y0 - phV α j * Complex.I - (π * (row α j).d : ℝ) * Complex.I, ?_⟩ x).and
      (punct_ne (P := fun y => T (row α j).v lam (y - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
      (dT.comp (by fun_prop)) ⟨y0 - phV α j * Complex.I + (π * (row α j).d : ℝ) * Complex.I, ?_⟩ x)
    · rwa [sub_add_cancel, sub_add_cancel]
    · rwa [add_sub_cancel_right, sub_add_cancel]
  constructor
  · refine (key.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [ev] with y hy
    exact (H.quot hL hk hp hl hj hJ hy.1 hy.2).1.symm
  · refine ((((ehP_cont α z j).continuousAt).comp key).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [ev] with y hy
    exact (H.quot hL hk hp hl hj hJ hy.1 hy.2).2.symm

end FusionP

end Quotients

/-! ### The largest eigenvalue -/

section Lambda
variable {ι : Type*} [Fintype ι]
variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

/-- The first row in (3.25): G_2 = s_α * w_1. -/
theorem Strips.first {G : ℕ → ℂ → ℂ} (S : Strips α J G) (hL : IsLen α J) (x : ℝ) :
    ∫ y : ℝ, (sP α (x - y) : ℂ) * WG α G 1 y = G 2 x := by
  have hα := hL.pos
  have D := S.dec 1 le_rfl (hL.last J rfl).1
  obtain ⟨C, hC⟩ := D.bdd
  have e : ∀ y : ℝ, WG α G 1 y = G 2 (y + (π*α:ℝ) * Complex.I) + G 2 (y - (π*α:ℝ) * Complex.I) := fun y => by
    unfold WG
    rw [show (row α 1).v = 1 from rfl, S.one, S.one, add_zero, sub_zero]; rfl
  simp only [e, sP_eq hα]
  refine strip_shift (M := |C|) (mul_pos Real.pi_pos hα) (fun w hw => (D.diff w hw).continuousAt.continuousWithinAt)
    (fun w hw => (D.diff w (le_of_lt hw)).differentiableWithinAt) (fun w hw => (hC w hw).trans ?_) x
  have h1 : (Real.cosh (1/2 * w.re))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh _)
  have h2 : 0 < (Real.cosh (1/2 * w.re))⁻¹ := by positivity
  calc _ ≤ |C| * (Real.cosh (1/2 * w.re))⁻¹ := mul_le_mul_of_nonneg_right (le_abs_self C) h2.le
    _ ≤ |C| * 1 := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
    _ = _ := mul_one _

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J)
include H

/-- Λ is the limit at y = 0 of 𝒯_2(y)/(∏ Q*_{m-1}(r) ∏ G_d(ζ)), (3.20). -/
theorem Lam_tendsto {lam : ι → ℂ} (hl : lam ∈ U) :
    Tendsto (fun y => T 2 lam y / (remS α k x₀ 2 lam y * ∏ ν, Raw.phiH (x₀ ν + phD α (k ν) * Complex.I + dimD α (k ν) * etaP α) *
        Raw.phiH (x₀ ν + phD α (k ν) * Complex.I - dimD α (k ν) * etaP α))) (𝓝[≠] 0) (𝓝 (LamP α k x₀ Tr lam)) := by
  have h1 : ContinuousAt (fun y => Tr 2 lam y / ∏ ν, Raw.phiH (x₀ ν + phD α (k ν) * Complex.I + dimD α (k ν) * etaP α) *
      Raw.phiH (x₀ ν + phD α (k ν) * Complex.I - dimD α (k ν) * etaP α)) 0 :=
    ((H.entire lam hl 2 (by omega)).continuous.div_const _).continuousAt
  refine (h1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [punct_ne (remS_diff (α := α) (k := k) (x₀ := x₀) 2 lam) (remS_low 2 lam).ne 0] with y hy
  rw [H.reduced lam hl 2 (by omega), mul_comm (remS α k x₀ 2 lam y), mul_div_mul_right _ _ hy]

include hL hk

theorem Tr_two : Tr 2 0 0 = chi z 2 * ∏ ν, Raw.phiH (x₀ ν + phD α (k ν) * Complex.I + dimD α (k ν) * etaP α) *
    Raw.phiH (x₀ ν + phD α (k ν) * Complex.I - dimD α (k ν) * etaP α) := by
  rw [H.residual (by omega)]
  congr 1
  refine Finset.prod_congr rfl fun ν _ => ?_
  have h2 : 2 ≤ dimD α (k ν) := by
    have := u_pos α (k ν) (hk ν).1; have := v_pos α (k ν); unfold dimD; omega
  unfold Column.resid
  rw [show min (dimD α (k ν)) 2 - 1 = 1 by omega, Finset.Icc_self, Finset.prod_singleton, sub_zero]
  congr 2 <;> · push_cast; ring

theorem Tr_two_ne : Tr 2 0 0 ≠ 0 := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have h1 := H.Tr_ne h hk le_rfl (hL.last J rfl).1 (y := 0) (by
    rw [(thermal_row α).2, Complex.zero_im, sub_zero, abs_zero]
    exact mul_nonneg Real.pi_pos.le (h.inv 1 (hL.last J rfl).1).c_pos.le)
  exact h1

/-- Λ = 2 cosh(z/2) at zero displacement. -/
theorem Lam_zero : LamP α k x₀ Tr 0 = (2 * Real.cosh (z/2) : ℝ) := by
  have h1 := H.Tr_two hL hk
  have h2 := H.Tr_two_ne hL hk
  rw [h1] at h2
  unfold LamP
  rw [h1, mul_div_assoc, div_self (right_ne_zero_of_mul h2), mul_one, Model.chi_two]

/-- δ log Λ = G_2(0). -/
theorem Lam_ratio (lam : ι → ℂ) : LamP α k x₀ Tr lam / LamP α k x₀ Tr 0 = Tr 2 lam 0 / Tr 2 0 0 := by
  have h2 := H.Tr_two_ne hL hk
  rw [H.Tr_two hL hk] at h2
  unfold LamP
  exact div_div_div_cancel_right₀ (right_ne_zero_of_mul h2) _ _

/-- log Λ = log(2 cosh(z/2)) + G_2(0). -/
theorem log_Lam {lam : ι → ℂ} (hl : lam ∈ U) (hG : Good α J k Tr lam) :
    Complex.log (LamP α k x₀ Tr lam) = (Real.log (2 * Real.cosh (z/2)) : ℝ) + Column.GD Tr 2 lam 0 := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hJ := (hL.last J rfl).1
  have hc : 0 < 2 * Real.cosh (z/2) := by positivity
  obtain ⟨-, -, h1, h2, -⟩ := H.strip_exp h hk hl hG (Fit.dim le_rfl hJ) (y := 0) (by
    rw [(thermal_row α).2, Complex.zero_im, sub_zero, abs_zero]
    exact mul_nonneg Real.pi_pos.le (h.inv 1 hJ).c_pos.le)
  have h3 := H.Lam_ratio hL hk lam
  have h4 := H.Lam_zero hL hk
  have h5 : LamP α k x₀ Tr 0 ≠ 0 := by rw [h4]; exact Complex.ofReal_ne_zero.2 hc.ne'
  rw [show dimD α 1 = 2 from rfl] at h1 h2
  rw [h1, mul_div_cancel_left₀ _ (H.Tr_two_ne hL hk), div_eq_iff h5, h4, mul_comm (Complex.exp _)] at h3
  have w1 : wt (-1) (0:ℂ) ≤ 1 := (wt_mono (by norm_num) _).trans (wt_zero _).le
  rw [h3, log_shift hc (h2.trans_lt (by linarith [Real.pi_gt_three]))]

end FusionP

end Lambda

/-! ### 𝒦 on functions with decay -/

section Linear
variable {α : ℝ} {N : ℕ∞}

theorem KP_sub_ci (hL : IsLen α N) {f g h : ℕ → ℝ → ℝ} (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (f i))
    (hg : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (g i)) (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ x, h i x = f i x - g i x)
    {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) : KP α N h j x = KP α N f j x - KP α N g j x := by
  set F : ℕ → BoundedContinuousFunction ℝ ℝ := fun i => if hi : 1 ≤ i ∧ (i:ℕ∞) ≤ N then (hf i hi.1 hi.2).toB else 0 with hF
  set G : ℕ → BoundedContinuousFunction ℝ ℝ := fun i => if hi : 1 ≤ i ∧ (i:ℕ∞) ≤ N then (hg i hi.1 hi.2).toB else 0 with hG
  have eF : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ y, f i y = F i y := fun i a b y => by
    rw [hF]; beta_reduce; rw [dite_eq_left ⟨a, b⟩]; rfl
  have eG : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ y, g i y = G i y := fun i a b y => by
    rw [hG]; beta_reduce; rw [dite_eq_left ⟨a, b⟩]; rfl
  rw [KP_congr (h' := fun i y => (F i - G i) y) (fun i a b y => by rw [hh i a b, eF i a b, eG i a b]; rfl) h1 h2,
    KP_congr eF h1 h2, KP_congr eG h1 h2, KP_KB hL h1 h2, KP_KB hL h1 h2 F, KP_KB hL h1 h2 G, KB_sub]
  rfl

/-- 𝒦 is linear on complex functions which are continuous, bounded and integrable. -/
theorem KPc_sub (hL : IsLen α N) {f g h : ℕ → ℝ → ℂ}
    (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (fun x => (f i x).re) ∧ CI fun x => (f i x).im)
    (hg : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → CI (fun x => (g i x).re) ∧ CI fun x => (g i x).im)
    (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → ∀ x, h i x = f i x - g i x) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    KPc α N h j x = KPc α N f j x - KPc α N g j x := by
  have r := KP_sub_ci hL (f := fun i x => (f i x).re) (g := fun i x => (g i x).re) (h := fun i x => (h i x).re)
    (fun i a b => (hf i a b).1) (fun i a b => (hg i a b).1) (fun i a b x => by rw [hh i a b, Complex.sub_re]) h1 h2 x
  have s := KP_sub_ci hL (f := fun i x => (f i x).im) (g := fun i x => (g i x).im) (h := fun i x => (h i x).im)
    (fun i a b => (hf i a b).2) (fun i a b => (hg i a b).2) (fun i a b x => by rw [hh i a b, Complex.sub_im]) h1 h2 x
  unfold KPc
  exact Complex.ext r s

/-- A continuous function with the decay e^{-|x|/2} has real and imaginary parts in the class of the transforms. -/
theorem ci_of_decay {f : ℝ → ℂ} (hc : Continuous f) {C : ℝ} (hC : ∀ x : ℝ, ‖f x‖ ≤ C * Real.exp (-|x|/2)) :
    CI (fun x => (f x).re) ∧ CI fun x => (f x).im := by
  have e1 : ∀ x : ℝ, Real.exp (-|x|/2) ≤ (Real.cosh (1/2 * x))⁻¹ := fun x => by
    rw [neg_div, Real.exp_neg]
    refine inv_anti₀ (Real.cosh_pos _) ?_
    rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), Real.cosh_eq, show 1/2 * |x| = |x|/2 by ring]
    have := Real.exp_le_exp.2 (show -(|x|/2) ≤ |x|/2 by linarith [abs_nonneg x])
    linarith
  have hC0 : 0 ≤ C := by
    have := (norm_nonneg _).trans (hC 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hi : Integrable f := by
    refine ((integrable_sech (c := 1/2) (by norm_num)).const_mul C).mono' hc.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    exact (hC x).trans (mul_le_mul_of_nonneg_left (e1 x) hC0)
  have hb : ∀ x, ‖f x‖ ≤ C := fun x => (hC x).trans (by
    have : Real.exp (-|x|/2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg x])
    nlinarith)
  exact ⟨⟨Complex.continuous_re.comp hc, hi.re, C, fun x => (Complex.abs_re_le_norm _).trans (hb x)⟩,
    ⟨Complex.continuous_im.comp hc, hi.im, C, fun x => (Complex.abs_im_le_norm _).trans (hb x)⟩⟩

end Linear

/-! ### The relations of the rows -/

section Conclusion
variable {ι : Type*} [Fintype ι]
variable {α : ℝ} {J p : ℕ} {z : ℝ} {k : ι → ℕ} {x₀ : ι → ℝ} {U : Set (ι → ℂ)} {T Tr : ℕ → (ι → ℂ) → ℂ → ℂ}

theorem Strips.cont_W {G : ℕ → ℂ → ℂ} (S : Strips α J G) (hL : IsLen α J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) :
    Continuous (WG α G j) := by
  have hI := (hL.adm (hL.last J rfl).1 le_rfl).inv j hJ
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have p := S.dec j hj hJ
  have q := S.dec_v hL hj hJ
  have s : ∀ (x β : ℝ), (x:ℂ) - β * Complex.I = x + (-β : ℝ) * Complex.I := fun x β => by push_cast; ring
  have e : WG α G j = fun x : ℝ => G (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I) +
      G (dimD α j) (x + (-(π * (row α j).c) : ℝ) * Complex.I) - (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) +
        G (row α j).v (x + (-(π * (row α j).d) : ℝ) * Complex.I)) := by
    funext x; unfold WG; rw [s, s]
  rw [e]
  exact ((p.cont (abs_of_nonneg c0).le).add (p.cont (by rw [abs_neg]; exact (abs_of_nonneg c0).le))).sub
    ((q.cont (abs_of_nonneg d0).le).add (q.cont (by rw [abs_neg]; exact (abs_of_nonneg d0).le)))

theorem Strips.cont_V {G : ℕ → ℂ → ℂ} (S : Strips α J G) (hL : IsLen α J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) :
    Continuous (VG α J G j) := by
  have hI := (hL.adm (hL.last J rfl).1 le_rfl).inv j hJ
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have q := S.dec_v hL hj hJ
  have s : ∀ (x β : ℝ), (x:ℂ) - β * Complex.I = x + (-β : ℝ) * Complex.I := fun x β => by push_cast; ring
  have o : ∀ {D : ℕ} {b : ℝ}, 0 ≤ b → Dec b (G D) → Continuous fun x : ℝ => G D x := fun hb q => by
    have := q.cont (b' := 0) (by rwa [abs_zero])
    simpa using this
  have cu := o le_rfl (S.dec_u hL hj hJ)
  by_cases h3 : j < J
  · have e : VG α J G j = fun x : ℝ => G (row α j).u x + G (dimD α j + (row α j).v) x -
        (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) +
          G (row α j).v (x + (-(π * (row α j).d) : ℝ) * Complex.I)) := by
      funext x; unfold VG; rw [ite_eq_left h3, s]
    rw [e]
    exact (cu.add (o le_rfl (S.dec_next hL hj h3))).sub
      ((q.cont (abs_of_nonneg d0).le).add (q.cont (by rw [abs_neg]; exact (abs_of_nonneg d0).le)))
  · have e : VG α J G j = fun x : ℝ => G (row α j).u x - G (row α j).v x := by
      funext x; unfold VG; rw [ite_eq_right h3]
    rw [e]
    exact cu.sub (o d0 q)

namespace FusionP
variable (H : FusionP α J p z k x₀ U T Tr) (h : Adm α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {lam : ι → ℂ} (hl : lam ∈ U)
  (hG : Good α J k Tr lam)
include H h hk hl hG

theorem GL_le {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im| ≤ π * b) {x : ℝ} (hx : y.re = x) :
    ‖Column.GD Tr D lam (y + phL α J D * Complex.I)‖ ≤ 3/8 * Real.exp (-|x|/2) := by
  rw [GL_fit (H.GD_one hl) hF]
  have hy' : |(y + φ * Complex.I).im - φ| ≤ π * b := by simpa using hy
  refine (H.strip_exp h hk hl hG hF hy').2.2.2.1.trans_eq ?_
  unfold wt
  rw [show (y + φ * Complex.I).re = x by simpa using hx]
  congr 2; ring

theorem WG_le {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    ‖WG α (fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I)) j x‖ ≤ 3/2 * Real.exp (-|x|/2) ∧
    ‖VG α J (fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I)) j x‖ ≤ 3/2 * Real.exp (-|x|/2) := by
  have hI := h.inv j hJ
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have im : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have rp : ∀ β : ℝ, ((x:ℂ) + β * Complex.I).re = x := fun β => by simp
  have rm : ∀ β : ℝ, ((x:ℂ) - β * Complex.I).re = x := fun β => by simp
  have i0 : ∀ {b : ℝ}, 0 ≤ b → |((x:ℂ)).im| ≤ π * b := fun hb => by
    rw [Complex.ofReal_im, abs_zero]; exact mul_nonneg Real.pi_pos.le hb
  have a1 := H.GL_le h hk hl hG (Fit.dim hj hJ) (ip _ c0) (rp _)
  have a2 := H.GL_le h hk hl hG (Fit.dim hj hJ) (im _ c0) (rm _)
  have b1 := H.GL_le h hk hl hG (Fit.v h hj hJ) (ip _ d0) (rp _)
  have b2 := H.GL_le h hk hl hG (Fit.v h hj hJ) (im _ d0) (rm _)
  have b0 := H.GL_le h hk hl hG (Fit.v h hj hJ) (i0 hI.d_nonneg) (Complex.ofReal_re x)
  have u0 := H.GL_le h hk hl hG (Fit.u h hj hJ) (i0 le_rfl) (Complex.ofReal_re x)
  have e0 := Real.exp_pos (-|x|/2)
  constructor
  · unfold WG
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith
  · unfold VG
    split_ifs with h3
    · have n0 := H.GL_le h hk hl hG (Fit.next h hj h3) (i0 le_rfl) (Complex.ofReal_re x)
      refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
      linarith
    · refine (norm_sub_le _ _).trans ?_
      linarith

end FusionP

/-- The relations of 08_easyplane.tex:193-243 at one displacement λ, for all rows 1 ≤ j ≤ J_* and all real x.  The numbers in the
fields are the lines of 08_easyplane.tex. -/
structure ElimP (α : ℝ) (J p : ℕ) (z : ℝ) (k : ι → ℕ) (x₀ : ι → ℝ) (T Tr : ℕ → (ι → ℂ) → ℂ → ℂ) (lam : ι → ℂ) : Prop where
  /-- e^{l_j(x)} and e^{h_j(x)} are the limits of the quotients of the transfer eigenvalues (193-205). -/
  quot : ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ, Tendsto (quoL α J p k T j lam) (𝓝[≠] (x:ℂ)) (𝓝 (elP α J p k x₀ Tr j lam x)) ∧
    Tendsto (quoH α T j lam) (𝓝[≠] (x:ℂ)) (𝓝 (ehP α z j (elP α J p k x₀ Tr j lam x)))
  /-- G_1 = 0, since 𝒯̃_1 = 1. -/
  one : ∀ y, Column.GD Tr 1 lam y = 0
  /-- w_j = δh_j - R_j = G_D(x + iπc) + G_D(x - iπc) - G_v(x + iπd) - G_v(x - iπd) (226-229). -/
  width : ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ, dhP α J p z k x₀ Tr j lam x - sumR α k x₀ j lam x =
    Column.GD Tr (dimD α j) lam (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
      Column.GD Tr (dimD α j) lam (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) -
      (Column.GD Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        Column.GD Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
  /-- δl_j - B_j = G_u + G_{D+v} - G_v(x + iπd) - G_v(x - iπd) for j < J_* (230). -/
  level : ∀ j, 1 ≤ j → j < J → ∀ x : ℝ, dlP α J p z k x₀ Tr j lam x - sumB α J k x₀ j lam x =
    Column.GD Tr (row α j).u lam (x + phU α j * Complex.I) +
      Column.GD Tr (dimD α j + (row α j).v) lam (x + (phD α j + phV α j - π : ℝ) * Complex.I) -
      (Column.GD Tr (row α j).v lam (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        Column.GD Tr (row α j).v lam (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I))
  /-- δl_{J_*} - B_{J_*} = G_u - G_v (231). -/
  last : ∀ x : ℝ, dlP α J p z k x₀ Tr J lam x - sumB α J k x₀ J lam x =
    Column.GD Tr (row α J).u lam (x + phU α J * Complex.I) - Column.GD Tr (row α J).v lam (x + phV α J * Complex.I)
  /-- All functions are continuous on the line. -/
  cont : ∀ j, 1 ≤ j → j ≤ J → (Continuous fun x : ℝ => dhP α J p z k x₀ Tr j lam x) ∧
    (Continuous fun x : ℝ => dlP α J p z k x₀ Tr j lam x) ∧ (Continuous fun x : ℝ => sumR α k x₀ j lam x) ∧
    Continuous fun x : ℝ => sumB α J k x₀ j lam x
  /-- The decay of the logarithmic differences at both ends (219-221). -/
  decay : ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ,
    ‖dhP α J p z k x₀ Tr j lam x‖ ≤ (3/2 + ∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
    ‖dlP α J p z k x₀ Tr j lam x‖ ≤ (3/2 + ∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
    ‖sumR α k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
    ‖sumB α J k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2)
  /-- δl = 𝒦δh + B - 𝒦R (241). -/
  elim : ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ, dlP α J p z k x₀ Tr j lam x =
    KPc α J (fun i y => dhP α J p z k x₀ Tr i lam y) j x + sumB α J k x₀ j lam x - KPc α J (fun i y => sumR α k x₀ i lam y) j x
  /-- δ log Λ = (s_α * (δh_1 - R_1))(0) (242). -/
  value : Complex.log (LamP α k x₀ Tr lam / LamP α k x₀ Tr 0) =
    ∫ y : ℝ, (sP α (0 - y) : ℂ) * (dhP α J p z k x₀ Tr 1 lam y - sumR α k x₀ 1 lam y)

/-- **Elimination at rational angles** (08_easyplane.tex:171-243): for all sufficiently small displacements of finitely many
pairs of dimensions D_k in the table, the relations between the functions of the rows and the functions G_l, the relation
δl = 𝒦δh + B - 𝒦R with the operator 𝒦 of (4.21), and δ log Λ = (s_α * (δh_1 - R_1))(0). -/
theorem elimination_plane (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hp : dimD α J * α = p)
    (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) : ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ElimP α J p z k x₀ T Tr lam := by
  filter_upwards [H.good hL hk] with lam ⟨hl, hG⟩
  have hJ1 := (hL.last J rfl).1
  have hd := (hL.last J rfl).2
  have h := hL.adm hJ1 le_rfl
  have S := H.strips h hk hl hG
  have g1 := H.GD_one hl
  have hw : ∀ x : ℝ, wt (-1) x = Real.exp (-|x|/2) := fun x => by
    unfold wt; rw [Complex.ofReal_re]; congr 1; ring
  have E := fun j (hj : 1 ≤ j) (hJ : j ≤ J) x => H.edges h hk hl hG hL hp hj hJ x
  have Q := fun j (hj : 1 ≤ j) (hJ : j ≤ J) x => H.WG_le h hk hl hG hj hJ x
  have cc := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => hG.small.cont (x₀ := x₀) hL hk hj hJ
  have rr := fun j (hj : 1 ≤ j) (hJ : j ≤ J) x => hG.small.rows (x₀ := x₀) hL hk hj hJ x
  have cw := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => S.cont_W hL hj hJ
  have cv := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => S.cont_V hL hj hJ
  have p1 := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => FusionP.GL_fit (α := α) g1 (Fit.dim hj hJ)
  have p2 := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => FusionP.GL_fit (α := α) g1 (Fit.v h hj hJ)
  have p3 := fun j (hj : 1 ≤ j) (hJ : j ≤ J) => FusionP.GL_fit (α := α) g1 (Fit.u h hj hJ)
  have ch : ∀ j, 1 ≤ j → j ≤ J → Continuous fun x : ℝ => dhP α J p z k x₀ Tr j lam x := fun j hj hJ => by
    rw [funext fun x => (E j hj hJ x).1]; exact (cw j hj hJ).add (cc j hj hJ).1
  have cl : ∀ j, 1 ≤ j → j ≤ J → Continuous fun x : ℝ => dlP α J p z k x₀ Tr j lam x := fun j hj hJ => by
    rw [funext fun x => (E j hj hJ x).2]; exact (cv j hj hJ).add (cc j hj hJ).2
  have de : ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ,
      ‖dhP α J p z k x₀ Tr j lam x‖ ≤ (3/2 + ∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
      ‖dlP α J p z k x₀ Tr j lam x‖ ≤ (3/2 + ∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
      ‖sumR α k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) ∧
      ‖sumB α J k x₀ j lam x‖ ≤ (∑ ν, Real.exp (|x₀ ν|/2)) * Real.exp (-|x|/2) := fun j hj hJ x => by
    have r1 := (rr j hj hJ x).1.2.2
    have r2 := (rr j hj hJ x).2.2.2
    rw [hw] at r1 r2
    refine ⟨?_, ?_, r1, r2⟩
    · rw [(E j hj hJ x).1, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (Q j hj hJ x).1 r1)
    · rw [(E j hj hJ x).2, add_mul]
      exact (norm_add_le _ _).trans (add_le_add (Q j hj hJ x).2 r2)
  refine ⟨fun j hj hJ x => ?_, g1, fun j hj hJ x => ?_, fun j hj hJ x => ?_, fun x => ?_,
    fun j hj hJ => ⟨ch j hj hJ, cl j hj hJ, cc j hj hJ⟩, de, fun j hj hJ x => ?_, ?_⟩
  · have hI := h.inv j hJ
    have ip : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
      simp [abs_of_nonneg hβ]
    have im : ∀ β φ : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I + φ * Complex.I).im - φ| ≤ β := fun β φ hβ => by
      simp [abs_of_nonneg hβ]
    have hd0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
    exact H.quot_tendsto hL hk hp hl hj hJ (H.strip_exp h hk hl hG (Fit.v h hj hJ) (ip _ _ hd0)).2.1
      (H.strip_exp h hk hl hG (Fit.v h hj hJ) (im _ _ hd0)).2.1 (hG.small.rows_ne (x₀ := x₀) hL hk hj hJ x).1
  · rw [(E j hj hJ x).1, add_sub_cancel_right]
    unfold WG
    dsimp only
    rw [p1 j hj hJ, p1 j hj hJ, p2 j hj hJ, p2 j hj hJ]
  · have p4 := FusionP.GL_fit (α := α) g1 (Fit.next h hj hJ)
    rw [(E j hj hJ.le x).2, add_sub_cancel_right]
    unfold VG
    dsimp only
    rw [ite_eq_left hJ, p3 j hj hJ.le, p4, p2 j hj hJ.le, p2 j hj hJ.le]
  · rw [(E J hJ1 le_rfl x).2, add_sub_cancel_right]
    unfold VG
    dsimp only
    rw [ite_eq_right (lt_irrefl _), p3 J hJ1 le_rfl, p2 J hJ1 le_rfl]
  · have hN : ∀ {i : ℕ}, (i:ℕ∞) ≤ (J:ℕ∞) → i ≤ J := fun hi => by exact_mod_cast hi
    have k1 := KPc_sub (N := J) hL (f := fun i y => dhP α J p z k x₀ Tr i lam y) (g := fun i y => sumR α k x₀ i lam y)
      (h := WG α fun D y => Column.GD Tr D lam (y + phL α J D * Complex.I))
      (fun i a b => ci_of_decay (ch i a (hN b)) fun x => (de i a (hN b) x).1)
      (fun i a b => ci_of_decay (cc i a (hN b)).1 fun x => (de i a (hN b) x).2.2.1)
      (fun i a b x => by rw [(E i a (hN b) x).1, add_sub_cancel_right]) hj (by exact_mod_cast hJ) x
    rw [S.elim hL hj hJ x] at k1
    rw [(E j hj hJ x).2, k1]
    ring
  · have k2 := S.first hL 0
    rw [H.Lam_ratio hL hk]
    have e2 : phL α J 2 = 0 := (phL_dim (α := α) le_rfl hJ1).trans (thermal_row α).2
    rw [e2, Complex.ofReal_zero, zero_mul, add_zero] at k2
    change Column.GD Tr 2 lam 0 = _
    rw [← k2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [(E 1 le_rfl hJ1 y).1, add_sub_cancel_right]

/-- **(4.24)** on the line at zero displacement: e^{l_j} and e^{h_j} have the values of the constant solution, which are
χ_u χ_{D+v}/χ_v² or χ_u/χ_v (`lP0_exp`) and (χ_D/χ_v)² (`Step.exp_refH`). -/
theorem zero_line (H : FusionP α J p z k x₀ U T Tr) (hL : IsLen α J) (hp : dimD α J * α = p)
    (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) :
    elP α J p k x₀ Tr j 0 x = (Real.exp (lP0 α z j) : ℝ) ∧
      ehP α z j (elP α J p k x₀ Tr j 0 x) = (Real.exp ((row α j).refH z) : ℝ) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hG := (H.good hL hk).self_of_nhds
  have hd0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le (h.inv j hJ).d_nonneg
  have h1 := H.el_zero hL hk hp hj hJ
    (H.strip_exp h hk hG.1 hG.2 (Fit.v h hj hJ) (y := x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)
      (by simp [abs_of_nonneg hd0])).1
    (H.strip_exp h hk hG.1 hG.2 (Fit.v h hj hJ) (y := x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)
      (by simp [abs_of_nonneg hd0])).1
    (SmallS.rows_zero (x₀ := x₀) hL hk hj hJ x).2.1
  exact ⟨h1, by rw [h1, ehP_exp, hP_zero α z hj]⟩

/-- For one displaced pair the terms R_j and B_j of the elimination have at λ = 0 the derivatives r'_j and B'_j of (4.30), and
B' - 𝒦r' is the source a^{(k)} (`Src.source_kernel`). -/
theorem hasDerivAt_sums [DecidableEq ι] (hL : IsLen α J) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) (ν : ι) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J)
    (x : ℝ) :
    HasDerivAt (fun t : ℂ => sumR α k x₀ j (Pi.single ν t) x) (Complex.I * π * (rker α (k ν) j (x₀ ν - x) : ℝ)) 0 ∧
    HasDerivAt (fun t : ℂ => sumB α J k x₀ j (Pi.single ν t) x) (Complex.I * π * (bker α (k ν) j (x₀ ν - x) : ℝ)) 0 := by
  have log_self : ∀ a : ℂ, Complex.log (a / a) = 0 := fun a => by
    rcases eq_or_ne a 0 with rfl | h
    · rw [div_zero, Complex.log_zero]
    · rw [div_self h, Complex.log_one]
  have k2 : (k ν:ℕ∞) ≤ J := by exact_mod_cast (hk ν).2
  have j2 : (j:ℕ∞) ≤ J := by exact_mod_cast hJ
  have eR : (fun t : ℂ => sumR α k x₀ j (Pi.single ν t) x) = fun t => Rj α (k ν) j ((x₀ ν - x : ℝ) : ℂ) t := by
    funext t
    unfold sumR
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [Pi.single_eq_of_ne hμ]; exact log_self _)
      (fun h => absurd (Finset.mem_univ ν) h), Pi.single_eq_same, Complex.ofReal_sub]
  have eB : (fun t : ℂ => sumB α J k x₀ j (Pi.single ν t) x) = fun t => Bj α J (k ν) j ((x₀ ν - x : ℝ) : ℂ) t := by
    funext t
    unfold sumB
    rw [Finset.sum_eq_single ν (fun μ _ hμ => by rw [Pi.single_eq_of_ne hμ]; exact log_self _)
      (fun h => absurd (Finset.mem_univ ν) h), Pi.single_eq_same, Complex.ofReal_sub]
  rw [eR, eB]
  exact ⟨hasDerivAt_Rj hL (hk ν).1 k2 hj j2 _, hasDerivAt_Bj hL (hk ν).1 k2 hj j2 _⟩

/-- For α = p/s in lowest terms the last dimension of the table is s. -/
theorem dim_last {p s : ℕ} (hs : 0 < s) (hc : p.Coprime s) (hL : IsLen ((p:ℝ)/s) J) : dimD ((p:ℝ)/s) J = s := by
  obtain ⟨-, q, h1, h2, -⟩ := hL.complete.rational
  have hD : 0 < (row ((p:ℝ)/s) J).u + (row ((p:ℝ)/s) J).v := by have := v_pos ((p:ℝ)/s) J; omega
  unfold dimD
  generalize (row ((p:ℝ)/s) J).u + (row ((p:ℝ)/s) J).v = D at *
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hD' : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [div_eq_div_iff hs' hD'] at h1
  have h3 : (p:ℤ) * D = q * s := by exact_mod_cast h1
  have h4 : IsCoprime (s:ℤ) p := (Nat.isCoprime_iff_coprime.2 hc).symm
  have a1 : (s:ℤ) ∣ D := h4.dvd_of_dvd_mul_left ⟨q, by rw [h3]; ring⟩
  have a2 : (D:ℤ) ∣ s := h2.symm.dvd_of_dvd_mul_left ⟨p, by rw [← h3]; ring⟩
  exact Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 a2) (Int.natCast_dvd_natCast.1 a1)

/-- The elimination for α = p/s in lowest terms, where the last dimension is s and ε_* = (-1)^{pM'}. -/
theorem elimination_rational {p s : ℕ} (hs : 0 < s) (hc : p.Coprime s) (hL : IsLen ((p:ℝ)/s) J)
    (H : FusionP ((p:ℝ)/s) J p z k x₀ U T Tr) (hk : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J) :
    dimD ((p:ℝ)/s) J = s ∧ ∀ᶠ lam in 𝓝 (0 : ι → ℂ), ElimP ((p:ℝ)/s) J p z k x₀ T Tr lam := by
  have h1 := dim_last hs hc hL
  have hs' : (s:ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  exact ⟨h1, elimination_plane H hL (by rw [h1]; field_simp) hk⟩

end Conclusion

#print axioms Strips.elim
#print axioms FusionP.near
#print axioms FusionP.eh_eq
#print axioms FusionP.quot
#print axioms FusionP.quot_tendsto
#print axioms FusionP.Lam_tendsto
#print axioms FusionP.log_Lam
#print axioms zero_line
#print axioms elimination_plane
#print axioms elimination_rational
#print axioms hasDerivAt_sums

end XXZ.AnnalsGibbs.TBA.Plane
end
