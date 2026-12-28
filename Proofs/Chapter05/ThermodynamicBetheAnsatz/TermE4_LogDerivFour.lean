import AnnalsGibbs.ClaudeTBATermE3
import AnnalsGibbs.ClaudeTBATayP3

/-!
The linear equation for the variation δ_* at one displacement λ (12_endpoints.tex:212-234).

The functions G_D = δ_* log 𝒯_D at the phases φ_D of the table are holomorphic and bounded in the closed strips of half-width
πc_i: the factors of the extra site have distance at least π(d+2c) from the edges, the reduced eigenvalues have no zero there,
and the numerators and the denominators have the same degree in e^{±y/2} (`TermData.strips`).  The elimination of the shifts
holds for bounded functions by multiplication with e^{-δy²} and δ → 0 (`BStrips.elim`, `BStrips.first`).  With the relations of
the rows this gives, for all λ near 0 (`TermData.terminal`),
  δ_*l = 𝒦 δ_*h,   δ_*h = q δ_*l + e_{J_*} B_*,   δ_* log 𝒯_2(0) = (s_α * δ_*h_1)(0),
where q and B_* are the functions of e^{l_j} = `elP` in (4.23) and in 12_endpoints.tex:218-228.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Src Fus Tay Taylor

namespace Term

/-! ### Pointwise limits in 𝒦 -/

section Limits
variable {α : ℝ} {J : ℕ}

theorem cvC_lim (ν : Measure ℝ) [IsFiniteMeasure ν] {F : ℕ → ℝ →ᵇ ℂ} {f : ℝ →ᵇ ℂ} {M : ℝ} (hM : ∀ n y, ‖F n y‖ ≤ M)
    (h : ∀ y, Tendsto (fun n => F n y) atTop (𝓝 (f y))) (x : ℝ) :
    Tendsto (fun n => cvC ν (F n) x) atTop (𝓝 (cvC ν f x)) := by
  simp only [cvC_apply]
  exact tendsto_integral_of_dominated_convergence (fun _ => M)
    (fun n => ((F n).continuous.comp (by fun_prop)).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall fun y => hM n _) (Eventually.of_forall fun y => h _)

/-- 𝒦 preserves the pointwise convergence of uniformly bounded functions. -/
theorem KC_lim {F : ℕ → TabC J} {f : TabC J} {M : ℝ} (hM : ∀ n i y, ‖F n i y‖ ≤ M)
    (h : ∀ i y, Tendsto (fun n => F n i y) atTop (𝓝 (f i y))) (i : Fin J) (x : ℝ) :
    Tendsto (fun n => KC α J (F n) i x) atTop (𝓝 (KC α J f i x)) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 i 0)
  have hr : ∀ (j : ℕ) (ν : Measure ℝ) [IsFiniteMeasure ν],
      Tendsto (fun n => cvC ν (rowC j (F n)) x) atTop (𝓝 (cvC ν (rowC j f) x)) := by
    intro j ν _
    by_cases hj : 1 ≤ j ∧ j ≤ J
    · refine cvC_lim ν (M := M) (fun n y => ?_) (fun y => ?_) x
      · rw [rowC_of _ hj.1 hj.2]; exact hM _ _ _
      · simp only [rowC_of _ hj.1 hj.2]; exact h _ _
    · have e : (rowC j : TabC J →L[ℂ] (ℝ →ᵇ ℂ)) = 0 := by unfold rowC; exact dite_eq_right hj
      simp only [e, zero_apply]
      exact tendsto_const_nhds
  unfold KC
  simp only [ContinuousLinearMap.pi_apply, add_apply, FunLike.coe_add, Pi.add_apply]
  refine Tendsto.add (Tendsto.add ?_ ?_) ?_
  · split_ifs
    · exact (hr _ _).const_mul _
    · exact tendsto_const_nhds
  · split_ifs
    · exact hr _ _
    · exact tendsto_const_nhds
  · split_ifs
    · exact hr _ _
    · exact tendsto_const_nhds

end Limits

/-! ### The elimination for bounded functions -/

section Bounded
variable {α : ℝ} {J : ℕ}

/-- A function for each length of the table, zero at the length one, holomorphic and bounded by M in the closed strip of
half-width πc_i at the length D_i. -/
structure BStrips (α : ℝ) (J : ℕ) (G : ℕ → ℂ → ℂ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  one : ∀ y, G 1 y = 0
  diff : ∀ i, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im| ≤ π * (row α i).c → DifferentiableAt ℂ (G (dimD α i)) y
  bdd : ∀ i, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im| ≤ π * (row α i).c → ‖G (dimD α i) y‖ ≤ M

/-- e^{-δy²} G_D(y). -/
def gau (δ : ℝ) (G : ℕ → ℂ → ℂ) : ℕ → ℂ → ℂ := fun D y => Complex.exp (-(δ:ℂ) * y ^ 2) * G D y

theorem gau_norm (δ : ℝ) (y : ℂ) : ‖Complex.exp (-(δ:ℂ) * y ^ 2)‖ = Real.exp (-δ * (y.re ^ 2 - y.im ^ 2)) := by
  rw [Complex.norm_exp]
  congr 1
  simp [pow_two, Complex.mul_re]

theorem gau_lim (G : ℕ → ℂ → ℂ) (D : ℕ) (y : ℂ) :
    Tendsto (fun n : ℕ => gau (1 / ((n:ℝ) + 1)) G D y) atTop (𝓝 (G D y)) := by
  have h1 : Tendsto (fun n : ℕ => ((1 / ((n:ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Complex.ofReal_zero] at h
    exact h
  have h2 : ∀ c : ℂ, Tendsto (fun t : ℂ => Complex.exp (-t * y ^ 2) * c) (𝓝 0) (𝓝 c) := fun c => by
    have h3 : Continuous fun t : ℂ => Complex.exp (-t * y ^ 2) * c :=
      (Complex.continuous_exp.comp (continuous_neg.mul continuous_const)).mul continuous_const
    exact h3.tendsto' 0 c (by rw [neg_zero, zero_mul, Complex.exp_zero, one_mul])
  exact (h2 (G D y)).comp h1

namespace BStrips
variable {G : ℕ → ℂ → ℂ} {M : ℝ} (S : BStrips α J G M) (hL : IsLen α J)
include S

theorem at_fit {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im| ≤ π * b) :
    DifferentiableAt ℂ (G D) y ∧ ‖G D y‖ ≤ M := by
  rcases hF with rfl | ⟨i, h1, h2, rfl, -, h3⟩
  · rw [show G 1 = fun _ => 0 from funext S.one]
    exact ⟨differentiableAt_const _, by rw [norm_zero]; exact S.nonneg⟩
  · have h4 := hy.trans (mul_le_mul_of_nonneg_left h3 Real.pi_pos.le)
    exact ⟨S.diff i h1 h2 y h4, S.bdd i h1 h2 y h4⟩

theorem line {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {β : ℝ} (hβ : |β| ≤ π * b) :
    Continuous fun x : ℝ => G D (x + β * Complex.I) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have h1 : DifferentiableAt ℂ (G D) (x + β * Complex.I) := (S.at_fit hF (by simpa using hβ)).1
  exact ContinuousAt.comp (f := fun x : ℝ => (x:ℂ) + β * Complex.I) h1.continuousAt (by fun_prop)

theorem line0 {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) (hb : 0 ≤ b) : Continuous fun x : ℝ => G D x := by
  have := S.line hF (β := 0) (by rw [abs_zero]; exact mul_nonneg Real.pi_pos.le hb)
  simpa using this

include hL

theorem cont_W {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : Continuous (WG α G j) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hI := h.inv j hJ
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have s : ∀ (x β : ℝ), (x:ℂ) - β * Complex.I = x + (-β : ℝ) * Complex.I := fun x β => by push_cast; ring
  have e : WG α G j = fun x : ℝ => G (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I) +
      G (dimD α j) (x + (-(π * (row α j).c) : ℝ) * Complex.I) - (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) +
        G (row α j).v (x + (-(π * (row α j).d) : ℝ) * Complex.I)) := by
    funext x; unfold WG; rw [s, s]
  rw [e]
  exact ((S.line (Fit.dim hj hJ) (abs_of_nonneg c0).le).add
    (S.line (Fit.dim hj hJ) (by rw [abs_neg]; exact (abs_of_nonneg c0).le))).sub
      ((S.line (Fit.v h hj hJ) (abs_of_nonneg d0).le).add
        (S.line (Fit.v h hj hJ) (by rw [abs_neg]; exact (abs_of_nonneg d0).le)))

theorem cont_V {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : Continuous (VG α J G j) := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hI := h.inv j hJ
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have s : ∀ (x β : ℝ), (x:ℂ) - β * Complex.I = x + (-β : ℝ) * Complex.I := fun x β => by push_cast; ring
  have cu := S.line0 (Fit.u h hj hJ) le_rfl
  by_cases h3 : j < J
  · have e : VG α J G j = fun x : ℝ => G (row α j).u x + G (dimD α j + (row α j).v) x -
        (G (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I) +
          G (row α j).v (x + (-(π * (row α j).d) : ℝ) * Complex.I)) := by
      funext x; unfold VG; rw [ite_eq_left h3, s]
    rw [e]
    exact (cu.add (S.line0 (Fit.next h hj h3) le_rfl)).sub ((S.line (Fit.v h hj hJ) (abs_of_nonneg d0).le).add
      (S.line (Fit.v h hj hJ) (by rw [abs_neg]; exact (abs_of_nonneg d0).le)))
  · have e : VG α J G j = fun x : ℝ => G (row α j).u x - G (row α j).v x := by
      funext x; unfold VG; rw [ite_eq_right h3]
    rw [e]
    exact cu.sub (S.line0 (Fit.v h hj hJ) hI.d_nonneg)

theorem W_le {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) : ‖WG α G j x‖ ≤ 4 * M := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hI := h.inv j hJ
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have im : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have a1 := (S.at_fit (Fit.dim hj hJ) (ip _ c0)).2
  have a2 := (S.at_fit (Fit.dim hj hJ) (im _ c0)).2
  have b1 := (S.at_fit (Fit.v h hj hJ) (ip _ d0)).2
  have b2 := (S.at_fit (Fit.v h hj hJ) (im _ d0)).2
  unfold WG
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
  linarith

theorem V_le {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) (x : ℝ) : ‖VG α J G j x‖ ≤ 4 * M := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have hI := h.inv j hJ
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have ip : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) + β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have im : ∀ β : ℝ, 0 ≤ β → |((x:ℂ) - β * Complex.I).im| ≤ β := fun β hβ => by simp [abs_of_nonneg hβ]
  have i0 : ∀ {b : ℝ}, 0 ≤ b → |((x:ℂ)).im| ≤ π * b := fun hb => by
    rw [Complex.ofReal_im, abs_zero]; exact mul_nonneg Real.pi_pos.le hb
  have b1 := (S.at_fit (Fit.v h hj hJ) (ip _ d0)).2
  have b2 := (S.at_fit (Fit.v h hj hJ) (im _ d0)).2
  have b0 := (S.at_fit (Fit.v h hj hJ) (i0 hI.d_nonneg)).2
  have u0 := (S.at_fit (Fit.u h hj hJ) (i0 le_rfl)).2
  have hM := S.nonneg
  unfold VG
  split_ifs with h3
  · have n0 := (S.at_fit (Fit.next h hj h3) (i0 le_rfl)).2
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) (norm_add_le _ _)).trans ?_)
    linarith
  · refine (norm_sub_le _ _).trans ?_
    linarith

omit hL in
theorem gau_strips (h : Adm α J) {δ : ℝ} (hδ : 0 < δ) : Strips α J (gau δ G) := by
  refine ⟨fun y => by unfold gau; rw [S.one, mul_zero], fun i h1 h2 => ⟨fun y hy => ?_, ?_⟩⟩
  · exact (show DifferentiableAt ℂ (fun y : ℂ => Complex.exp (-(δ:ℂ) * y ^ 2)) y by fun_prop).mul (S.diff i h1 h2 y hy)
  · refine ⟨Real.exp (δ * π ^ 2) * Real.exp (1 / (16 * δ)) * M, fun y hy => ?_⟩
    have hc : (row α i).c ≤ 1 := by
      have := (width h h1 h2).2.2
      have := (h.inv i h2).d_nonneg
      simp only [Step.d] at this
      linarith [(h.inv i h2).c_pos]
    have hy2 : y.im ^ 2 ≤ π ^ 2 := sq_le_sq' (by
      have := neg_abs_le y.im; nlinarith [Real.pi_pos]) (by have := le_abs_self y.im; nlinarith [Real.pi_pos])
    have k1 : Real.exp (-δ * (y.re ^ 2 - y.im ^ 2)) ≤
        Real.exp (δ * π ^ 2) * Real.exp (1 / (16 * δ)) * (Real.cosh (1/2 * y.re))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ (Real.cosh_pos _)]
      have k2 : Real.cosh (1/2 * y.re) ≤ Real.exp (1/2 * |y.re|) := by
        rw [← Real.cosh_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2), Real.cosh_eq]
        have := Real.exp_le_exp.2 (show -(1/2 * |y.re|) ≤ 1/2 * |y.re| by linarith [abs_nonneg y.re])
        linarith
      refine (mul_le_mul_of_nonneg_left k2 (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have k3 : 1/2 * |y.re| ≤ δ * y.re ^ 2 + 1 / (16 * δ) := by
        have k4 : 0 ≤ δ * (|y.re| - 1 / (4 * δ)) ^ 2 := by positivity
        have k5 : δ * (|y.re| - 1 / (4 * δ)) ^ 2 = δ * y.re ^ 2 + 1 / (16 * δ) - 1/2 * |y.re| := by
          rw [sub_sq, sq_abs]; field_simp; ring
        linarith
      nlinarith
    calc ‖gau δ G (dimD α i) y‖ = Real.exp (-δ * (y.re ^ 2 - y.im ^ 2)) * ‖G (dimD α i) y‖ := by
          unfold gau; rw [norm_mul, gau_norm]
      _ ≤ Real.exp (δ * π ^ 2) * Real.exp (1 / (16 * δ)) * (Real.cosh (1/2 * y.re))⁻¹ * M :=
          mul_le_mul k1 (S.bdd i h1 h2 y hy) (norm_nonneg _) (by positivity)
      _ = _ := by ring

omit hL in
theorem gau_bstrips (h : Adm α J) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) : BStrips α J (gau δ G) (Real.exp (π ^ 2) * M) := by
  have hS := S.gau_strips h hδ
  refine ⟨mul_nonneg (Real.exp_pos _).le S.nonneg, hS.one, fun i h1 h2 => (hS.dec i h1 h2).diff, fun i h1 h2 y hy => ?_⟩
  have hc : (row α i).c ≤ 1 := by
    have := (width h h1 h2).2.2
    have := (h.inv i h2).d_nonneg
    simp only [Step.d] at this
    linarith [(h.inv i h2).c_pos]
  have hy2 : y.im ^ 2 ≤ π ^ 2 := sq_le_sq' (by
    have := neg_abs_le y.im; nlinarith [Real.pi_pos]) (by have := le_abs_self y.im; nlinarith [Real.pi_pos])
  unfold gau
  rw [norm_mul, gau_norm]
  refine mul_le_mul (Real.exp_le_exp.2 ?_) (S.bdd i h1 h2 y hy) (norm_nonneg _) (Real.exp_pos _).le
  nlinarith [sq_nonneg y.re, sq_nonneg y.im, mul_nonneg hδ.le (sq_nonneg y.re),
    mul_le_mul hδ1 hy2 (sq_nonneg y.im) zero_le_one]

/-- The functions of the rows as bounded continuous functions. -/
theorem tab_apply (i : Fin J) (x : ℝ) : (toB (WG α G (i+1)) : ℝ →ᵇ ℂ) x = WG α G (i+1) x :=
  toB_apply (S.cont_W hL (by omega) i.2) (fun y => S.W_le hL (by omega) i.2 y) x

theorem tabV_apply (i : Fin J) (x : ℝ) : (toB (VG α J G (i+1)) : ℝ →ᵇ ℂ) x = VG α J G (i+1) x :=
  toB_apply (S.cont_V hL (by omega) i.2) (fun y => S.V_le hL (by omega) i.2 y) x

/-- **The elimination for bounded functions** (12_endpoints.tex:212-222, by (3.25) for bounded functions in
05_column.tex:175-184): 𝒦w = V for functions G_D that are holomorphic and bounded in the closed strips. -/
theorem elim (i : Fin J) (x : ℝ) : KC α J (fun i => toB (WG α G (i+1))) i x = VG α J G (i+1) x := by
  have h := hL.adm (hL.last J rfl).1 le_rfl
  have h1 : 1 ≤ (i:ℕ)+1 := by omega
  have hδ : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) ∧ 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
    have h0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have B := fun n : ℕ => S.gau_bstrips h (hδ n).1 (hδ n).2
  have e : ∀ n : ℕ, KC α J (fun i => toB (WG α (gau (1 / ((n:ℝ) + 1)) G) (i+1))) i x =
      VG α J (gau (1 / ((n:ℝ) + 1)) G) (i+1) x := fun n => by
    rw [KC_apply hL _ i (f := WG α (gau (1 / ((n:ℝ) + 1)) G)) fun l y => (B n).tab_apply hL l y]
    exact (S.gau_strips h (hδ n).1).elim hL h1 i.2 x
  have hW : ∀ (j : ℕ) (y : ℝ), Tendsto (fun n : ℕ => WG α (gau (1 / ((n:ℝ) + 1)) G) j y) atTop (𝓝 (WG α G j y)) := fun j y =>
    ((gau_lim G _ _).add (gau_lim G _ _)).sub ((gau_lim G _ _).add (gau_lim G _ _))
  have hV : Tendsto (fun n : ℕ => VG α J (gau (1 / ((n:ℝ) + 1)) G) (i+1) x) atTop (𝓝 (VG α J G (i+1) x)) := by
    unfold VG
    split_ifs
    · exact ((gau_lim G _ _).add (gau_lim G _ _)).sub ((gau_lim G _ _).add (gau_lim G _ _))
    · exact (gau_lim G _ _).sub (gau_lim G _ _)
  have hK := KC_lim (α := α) (F := fun (n : ℕ) (i : Fin J) => (toB (WG α (gau (1 / ((n:ℝ) + 1)) G) (i+1)) : ℝ →ᵇ ℂ))
    (f := fun i => toB (WG α G (i+1))) (M := 4 * (Real.exp (π ^ 2) * M))
    (fun n i y => by rw [(B n).tab_apply hL]; exact (B n).W_le hL (by omega) i.2 y)
    (fun i y => by simp only [(B _).tab_apply hL, S.tab_apply hL]; exact hW _ _) i x
  simp only [e] at hK
  exact tendsto_nhds_unique hK hV

/-- The first row: G_2 = s_α * w_1. -/
theorem first (x : ℝ) : ∫ y : ℝ, (sP α (x - y) : ℂ) * WG α G 1 y = G 2 x := by
  have hα := hL.pos
  have h1 := (hL.last J rfl).1
  have e : ∀ y : ℝ, WG α G 1 y = G 2 (y + (π*α:ℝ) * Complex.I) + G 2 (y - (π*α:ℝ) * Complex.I) := fun y => by
    unfold WG
    rw [show (row α 1).v = 1 from rfl, S.one, S.one, add_zero, sub_zero]; rfl
  simp only [e, sP_eq hα]
  exact strip_shift (M := M) (mul_pos Real.pi_pos hα) (fun w hw => (S.diff 1 le_rfl h1 w hw).continuousAt.continuousWithinAt)
    (fun w hw => (S.diff 1 le_rfl h1 w (le_of_lt hw)).differentiableWithinAt) (fun w hw => S.bdd 1 le_rfl h1 w hw) x

end BStrips

end Bounded

/-! ### The strips for δ_* log 𝒯_D -/

section Data
variable {n : ℕ} {α : ℝ} {J p : ℕ} {z x₀ : ℝ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ}

/-- A quotient of a function of order at most e^{a|Re y|/2} by a function of exactly this order is bounded on closed sets of
bounded height on which it is continuous. -/
theorem bdd_quot {f g : ℂ → ℂ} {a C : ℝ} (hf : ∀ y, ‖f y‖ ≤ C * wt a y) (hg : Low a g) {A : Set ℂ} (hA : IsClosed A) {Y : ℝ}
    (hY : ∀ y ∈ A, |y.im| ≤ Y) (hc : ContinuousOn (fun y => f y / g y) A) : ∃ M, 0 ≤ M ∧ ∀ y ∈ A, ‖f y / g y‖ ≤ M := by
  obtain ⟨c, hc0, X, hX⟩ := hg
  have hK : IsCompact (A ∩ {y : ℂ | |y.re| ≤ X}) := by
    refine Metric.isCompact_of_isClosed_isBounded (hA.inter (isClosed_le (by fun_prop) continuous_const)) ?_
    refine (Metric.isBounded_closedBall (x := (0:ℂ)) (r := X + Y)).subset fun y hy => ?_
    rw [mem_closedBall_zero_iff]
    exact (Complex.norm_le_abs_re_add_abs_im y).trans (add_le_add hy.2 (hY y hy.1))
  obtain ⟨M1, h1⟩ := hK.exists_bound_of_continuousOn (hc.mono inter_subset_left)
  refine ⟨max |M1| (|C| / c), le_max_of_le_left (abs_nonneg _), fun y hy => ?_⟩
  rcases le_total |y.re| X with h2 | h2
  · exact (h1 y ⟨hy, h2⟩).trans ((le_abs_self _).trans (le_max_left _ _))
  · refine le_max_of_le_right ?_
    have w := wt_pos a y
    have h3 := hX y h2
    have h4 : ‖f y‖ ≤ |C| * wt a y := (hf y).trans (mul_le_mul_of_nonneg_right (le_abs_self C) w.le)
    rw [norm_div, div_le_div_iff₀ (lt_of_lt_of_le (mul_pos hc0 w) h3) hc0]
    calc ‖f y‖ * c ≤ |C| * wt a y * c := mul_le_mul_of_nonneg_right h4 hc0.le
      _ = |C| * (c * wt a y) := by ring
      _ ≤ |C| * ‖g y‖ := mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

/-- No factor φ(w - y - (D-2j)η) of the extra site vanishes in the closed strip of half-width πc_i about φ_{D_i}: the edges
φ_D + (D-2j)a with 0 < j < D have distance at least π(d+2c) > πc from π modulo 2π (12_endpoints.tex:212-213). -/
theorem exD_ne (h : Adm α J) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ J) (x₀ : ℝ) {y : ℂ} (hy : |y.im - phD α i| ≤ π * (row α i).c) :
    exD α x₀ (dimD α i) y ≠ 0 := by
  unfold exD
  refine Finset.prod_ne_zero_iff.2 fun j hj h0 => ?_
  have hj' := Finset.mem_Icc.1 hj
  obtain ⟨m, -, h3⟩ := phiH_zero h0
  have h4 := (edge_dist h h1 h2).2.2.1 j (by omega) (show j < (row α i).u + (row α i).v by
    have : dimD α i = (row α i).u + (row α i).v := rfl
    omega)
  have h5 : dpi (edgeD α i j) ≤ |edgeD α i j - π - 2 * π * ((-m : ℤ) : ℝ)| :=
    ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact abs_nonneg _⟩ (-m)
  have h6 : edgeD α i j - π - 2 * π * ((-m : ℤ) : ℝ) = -(y.im - phD α i) := by
    have e : (x₀ + π * Complex.I - y - ((dimD α i : ℂ) - 2 * (j:ℂ)) * etaP α).im =
        π - y.im - ((dimD α i : ℝ) - 2 * j) * (π * α) := by
      have : ((dimD α i : ℂ) - 2 * (j:ℂ)) * etaP α = ((((dimD α i : ℝ) - 2 * j) * (π * α) : ℝ) : ℂ) * Complex.I := by
        unfold etaP; push_cast; ring
      rw [this]; simp
    rw [e] at h3
    unfold edgeD
    push_cast
    have hD : (dimD α i : ℝ) = (row α i).u + (row α i).v := by unfold dimD; push_cast; rfl
    rw [hD] at h3
    linear_combination -h3
  rw [h6, abs_neg] at h5
  have hI := h.inv i h2
  have h7 := h4.trans (h5.trans hy)
  have h8 : (row α i).d + 2 * (row α i).c ≤ (row α i).c := le_of_mul_le_mul_left h7 Real.pi_pos
  linarith [hI.c_pos, hI.d_nonneg]

theorem exD_diff (α x₀ : ℝ) (D : ℕ) : Differentiable ℂ (exD α x₀ D) := by
  unfold exD
  exact Differentiable.fun_finsetProd fun j _ => phiH_diff'.comp (((differentiable_const _).sub differentiable_id).sub_const _)

theorem exD_low (α x₀ : ℝ) (D : ℕ) : Low (D - 1 : ℕ) (exD α x₀ D) := by
  have h := Low.prod (Finset.Icc 1 (D-1)) fun (j : ℕ) _ =>
    phi_low (x₀ + π * Complex.I - ((D:ℂ) - 2 * (j:ℂ)) * etaP α)
  rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h
  have e : exD α x₀ D = fun y => ∏ j ∈ Finset.Icc 1 (D-1),
      Raw.phiH (x₀ + π * Complex.I - ((D:ℂ) - 2 * (j:ℂ)) * etaP α - y) := by
    funext y
    unfold exD
    exact Finset.prod_congr rfl fun j _ => by congr 1; ring
  rw [e]; exact h

theorem remS_two (α : ℝ) {D : ℕ} (hD : 2 ≤ D) (lam : Fin n → ℂ) (y : ℂ) :
    remS α (fun _ : Fin n => 1) (fun _ => 0) D lam y = 1 := by
  unfold remS
  refine Finset.prod_eq_one fun ν _ => ?_
  unfold Column.rem Column.two
  rw [(thermal_row α).1, show 2 - D = 0 by omega, Column.Qs_zero, Column.Qs_zero, mul_one]

theorem dimD_two {j : ℕ} (hj : 1 ≤ j) : 2 ≤ dimD α j := by
  have := v_pos α j; have := u_pos α j hj; unfold dimD; omega

/-- δ_* log 𝒯_D at the phase φ_D of the length D, as a function on the strip. -/
def GT (α : ℝ) (J : ℕ) (x₀ z : ℝ) (T : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) :
    ℕ → ℂ → ℂ := fun D y => gT α x₀ z T N lam D (y + phL α J D * Complex.I)

theorem gT_eq (D : ℕ) (lam : Fin n → ℂ) (y : ℂ) :
    gT α x₀ z T N lam D y = dNum N z lam D y / (exD α x₀ D y * T D lam y) := by
  unfold gT; rw [oddT_eq, div_div]

namespace TermData
variable (H : TermData α J p z x₀ n U T Tr N) {lam : Fin n → ℂ} (hl : lam ∈ U)
include H hl

/-- The variation of the numerator is a sum of exponentials of degree at most 2n + D - 1. -/
theorem dNum_sum {D : ℕ} (hD : 2 ≤ D) : ∃ c : ℤ → ℂ, ∀ y, dNum N z lam D y =
    ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), c m * Complex.exp (m * y / 2) := by
  have key : ∀ ζ, ζ = z ∨ ζ = -z → ∃ c : ℤ → ℂ, ∀ y, deriv (fun ε => N D lam ε ζ y) 0 =
      ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), c m * Complex.exp (m * y / 2) := by
    intro ζ hζ
    obtain ⟨C, h1, h2⟩ := H.degree lam hl ζ hζ D hD
    refine ⟨fun m => deriv (C m) 0, fun y => ?_⟩
    have h3 : (fun ε => N D lam ε ζ y) =ᶠ[𝓝 0] fun ε =>
        ∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), C m ε * Complex.exp (m * y / 2) := h2.mono fun ε h => h y
    rw [h3.deriv_eq]
    exact (HasDerivAt.fun_sum fun m _ => ((h1 m).hasDerivAt.mul_const (Complex.exp (m * y / 2)))).deriv
  obtain ⟨c, h1⟩ := key z (Or.inl rfl)
  obtain ⟨c', h2⟩ := key (-z) (Or.inr rfl)
  refine ⟨fun m => c m - c' m, fun y => ?_⟩
  unfold dNum
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

theorem dNum_diff {D : ℕ} (hD : 2 ≤ D) : Differentiable ℂ (dNum N z lam D) := by
  obtain ⟨c, h⟩ := H.dNum_sum hl hD
  rw [funext h]
  refine Differentiable.fun_sum fun m _ => (Differentiable.cexp ?_).const_mul _
  exact (differentiable_id.const_mul _).div_const _

theorem dNum_le {D : ℕ} (hD : 2 ≤ D) : ∃ C, ∀ y, ‖dNum N z lam D y‖ ≤ C * wt (2 * n + D - 1 : ℕ) y := by
  obtain ⟨c, h⟩ := H.dNum_sum hl hD
  refine ⟨∑ m ∈ Finset.Icc (-(2 * n + D - 1 : ℕ) : ℤ) (2 * n + D - 1 : ℕ), ‖c m‖, fun y => ?_⟩
  rw [h, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left (exp_half_le ?_ y) (norm_nonneg _)
  have h1 := Finset.mem_Icc.1 hm
  rw [abs_le]
  constructor
  · exact_mod_cast h1.1
  · exact_mod_cast h1.2

theorem T_Tr {D : ℕ} (hD : 2 ≤ D) (y : ℂ) : T D lam y = Tr D lam y := by
  rw [H.base.reduced lam hl D (by omega), remS_two α hD, mul_one]

variable (hC : Complete α J) (hG : Good α J (fun _ : Fin n => 1) Tr lam)
include hC hG

/-- **The variations are holomorphic and bounded in the closed strips** (12_endpoints.tex:212-216). -/
theorem strips : ∃ M, BStrips α J (GT α J x₀ z T N lam) M := by
  have h := hC.toAdm
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, h.one_le⟩
  have ne : ∀ i, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c →
      exD α x₀ (dimD α i) y * T (dimD α i) lam y ≠ 0 := fun i h1 h2 y hy => by
    rw [H.T_Tr hl (dimD_two h1)]
    exact mul_ne_zero (exD_ne h h1 h2 x₀ hy) (H.base.strip_exp h hk hl hG (Fit.dim h1 h2) hy).2.1
  have df : ∀ i, 1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c →
      DifferentiableAt ℂ (gT α x₀ z T N lam (dimD α i)) y := fun i h1 h2 y hy => by
    rw [funext (gT_eq (dimD α i) lam)]
    exact ((H.dNum_diff hl (dimD_two h1)) y).div (((exD_diff α x₀ _) y).mul ((H.base.T_diff hl (by
      have := dimD_two (α := α) h1; omega)) y)) (ne i h1 h2 y hy)
  have bd : ∀ i, ∃ M, 0 ≤ M ∧ (1 ≤ i → i ≤ J → ∀ y : ℂ, |y.im - phD α i| ≤ π * (row α i).c →
      ‖gT α x₀ z T N lam (dimD α i) y‖ ≤ M) := by
    intro i
    by_cases hi : 1 ≤ i ∧ i ≤ J
    · obtain ⟨h1, h2⟩ := hi
      have hD := dimD_two (α := α) h1
      obtain ⟨C, hb⟩ := H.dNum_le hl hD
      have hw := (exD_low α x₀ (dimD α i)).mul (H.base.T_low hl (D := dimD α i) (by omega))
      have e1 : (((dimD α i - 1 : ℕ) : ℝ) + ((2 * downS α (fun _ : Fin n => 1) : ℕ) : ℝ)) = ((2 * n + dimD α i - 1 : ℕ) : ℝ) := by
        have e2 : downS α (fun _ : Fin n => 1) = n := by
          change ∑ _ν : Fin n, (dimD α 1 - 1) = n
          rw [(thermal_row α).1]; simp
        rw [e2, ← Nat.cast_add]
        congr 1; omega
      rw [e1] at hw
      obtain ⟨M, hM, hb2⟩ := bdd_quot hb hw (A := {y : ℂ | |y.im - phD α i| ≤ π * (row α i).c})
        (isClosed_le (by fun_prop) continuous_const) (Y := |phD α i| + π * (row α i).c) (fun y hy => by
          have h3 : |y.im - phD α i| ≤ π * (row α i).c := hy
          have h4 := abs_add_le (phD α i) (y.im - phD α i)
          rw [add_sub_cancel] at h4
          linarith) (fun y hy => by
            have h5 := (df i h1 h2 y hy).continuousAt
            rw [funext (gT_eq (dimD α i) lam)] at h5
            exact h5.continuousWithinAt)
      exact ⟨M, hM, fun _ _ y hy => by rw [gT_eq]; exact hb2 y hy⟩
    · exact ⟨0, le_rfl, fun h1 h2 => absurd ⟨h1, h2⟩ hi⟩
  choose M hM hb using bd
  have sh : ∀ i, ∀ y : ℂ, |y.im| ≤ π * (row α i).c → |(y + phD α i * Complex.I).im - phD α i| ≤ π * (row α i).c :=
    fun i y hy => by simpa using hy
  refine ⟨∑ i ∈ Finset.Icc 1 J, M i, Finset.sum_nonneg fun i _ => hM i, fun y => H.g_one hl _, fun i h1 h2 y hy => ?_,
    fun i h1 h2 y hy => ?_⟩
  · unfold GT
    rw [phL_dim h1 h2]
    exact DifferentiableAt.comp (g := gT α x₀ z T N lam (dimD α i)) (f := fun y => y + phD α i * Complex.I) y
      (df i h1 h2 _ (sh i y hy)) (by fun_prop)
  · unfold GT
    rw [phL_dim h1 h2]
    exact (hb i h1 h2 _ (sh i y hy)).trans (Finset.single_le_sum (fun i _ => hM i) (Finset.mem_Icc.2 ⟨h1, h2⟩))

end TermData
end Data

/-! ### The equations of the rows on the whole line -/

section Rows
variable {n : ℕ} {α : ℝ} {J p : ℕ} {z x₀ : ℝ} {U : Set (Fin n → ℂ)} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}
  {N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ}

/-- q_j = ∂h_j/∂l_j of (4.23) as a function of q = e^{l_j}: q/(1 + q) in ordinary rows and
(2 cosh(γ) q + 2q²)/(1 + 2 cosh(γ) q + q²) in the terminal row. -/
def qfP (α z : ℝ) (j : ℕ) (q : ℂ) : ℂ :=
  (if (row α j).d = 0 then 2 * (Real.cosh ((row α j).gam z) : ℂ) * q + 2 * q ^ 2 else q) / ehP α z j q

/-- B_* of 12_endpoints.tex:223-224 as a function of q = e^{l_{J_*}}. -/
def BsP (α : ℝ) (J : ℕ) (z x₀ : ℝ) (q : ℂ) (x : ℝ) : ℂ :=
  -(2 * (Real.sinh ((row α J).gam z) : ℂ) * q) / ehP α z J q *
    ((per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2) : ℝ) : ℂ)

/-- On real functions `BsP` is the function B_* of the terminal response. -/
theorem BsP_real (hC : Complete α J) (b z x₀ x : ℝ) :
    BsP α J z x₀ (Real.exp (lE α b z J x) : ℝ) x = (Bst α J b z x₀ x : ℝ) := by
  unfold BsP Bst ehP
  rw [ite_eq_left hC.d_last, two_mul (lE α b z J x), Real.exp_add]
  push_cast
  ring

/-- On real functions `qfP` is the function q_j of (4.23). -/
theorem qfP_real (α z : ℝ) (j : ℕ) (t : ℝ) : qfP α z j (Real.exp t : ℝ) = (qP α z j t : ℝ) := by
  unfold qfP
  rw [ehP_exp]
  unfold qP hP
  split_ifs
  · rw [Real.exp_log (by positivity)]
    unfold thp thm
    have e : 1 - (1 + Real.exp (t - (row α j).gam z))⁻¹ + (1 + Real.exp (-t - (row α j).gam z))⁻¹ =
        (2 * Real.cosh ((row α j).gam z) * Real.exp t + 2 * Real.exp t ^ 2) /
          (1 + 2 * Real.cosh ((row α j).gam z) * Real.exp t + Real.exp (2 * t)) := by
      rw [two_mul t, Real.exp_add, sub_eq_add_neg t, sub_eq_add_neg (-t), Real.exp_add, Real.exp_add, Real.exp_neg t,
        Real.exp_neg, Real.cosh_eq, Real.exp_neg]
      have h1 := Real.exp_pos t
      have h2 := Real.exp_pos ((row α j).gam z)
      generalize Real.exp t = a at *
      generalize Real.exp ((row α j).gam z) = g at *
      field_simp
      ring
    rw [e]; push_cast; ring
  · rw [Real.exp_log (by positivity)]; push_cast; ring

theorem fit_pos {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) : 1 ≤ D := by
  rcases hF with rfl | ⟨i, -, -, rfl, -⟩
  · exact le_rfl
  · exact (v_pos α i).trans (Nat.le_add_left _ _)

theorem im_p (x φ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : |((x:ℂ) + β * Complex.I + φ * Complex.I).im - φ| ≤ β := by
  simp [abs_of_nonneg hβ]
theorem im_m (x φ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : |((x:ℂ) - β * Complex.I + φ * Complex.I).im - φ| ≤ β := by
  simp [abs_of_nonneg hβ]
theorem im_0 (x φ : ℝ) {β : ℝ} (hβ : 0 ≤ β) : |((x:ℂ) + φ * Complex.I).im - φ| ≤ β := by simp [hβ]
theorem re_p (x φ β : ℝ) : ((x:ℂ) + β * Complex.I + φ * Complex.I).re = x := by simp
theorem re_m (x φ β : ℝ) : ((x:ℂ) - β * Complex.I + φ * Complex.I).re = x := by simp
theorem re_0 (x φ : ℝ) : ((x:ℂ) + φ * Complex.I).re = x := by simp

theorem GT_fit (H : TermData α J p z x₀ n U T Tr N) {lam : Fin n → ℂ} (hl : lam ∈ U) {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b)
    (y : ℂ) : GT α J x₀ z T N lam D y = gT α x₀ z T N lam D (y + φ * Complex.I) := by
  unfold GT
  rcases hF with rfl | ⟨i, h2, h3, rfl, rfl, -⟩
  · rw [H.g_one hl, H.g_one hl]
  · rw [phL_dim h2 h3]

/-- The logarithmic derivative of 𝒯_D(λ; y; ε, ζ) at ε = 0. -/
def LT (α x₀ : ℝ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) (ζ : ℝ) (D : ℕ) (y : ℂ) : ℂ :=
  logDeriv (fun ε => calT α x₀ N D lam ζ ε y) 0

/-- δ_* log 𝒯_D(λ; y) is the difference of the logarithmic derivatives at ε = 0 at the fields z and -z. -/
theorem gT_logDeriv (H : TermData α J p z x₀ n U T Tr N) {lam : Fin n → ℂ} (hl : lam ∈ U) {D : ℕ} (hD : 1 ≤ D) {y : ℂ}
    (hy : offW α x₀ y) : gT α x₀ z T N lam D y = LT α x₀ N lam z D y - LT α x₀ N lam (-z) D y := by
  have h1 := (H.branchP hl).zero D hD y hy
  have h2 := (H.branchQ hl).zero D hD y hy
  unfold LT
  rw [logDeriv_apply, logDeriv_apply, h1, h2, ← sub_div]
  rfl

namespace TermData
variable (H : TermData α J p z x₀ n U T Tr N) {lam : Fin n → ℂ} (hl : lam ∈ U) (hC : Complete α J)
  (hG : Good α J (fun _ : Fin n => 1) Tr lam)
include H hl hC hG

/-- At points with a generic real part the transfer eigenvalues of the lengths of the table do not vanish. -/
theorem T_fit {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im - φ| ≤ π * b) {x : ℝ} (hx : Gen x₀ lam x)
    (hr : y.re = x) : T D lam y ≠ 0 := by
  have hF' := hF
  rcases hF with rfl | ⟨i, h1, h2, rfl, rfl, h3⟩
  · exact H.T1_ne hl hx hr
  · rw [H.T_Tr hl (dimD_two h1)]
    exact (H.base.strip_exp hC.toAdm (fun _ => ⟨le_rfl, hC.one_le⟩) hl hG hF' hy).2.1

omit hC hG in
/-- An ordinary row at a point with a generic real part, in terms of e^{l_j}. -/
theorem row_gen (h : Adm α J) {j : ℕ} (hj : 1 ≤ j) (h3 : j < J) {x : ℝ} (hx : Gen x₀ lam x)
    (hd : (row α j).d ≠ 0) {q : ℂ} (hq : quoL α J p (fun _ : Fin n => 1) T j lam x = q) (nq : ehP α z j q ≠ 0)
    (ht : ∀ (D : ℕ) (φ b : ℝ), Fit α J D φ b → ∀ y : ℂ, |y.im - φ| ≤ π * b → y.re = x → T D lam y ≠ 0) :
    WG α (GT α J x₀ z T N lam) j x = qfP α z j q * VG α J (GT α J x₀ z T N lam) j x := by
  have hI := h.inv j h3.le
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have r := H.row_ord (z := z) hl hx hj
    (ht _ _ _ (Fit.dim hj h3.le) _ (by simp [abs_of_nonneg c0]) (by simp))
    (ht _ _ _ (Fit.dim hj h3.le) _ (by simp [abs_of_nonneg c0]) (by simp))
    (ht _ _ _ (Fit.v h hj h3.le) _ (by simp [abs_of_nonneg d0]) (by simp))
    (ht _ _ _ (Fit.v h hj h3.le) _ (by simp [abs_of_nonneg d0]) (by simp))
    (ht _ _ _ (Fit.u h hj h3.le) _ (by simp) (by simp))
    (ht _ _ _ (Fit.next h hj h3) _ (by simp) (by simp))
  unfold quoL at hq
  rw [ite_eq_left h3] at hq
  rw [hq] at r
  unfold ehP at nq
  rw [ite_eq_right hd] at nq
  unfold WG VG qfP ehP
  rw [ite_eq_left h3, ite_eq_right hd, ite_eq_right hd]
  simp only [GT_fit H hl (Fit.dim hj h3.le), GT_fit H hl (Fit.v h hj h3.le), GT_fit H hl (Fit.u h hj h3.le),
    GT_fit H hl (Fit.next h hj h3)]
  rw [div_mul_eq_mul_div, eq_div_iff nq]
  exact r

omit hG in
/-- The terminal row at a point with a generic real part, in terms of e^{l_{J_*}}. -/
theorem row_gen_last (hp : dimD α J * α = p) {x : ℝ} (hx : Gen x₀ lam x)
    {q : ℂ} (hq : quoL α J p (fun _ : Fin n => 1) T J lam x = q) (nq : ehP α z J q ≠ 0)
    (ht : ∀ (D : ℕ) (φ b : ℝ), Fit α J D φ b → ∀ y : ℂ, |y.im - φ| ≤ π * b → y.re = x → T D lam y ≠ 0) :
    WG α (GT α J x₀ z T N lam) J x = qfP α z J q * VG α J (GT α J x₀ z T N lam) J x + BsP α J z x₀ q x := by
  have h := hC.toAdm
  have hj := hC.one_le
  have hd := hC.d_last
  have hI := h.inv J le_rfl
  have c0 : 0 ≤ π * (row α J).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α J).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  unfold quoL at hq
  rw [ite_eq_right (lt_irrefl _)] at hq
  have r := H.row_last (z := z) hl hC hp hx
    (ht _ _ _ (Fit.dim hj le_rfl) _ (by simp [abs_of_nonneg c0]) (by simp))
    (ht _ _ _ (Fit.dim hj le_rfl) _ (by simp [abs_of_nonneg c0]) (by simp))
    (ht _ _ _ (Fit.v h hj le_rfl) _ (by simp [d0]) (by simp))
    (ht _ _ _ (Fit.u h hj le_rfl) _ (by simp) (by simp)) hq.symm
  unfold ehP at nq
  rw [ite_eq_left hd] at nq
  unfold WG VG qfP BsP ehP
  rw [ite_eq_right (lt_irrefl _), ite_eq_left hd, ite_eq_left hd]
  simp only [GT_fit H hl (Fit.dim hj le_rfl), GT_fit H hl (Fit.v h hj le_rfl), GT_fit H hl (Fit.u h hj le_rfl)]
  rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, add_zero, sub_zero]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff nq, Complex.ofReal_cosh, Complex.ofReal_sinh]
  change _ = _ + -(2 * Complex.sinh ((dimD α J * z / 2 : ℝ) : ℂ) * q) * _
  rw [mul_comm]
  refine Eq.trans ?_ (r.trans ?_)
  · rfl
  · change _ = (2 * Complex.cosh ((dimD α J * z / 2 : ℝ) : ℂ) * q + 2 * q ^ 2) * _ + _
    ring

/-- e^{l_j} is continuous on the line. -/
theorem elP_cont (hp : dimD α J * α = p) (E : ElimP α J p z (fun _ : Fin n => 1) (fun _ => 0) T Tr lam) {j : ℕ} (hj : 1 ≤ j)
    (hJ : j ≤ J) : Continuous fun x : ℝ => elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x := by
  have e : (fun x : ℝ => elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x) =
      fun x : ℝ => Complex.exp (dlP α J p z (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x + (lP0 α z j : ℝ)) := by
    funext x
    unfold dlP
    rw [sub_add_cancel, Complex.exp_log (row_ne H.base hC.isLen hp (fun _ => ⟨le_rfl, hC.one_le⟩) hl hG hj hJ x).1]
  rw [e]
  exact Complex.continuous_exp.comp ((E.cont j hj hJ).2.1.add continuous_const)

omit H hl hC hG in
theorem coef_cont {α z x₀ : ℝ} {J j : ℕ} {q : ℝ → ℂ} (cq : Continuous q) (nq : ∀ x, ehP α z j (q x) ≠ 0) :
    (Continuous fun x => qfP α z j (q x)) ∧ Continuous fun x => if j = J then BsP α J z x₀ (q x) x else 0 := by
  have cH : Continuous fun x => ehP α z j (q x) := (ehP_cont α z j).comp cq
  constructor
  · unfold qfP
    refine Continuous.div ?_ cH nq
    split_ifs
    · exact (continuous_const.mul cq).add (continuous_const.mul (cq.pow 2))
    · exact cq
  · by_cases hj : j = J
    · subst hj
      simp only [ite_true]
      unfold BsP
      exact (((continuous_const.mul cq).neg).div cH nq).mul
        (Complex.continuous_ofReal.comp (continuous_const.mul (tanh_cont.comp (by fun_prop))))
    · simp only [hj, ite_false]; exact continuous_const

/-- **The rows of the linear equation** (12_endpoints.tex:193-228) at every real x: δ_*h_j = q_j δ_*l_j for j < J_* and
δ_*h_{J_*} = q_{J_*} δ_*l_{J_*} + B_*, where q_j and B_* are the functions of e^{l_j} at the displacement λ. -/
theorem row_line (hp : dimD α J * α = p) (E : ElimP α J p z (fun _ : Fin n => 1) (fun _ => 0) T Tr lam) {j : ℕ} (hj : 1 ≤ j)
    (hJ : j ≤ J) (x : ℝ) : WG α (GT α J x₀ z T N lam) j x =
      qfP α z j (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x) * VG α J (GT α J x₀ z T N lam) j x +
        if j = J then BsP α J z x₀ (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x) x else 0 := by
  have hL := hC.isLen
  have h := hC.toAdm
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, h.one_le⟩
  have hI := h.inv j hJ
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  obtain ⟨M, S⟩ := H.strips hl hC hG
  have ne := fun x : ℝ => (row_ne H.base hL hp hk hl hG hj hJ x).2
  obtain ⟨cQ, cB⟩ := coef_cont (x₀ := x₀) (J := J) (H.elP_cont hl hC hG hp E hj hJ) ne
  refine congrFun (Continuous.ext_on (Gen.dense x₀ lam) (S.cont_W hL hj hJ) ((cQ.mul (S.cont_V hL hj hJ)).add cB) ?_) x
  intro x hx
  have ht : ∀ (D : ℕ) (φ b : ℝ), Fit α J D φ b → ∀ y : ℂ, |y.im - φ| ≤ π * b → y.re = x → T D lam y ≠ 0 :=
    fun D φ b hF y hy hr => H.T_fit hl hC hG hF hy hx hr
  have hq := (H.base.quot hL hk hp hl hj hJ (x := (x:ℂ)) (ht _ _ _ (Fit.v h hj hJ) _ (by simp [abs_of_nonneg d0]) (by simp))
    (ht _ _ _ (Fit.v h hj hJ) _ (by simp [abs_of_nonneg d0]) (by simp))).1
  change WG α (GT α J x₀ z T N lam) j x =
      qfP α z j (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x) * VG α J (GT α J x₀ z T N lam) j x +
        if j = J then BsP α J z x₀ (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr j lam x) x else 0
  rcases Nat.lt_or_eq_of_le hJ with h3 | h3
  · rw [ite_eq_right h3.ne, add_zero]
    exact H.row_gen hl h hj h3 hx (d_ne hL hj h3) hq (ne x) ht
  · subst h3
    rw [ite_eq_left rfl]
    exact H.row_gen_last hl hC hp hx hq (ne x) ht

end TermData

/-- The logarithmic derivative of f₁f₂/(f₃f₄). -/
theorem logDeriv_four {f₁ f₂ f₃ f₄ : ℂ → ℂ} {x : ℂ} (h₁ : f₁ x ≠ 0) (h₂ : f₂ x ≠ 0) (h₃ : f₃ x ≠ 0) (h₄ : f₄ x ≠ 0)
    (d₁ : DifferentiableAt ℂ f₁ x) (d₂ : DifferentiableAt ℂ f₂ x) (d₃ : DifferentiableAt ℂ f₃ x)
    (d₄ : DifferentiableAt ℂ f₄ x) : logDeriv (fun ε => f₁ ε * f₂ ε / (f₃ ε * f₄ ε)) x =
      logDeriv f₁ x + logDeriv f₂ x - (logDeriv f₃ x + logDeriv f₄ x) := by
  have e1 := logDeriv_div (f := f₁ * f₂) (g := f₃ * f₄) x (mul_ne_zero h₁ h₂) (mul_ne_zero h₃ h₄) (d₁.mul d₂) (d₃.mul d₄)
  rw [logDeriv_mul x h₁ h₂ d₁ d₂, logDeriv_mul x h₃ h₄ d₃ d₄] at e1
  exact e1

/-- **The linear equation for the variation at one displacement λ** (12_endpoints.tex:212-234), for bounded continuous functions
dl = δ_*l and dh = δ_*h of the rows and the rapidity. -/
structure Terminal (α : ℝ) (J p : ℕ) (z x₀ : ℝ) (Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ)
    (lam : Fin n → ℂ) (dl dh : TabC J) : Prop where
  /-- δ_*l_j is the difference at the fields z and -z of the ε-derivatives of log of the quotient for e^{l_j}. -/
  var_l : ∀ (i : Fin J) (x : ℝ), Gen x₀ lam x → dl i x =
    logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam z ε y) (i+1) lam x) 0 -
      logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam (-z) ε y) (i+1) lam x) 0
  /-- δ_*h_j is the difference at the fields z and -z of the ε-derivatives of log of the quotient for e^{h_j}. -/
  var_h : ∀ (i : Fin J) (x : ℝ), Gen x₀ lam x → dh i x =
    logDeriv (fun ε => quoH α (fun D lam y => calT α x₀ N D lam z ε y) (i+1) lam x) 0 -
      logDeriv (fun ε => quoH α (fun D lam y => calT α x₀ N D lam (-z) ε y) (i+1) lam x) 0
  /-- δ_*l = 𝒦 δ_*h. -/
  kernel : dl = KC α J dh
  /-- δ_*h = q δ_*l + e_{J_*} B_*. -/
  rows : ∀ (i : Fin J) (x : ℝ), dh i x =
    qfP α z (i+1) (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr (i+1) lam x) * dl i x +
      if (i:ℕ)+1 = J then BsP α J z x₀ (elP α J p (fun _ : Fin n => 1) (fun _ => 0) Tr (i+1) lam x) x else 0
  /-- δ_* log 𝒯_2(0) = (s_α * δ_*h_1)(0). -/
  value : dlogT α x₀ z N lam = ellC α J dh

/-- δ_*l_j, j = 1, …, J_*, as bounded continuous functions. -/
def dlS (α : ℝ) (J : ℕ) (x₀ z : ℝ) (T : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) :
    TabC J := fun i => toB (VG α J (GT α J x₀ z T N lam) (i+1))

/-- δ_*h_j, j = 1, …, J_*, as bounded continuous functions. -/
def dhS (α : ℝ) (J : ℕ) (x₀ z : ℝ) (T : ℕ → (Fin n → ℂ) → ℂ → ℂ) (N : ℕ → (Fin n → ℂ) → ℂ → ℝ → ℂ → ℂ) (lam : Fin n → ℂ) :
    TabC J := fun i => toB (WG α (GT α J x₀ z T N lam) (i+1))

namespace TermData
variable (H : TermData α J p z x₀ n U T Tr N)
include H

/-- The factors of the quotients at ε = 0: they do not vanish and are differentiable in ε. -/
theorem calT_fit {lam : Fin n → ℂ} (hl : lam ∈ U) (hC : Complete α J) (hG : Good α J (fun _ : Fin n => 1) Tr lam) {ζ : ℝ}
    (hζ : ζ = z ∨ ζ = -z) {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {y : ℂ} (hy : |y.im - φ| ≤ π * b) {x : ℝ}
    (hx : Gen x₀ lam x) (hr : y.re = x) :
    calT α x₀ N D lam ζ 0 y ≠ 0 ∧ DifferentiableAt ℂ (fun ε => calT α x₀ N D lam ζ ε y) 0 := by
  have hD : 1 ≤ D := fit_pos hF
  have hw : offW α x₀ y := offW.of_re (by rw [hr]; exact hx.1)
  refine ⟨?_, (H.branch hl hζ).diff D hD y hw⟩
  have h1 : calT α x₀ N D lam ζ 0 y = T D lam y := (H.branch hl hζ).zero D hD y hw
  rw [h1]
  exact H.T_fit hl hC hG hF hy hx hr

/-- δ_* log F_D at a point of the closed strip with a generic real part. -/
theorem GT_LT {lam : Fin n → ℂ} (hl : lam ∈ U) {D : ℕ} {φ b : ℝ} (hF : Fit α J D φ b) {x : ℝ} (hx : Gen x₀ lam x) {y : ℂ}
    (hr : y.re = x) : GT α J x₀ z T N lam D y =
      LT α x₀ N lam z D (y + φ * Complex.I) - LT α x₀ N lam (-z) D (y + φ * Complex.I) := by
  rw [GT_fit H hl hF, gT_logDeriv H hl (fit_pos hF)]
  refine offW.of_re ?_
  rw [show (y + φ * Complex.I).re = x by simpa using hr]
  exact hx.1

section OneField
variable {lam : Fin n → ℂ} (hl : lam ∈ U) (hC : Complete α J) (hG : Good α J (fun _ : Fin n => 1) Tr lam) {x : ℝ}
  (hx : Gen x₀ lam x) {j : ℕ} (hj : 1 ≤ j) {ζ : ℝ} (hζ : ζ = z ∨ ζ = -z)
include hl hC hG hx hj hζ

theorem log_quoH (hJ : j ≤ J) : logDeriv (fun ε => quoH α (fun D lam y => calT α x₀ N D lam ζ ε y) j lam x) 0 =
    LT α x₀ N lam ζ (dimD α j) (x + (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) +
      LT α x₀ N lam ζ (dimD α j) (x - (π * (row α j).c : ℝ) * Complex.I + phD α j * Complex.I) -
      (LT α x₀ N lam ζ (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        LT α x₀ N lam ζ (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) := by
  have h := hC.toAdm
  have hI := h.inv j hJ
  have c0 : 0 ≤ π * (row α j).c := mul_nonneg Real.pi_pos.le hI.c_pos.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have a1 := H.calT_fit hl hC hG hζ (Fit.dim hj hJ) (im_p x _ c0) hx (re_p x _ _)
  have a2 := H.calT_fit hl hC hG hζ (Fit.dim hj hJ) (im_m x _ c0) hx (re_m x _ _)
  have b1 := H.calT_fit hl hC hG hζ (Fit.v h hj hJ) (im_p x _ d0) hx (re_p x _ _)
  have b2 := H.calT_fit hl hC hG hζ (Fit.v h hj hJ) (im_m x _ d0) hx (re_m x _ _)
  exact logDeriv_four a1.1 a2.1 b1.1 b2.1 a1.2 a2.2 b1.2 b2.2

theorem log_quoL (hJ : j < J) :
    logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam ζ ε y) j lam x) 0 =
    LT α x₀ N lam ζ (row α j).u (x + phU α j * Complex.I) +
      LT α x₀ N lam ζ (dimD α j + (row α j).v) (x + (phD α j + phV α j - π : ℝ) * Complex.I) -
      (LT α x₀ N lam ζ (row α j).v (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) +
        LT α x₀ N lam ζ (row α j).v (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) := by
  have h := hC.toAdm
  have hI := h.inv j hJ.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have z0 : 0 ≤ π * (0:ℝ) := by rw [mul_zero]
  have c1 := H.calT_fit hl hC hG hζ (Fit.u h hj hJ.le) (im_0 x _ z0) hx (re_0 x _)
  have e1 := H.calT_fit hl hC hG hζ (Fit.next h hj hJ) (im_0 x _ z0) hx (re_0 x _)
  have b1 := H.calT_fit hl hC hG hζ (Fit.v h hj hJ.le) (im_p x _ d0) hx (re_p x _ _)
  have b2 := H.calT_fit hl hC hG hζ (Fit.v h hj hJ.le) (im_m x _ d0) hx (re_m x _ _)
  have e : (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam ζ ε y) j lam x) = fun ε =>
      calT α x₀ N (row α j).u lam ζ ε (x + phU α j * Complex.I) *
        calT α x₀ N (dimD α j + (row α j).v) lam ζ ε (x + (phD α j + phV α j - π : ℝ) * Complex.I) /
        (calT α x₀ N (row α j).v lam ζ ε (x + (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I) *
          calT α x₀ N (row α j).v lam ζ ε (x - (π * (row α j).d : ℝ) * Complex.I + phV α j * Complex.I)) := by
    funext ε; unfold quoL; rw [ite_eq_left hJ]
  rw [e]
  exact logDeriv_four c1.1 e1.1 b1.1 b2.1 c1.2 e1.2 b1.2 b2.2

theorem log_quoL_last (hJ : j = J) :
    logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam ζ ε y) j lam x) 0 =
    LT α x₀ N lam ζ (row α j).u (x + phU α j * Complex.I) - LT α x₀ N lam ζ (row α j).v (x + phV α j * Complex.I) := by
  have h := hC.toAdm
  have hI := h.inv j hJ.le
  have d0 : 0 ≤ π * (row α j).d := mul_nonneg Real.pi_pos.le hI.d_nonneg
  have z0 : 0 ≤ π * (0:ℝ) := by rw [mul_zero]
  have c1 := H.calT_fit hl hC hG hζ (Fit.u h hj hJ.le) (im_0 x _ z0) hx (re_0 x _)
  have b1 := H.calT_fit hl hC hG hζ (Fit.v h hj hJ.le) (im_0 x _ d0) hx (re_0 x _)
  have he : epsS α p (fun _ : Fin n => 1) ≠ 0 := fun h0 => by
    have h4 := epsS_sq' (α := α) (p := p) (k := fun _ : Fin n => 1)
    rw [h0] at h4; norm_num at h4
  have e : (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam ζ ε y) j lam x) = fun ε =>
      epsS α p (fun _ : Fin n => 1) * (calT α x₀ N (row α j).u lam ζ ε (x + phU α j * Complex.I) /
        calT α x₀ N (row α j).v lam ζ ε (x + phV α j * Complex.I)) := by
    funext ε; unfold quoL; rw [ite_eq_right (by omega)]
  rw [e, logDeriv_const_mul 0 _ he]
  exact logDeriv_div (f := fun ε => calT α x₀ N (row α j).u lam ζ ε (x + phU α j * Complex.I))
    (g := fun ε => calT α x₀ N (row α j).v lam ζ ε (x + phV α j * Complex.I)) 0 c1.1 b1.1 c1.2 b1.2

end OneField

/-- The variation of log of the quotient for e^{h_j}. -/
theorem var_quoH {lam : Fin n → ℂ} (hl : lam ∈ U) (hC : Complete α J) (hG : Good α J (fun _ : Fin n => 1) Tr lam) {x : ℝ}
    (hx : Gen x₀ lam x) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : WG α (GT α J x₀ z T N lam) j x =
      logDeriv (fun ε => quoH α (fun D lam y => calT α x₀ N D lam z ε y) j lam x) 0 -
        logDeriv (fun ε => quoH α (fun D lam y => calT α x₀ N D lam (-z) ε y) j lam x) 0 := by
  have h := hC.toAdm
  have rp : ∀ β : ℝ, ((x:ℂ) + β * Complex.I).re = x := fun β => by simp
  have rm : ∀ β : ℝ, ((x:ℂ) - β * Complex.I).re = x := fun β => by simp
  rw [H.log_quoH hl hC hG hx hj (Or.inl rfl) hJ, H.log_quoH hl hC hG hx hj (Or.inr rfl) hJ]
  unfold WG
  rw [H.GT_LT hl (Fit.dim hj hJ) hx (rp _), H.GT_LT hl (Fit.dim hj hJ) hx (rm _), H.GT_LT hl (Fit.v h hj hJ) hx (rp _),
    H.GT_LT hl (Fit.v h hj hJ) hx (rm _)]
  ring

/-- The variation of log of the quotient for e^{l_j}. -/
theorem var_quoL {lam : Fin n → ℂ} (hl : lam ∈ U) (hC : Complete α J) (hG : Good α J (fun _ : Fin n => 1) Tr lam) {x : ℝ}
    (hx : Gen x₀ lam x) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ J) : VG α J (GT α J x₀ z T N lam) j x =
      logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam z ε y) j lam x) 0 -
        logDeriv (fun ε => quoL α J p (fun _ : Fin n => 1) (fun D lam y => calT α x₀ N D lam (-z) ε y) j lam x) 0 := by
  have h := hC.toAdm
  have rp : ∀ β : ℝ, ((x:ℂ) + β * Complex.I).re = x := fun β => by simp
  have rm : ∀ β : ℝ, ((x:ℂ) - β * Complex.I).re = x := fun β => by simp
  have r0 : (x:ℂ).re = x := Complex.ofReal_re x
  unfold VG
  rcases Nat.lt_or_eq_of_le hJ with h3 | h3
  · rw [ite_eq_left h3, H.log_quoL hl hC hG hx hj (Or.inl rfl) h3, H.log_quoL hl hC hG hx hj (Or.inr rfl) h3,
      H.GT_LT hl (Fit.u h hj hJ) hx r0, H.GT_LT hl (Fit.next h hj h3) hx r0, H.GT_LT hl (Fit.v h hj hJ) hx (rp _),
      H.GT_LT hl (Fit.v h hj hJ) hx (rm _)]
    ring
  · rw [ite_eq_right (by omega), H.log_quoL_last hl hC hG hx hj (Or.inl rfl) h3, H.log_quoL_last hl hC hG hx hj (Or.inr rfl) h3,
      H.GT_LT hl (Fit.u h hj hJ) hx r0, H.GT_LT hl (Fit.v h hj hJ) hx r0]
    ring

/-- For small displacements the variation satisfies the linear equation: the terminal equation of 12_endpoints.tex:217-228 is a
consequence of the scalar identities in `TermData`. -/
theorem terminal (hC : Complete α J) (hp : dimD α J * α = p) (hx₀ : x₀ ≠ 0) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    Terminal α J p z x₀ Tr N lam (dlS α J x₀ z T N lam) (dhS α J x₀ z T N lam) := by
  have hL := hC.isLen
  have h := hC.toAdm
  have hk : ∀ ν : Fin n, 1 ≤ (fun _ : Fin n => 1) ν ∧ (fun _ : Fin n => 1) ν ≤ J := fun _ => ⟨le_rfl, h.one_le⟩
  filter_upwards [H.base.good hL hk, elimination_plane H.base hL hp hk] with lam ⟨hl, hG⟩ E
  obtain ⟨M, S⟩ := H.strips hl hC hG
  have aW : ∀ (i : Fin J) (x : ℝ), dhS α J x₀ z T N lam i x = WG α (GT α J x₀ z T N lam) (i+1) x := S.tab_apply hL
  have aV : ∀ (i : Fin J) (x : ℝ), dlS α J x₀ z T N lam i x = VG α J (GT α J x₀ z T N lam) (i+1) x := S.tabV_apply hL
  refine ⟨fun i x hx => ?_, fun i x hx => ?_, ?_, fun i x => ?_, ?_⟩
  · rw [aV]; exact H.var_quoL hl hC hG hx (by omega) i.2
  · rw [aW]; exact H.var_quoH hl hC hG hx (by omega) i.2
  · funext i; ext x
    rw [aV]
    exact (S.elim hL i x).symm
  · rw [aV, aW]; exact H.row_line hl hC hG hp E (by omega) i.2 x
  · have hw : offW α x₀ 0 := offW.of_re (by rw [Complex.zero_re]; exact hx₀.symm)
    have e2 : phL α J 2 = 0 := (phL_dim (α := α) le_rfl h.one_le).trans (thermal_row α).2
    have k := S.first hL 0
    change _ = gT α x₀ z T N lam 2 (((0:ℝ):ℂ) + phL α J 2 * Complex.I) at k
    rw [e2, Complex.ofReal_zero, zero_mul, add_zero] at k
    rw [ellC_apply, cvC_sM hC.pos, rowC_of _ le_rfl hC.one_le]
    refine (gT_logDeriv H hl one_le_two hw).symm.trans (k.symm.trans ?_)
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    beta_reduce
    rw [aW]

end TermData
end Rows

#print axioms TermData.terminal
#print axioms TermData.strips
#print axioms BStrips.elim
#print axioms BStrips.first
end Term
end XXZ.AnnalsGibbs.TBA.Plane
end
