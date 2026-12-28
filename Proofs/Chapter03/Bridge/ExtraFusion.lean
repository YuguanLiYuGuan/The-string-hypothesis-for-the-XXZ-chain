import Bridge.ColumnP
import Bridge.ExtraDefs

/-!
(3.20), (3.23) and the degree in e^{y/2} for the column with pairs of arbitrary dimensions at a rational angle.

`StringsIX.QtmClose.Expansion.Eigenline d a z ζ` is the simple eigenline of the column with N pairs of the dimensions d_i + 1 and
the centres ζ_i, for η = πi p/s and any real z.  Every site is expanded into d_i spins ½, and `A.q D y b` is the fused eigenvalue
𝒯_D(b; y) at the displacements b.  With φ = `Raw.phiH` and Q*_l = `Column.Qs`:

* `line_one`, `line_two`, `value_raw2`: the three lines of (3.20); the trace in the second line is `raw2`;
* `line_vacuum`: (3.23), from (3.20) at zero displacement, (3.24) and χ_2 χ_D = χ_{D+1} + χ_{D-1};
* `line_period`, `line_degree`: 𝒯_D has the period 2πi and is a Laurent polynomial in e^{y/2} of degree 2∑d_i, whose extreme
  coefficients do not depend on the displacements, since the sum of the shifts of the expanded sites does not (`expand_sum`).

(3.21) is `Bridge.fusion_one`, (3.24) is `Frame.Line.forward`, and (4.29) is `Eigenline.closure`.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology ContDiff Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraPair
open StringsIX
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### Products and sums over the expanded sites -/

theorem pairs_prod {N : ℕ} (f : Sites N → ℂ) : ((pairs N).map f).prod = ∏ i, f (i, false) * f (i, true) := by
  have h : ∀ l : List (Fin N), ((l.product [false, true]).map f).prod = (l.map fun i => f (i, false) * f (i, true)).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      change f (i, false) * (f (i, true) * ((l.product [false, true]).map f).prod) = _
      rw [ih, List.map_cons, List.prod_cons, mul_assoc]
  rw [pairs, h, ← List.prod_toFinset _ (List.nodup_finRange N)]
  congr 1; ext i; simp

theorem pairs_sum {N : ℕ} (f : Sites N → ℂ) : ((pairs N).map f).sum = ∑ i, (f (i, false) + f (i, true)) := by
  have h : ∀ l : List (Fin N), ((l.product [false, true]).map f).sum = (l.map fun i => f (i, false) + f (i, true)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      change f (i, false) + (f (i, true) + ((l.product [false, true]).map f).sum) = _
      rw [ih, List.map_cons, List.sum_cons, add_assoc]
  rw [pairs, h, ← List.sum_toFinset _ (List.nodup_finRange N)]
  congr 1; ext i; simp

section Blocks
variable {J : Type} (m : J → ℕ) (η : ℂ) (ξ : J → ℂ)

theorem blocks_prod (f : Points m → ℂ) (a : List J) :
    ((blocks m a).map f).prod = (a.map fun j => ((sites m j).map f).prod).prod := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [blocks_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]

theorem blocks_sum (f : Points m → ℂ) (a : List J) :
    ((blocks m a).map f).sum = (a.map fun j => ((sites m j).map f).sum).sum := by
  induction a with
  | nil => rfl
  | cons j a ih => rw [blocks_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

theorem site_prod (y : ℂ) (j : J) :
    ((sites m j).map fun i => Raw.phiH (expand m η ξ i - y)).prod = Column.Qs Raw.phiH η (m j) (ξ j - y) := by
  unfold sites Column.Qs
  rw [List.map_ofFn, List.prod_ofFn, ← Finset.prod_range_reflect,
    ← Fin.prod_univ_eq_prod_range (fun i => Raw.phiH (ξ j - y + ((m j : ℂ) - 1 - 2 * ((m j - 1 - i : ℕ) : ℂ)) * η))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hi := i.isLt
  change Raw.phiH (ξ j + (2 * ((i:ℕ):ℂ) + 1 - m j) * η - y) = _
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

theorem site_sum (j : J) : ((sites m j).map (expand m η ξ)).sum = m j * ξ j := by
  unfold sites
  rw [List.map_ofFn, List.sum_ofFn]
  have h : ∀ i : Fin (m j), (expand m η ξ ∘ fun i => (⟨j, i⟩ : Points m)) i = ξ j + (2 * ((i:ℕ):ℂ) + 1 - m j) * η := fun i => rfl
  rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun i => 2 * (i:ℂ) + 1 - m j)]
  have h2 : ∀ k : ℕ, ∑ i ∈ Finset.range k, (2 * (i:ℂ) + 1) = (k:ℂ)^2 := fun k => by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  rw [Finset.sum_sub_distrib, h2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem S_phiH (u : ℂ) (k : ℕ) : Step61.Site.Fusion.Spin.S η u k = Raw.phiH (2*u + 2*k*η) := by
  unfold Step61.Site.Fusion.Spin.S Raw.phiH
  congr 1; ring

theorem scalar_Qs (y : ℂ) (j : J) : scalar η (origin m η ξ y j) (m j) = Column.Qs Raw.phiH η (m j - 1) (ξ j - y) := by
  unfold scalar Column.Qs
  rw [← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi := Finset.mem_range.1 hi
  rw [S_phiH]
  refine congrArg Raw.phiH ?_
  unfold origin
  rw [show m j - 1 - 1 - i + 1 = m j - 1 - i by omega, Nat.cast_sub (show i ≤ m j - 1 by omega),
    Nat.cast_sub (show 1 ≤ m j by omega)]
  push_cast; ring

theorem divisor_Qs (a : List J) (y : ℂ) :
    divisor m η ξ a y = (a.map fun j => Column.Qs Raw.phiH η (m j - 1) (ξ j - y)).prod := by
  unfold divisor coeff
  exact congrArg List.prod (List.map_congr_left fun j _ => scalar_Qs m η ξ y j)

theorem vacuum_Qs (t : ℝ) (a : List J) (y : ℂ) : vacuum (Q.hyperbolic t) (expand m η ξ) (blocks m a) y =
    (a.map fun j => Column.Qs Raw.phiH η (m j) (ξ j - y)).prod := by
  have h := blocks_prod m (fun i => Raw.phiH (expand m η ξ i - y)) a
  exact h.trans (congrArg List.prod (List.map_congr_left fun j _ => site_prod m η ξ y j))

end Blocks

section Pairs
variable {N : ℕ} (d : Fin N → ℕ) (η : ℂ) (ζ δ : Variables N)

theorem pairs_two (l : ℕ → ℕ) (y : ℂ) : ((pairs N).map fun j =>
      Column.Qs Raw.phiH η (l (mult d j)) (centers η ζ δ j - y)).prod =
    ∏ i, Column.two η (Column.Qs Raw.phiH η (l (d i))) (ζ i - y) (δ i) := by
  rw [pairs_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  have e1 : centers η ζ δ (i, false) - y = ζ i - y + (η + δ i/2) := by
    change ζ i + (η + δ i/2) - y = _; ring
  have e2 : centers η ζ δ (i, true) - y = ζ i - y - (η + δ i/2) := by
    change ζ i + -(η + δ i/2) - y = _; ring
  rw [e1, e2]; rfl

theorem vacuum_blocks (t : ℝ) (y : ℂ) :
    vacuum (Q.hyperbolic t) (expand (mult d) η (centers η ζ δ)) (blocks (mult d) (pairs N)) y =
      ∏ i, Column.two η (Column.Qs Raw.phiH η (d i)) (ζ i - y) (δ i) := by
  rw [vacuum_Qs]; exact pairs_two d η ζ δ id y

theorem divisor_blocks (y : ℂ) : divisor (mult d) η (centers η ζ δ) (pairs N) y =
      ∏ i, Column.two η (Column.Qs Raw.phiH η (d i - 1)) (ζ i - y) (δ i) := by
  rw [divisor_Qs]; exact pairs_two d η ζ δ (· - 1) y

/-- The sum of the shifts of the expanded sites does not depend on the displacements. -/
theorem expand_sum : ((blocks (mult d) (pairs N)).map (expand (mult d) η (centers η ζ δ))).sum =
    ∑ i, 2 * d i * ζ i := by
  rw [blocks_sum, List.map_congr_left fun j _ => site_sum (mult d) η (centers η ζ δ) j, pairs_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (d i:ℂ) * (ζ i + (η + δ i/2)) + (d i:ℂ) * (ζ i + -(η + δ i/2)) = _
  ring

end Pairs

/-! ### The eigenvalues of an eigenline of the column with arbitrary pairs -/

section Line
variable {N : ℕ} {d : Fin N → ℕ} {a : Angle} {z : ℝ} {ζ : Variables N} (A : Eigenline d a z ζ)

/-- (3.20): 𝒯_1 is the product of the scalars Q*_{d-1}(r) over the sites. -/
theorem line_one {b : Variables N} (h : (A.siteFrame b).Line (Q.hyperbolic a.t) z) (y : ℂ) :
    A.q 1 y b = ∏ i, Column.two a.η (Column.Qs Raw.phiH a.η (d i)) (ζ i - y) (b i) :=
  (h.one y).trans (vacuum_blocks d a.η ζ b a.t y)

/-- The trace in the second line of (3.20) on the eigenline, as a function of y. -/
def raw2 (b : Variables N) (y : ℂ) : ℂ :=
  raw (mult d) a.η z (centers a.η ζ b) (pairs N) y (A.w b) (distinguished d)

/-- The second line of (3.20). -/
theorem line_two (hd : ∀ i, 0 < d i) (b : Variables N) (y : ℂ) :
    A.q 2 y b = raw2 A b y * ∏ i, Column.two a.η (Column.Qs Raw.phiH a.η (d i - 1)) (ζ i - y) (b i) := by
  have he := eigenvalue (mult d) (W := Q.hyperbolic a.t) (fun i => hd i.1) rfl z y (centers a.η ζ b) (pairs N)
    (distinguished d) (A.w b)
  refine he.trans ?_
  rw [mul_comm]
  exact congrArg (raw2 A b y * ·) (divisor_blocks d a.η ζ b y)

theorem raw2_diff (b : Variables N) : Differentiable ℂ (raw2 A b) := fun _ =>
  (raw_analytic (mult d) a.η z (ξ := fun _ => centers a.η ζ b) (pairs N) (y := id) (w := fun _ => A.w b)
    (fun _ => analyticAt_const) analyticAt_id (fun _ => analyticAt_const) (distinguished d)).differentiableAt

theorem denominator_prod : denominator d a.η ζ =
    ∏ i, Raw.phiH (ζ i + (d i + 1 : ℕ) * a.η) * Raw.phiH (ζ i - (d i + 1 : ℕ) * a.η) := by
  unfold denominator
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [G_eq]
  unfold Distinct.gFactor
  rw [neg_neg]; rfl

/-- Λ is the trace at y = 0 divided by the factors G_d(ζ), the third line of (3.20). -/
theorem value_raw2 (b : Variables N) : A.value b = raw2 A b 0 / denominator d a.η ζ := by
  rw [div_eq_inv_mul]; rfl

theorem line_diff (D : ℕ) (b : Variables N) : Differentiable ℂ fun y => A.q D y b := fun y =>
  ((A.siteFrame b).analytic (Q.hyperbolic a.t) z D y).differentiableAt

theorem line_length : (blocks (mult d) (pairs N)).length = 2 * mass d := by
  rw [blocks_length, total_pairs]; ring

/-- The period 2πi of every 𝒯_D. -/
theorem line_period (D : ℕ) (b : Variables N) (y : ℂ) : A.q D (y + 2 * π * Complex.I) b = A.q D y b := by
  match D with
  | 0 => exact (Frame.zero _ _ _ _).trans (Frame.zero _ _ _ _).symm
  | m+1 =>
    have e : ∀ y, A.q (m+1) y b = _ := fun y => Frame.succ _ (Q.hyperbolic a.t) z m y
    rw [e, e]
    have := column_flip (W := Q.hyperbolic a.t) (c := π * Complex.I) sinh_flip z (A.siteFrame b).ξ (A.siteFrame b).a m y
      (A.siteFrame b).w (A.siteFrame b).x
    rw [show (A.siteFrame b).a.length = 2 * mass d from line_length, pow_mul, neg_one_sq, one_pow, one_mul, ← mul_assoc] at this
    exact this

/-- The degree of 𝒯_D in e^{y/2}, with extreme coefficients that do not depend on the displacements. -/
theorem line_degree {U : Set (Variables N)} (h0 : (0 : Variables N) ∈ U)
    (h1 : ∀ b ∈ U, (A.siteFrame b).Line (Q.hyperbolic a.t) z) {D : ℕ} (hD : 1 ≤ D) :
    ∃ C : ℤ → Variables N → ℂ, (∀ m, ContinuousAt (C m) 0) ∧ ∀ b ∈ U, C (2 * mass d : ℕ) b = C (2 * mass d : ℕ) 0 ∧
      C (-(2 * mass d : ℕ)) b = C (-(2 * mass d : ℕ)) 0 ∧
      ∀ y, A.q D y b = ∑ m ∈ Finset.Icc (-(2 * mass d : ℕ):ℤ) (2 * mass d : ℕ), C m b * Complex.exp (m*y/2) := by
  obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
  have c1 : ∀ i, ContinuousAt (fun b : Variables N => expand (mult d) a.η (centers a.η ζ b) i) 0 := fun i =>
    (centers_analytic a.η ζ 0 i.1).continuousAt.add continuousAt_const
  have c2 : ∀ u, ContinuousAt (fun b : Variables N => lift (mult d) (A.w b) u) 0 := fun u =>
    ((analyticAt_pi_iff.1 A.analytic) (coords (mult d) u)).continuousAt
  obtain ⟨κ, κ', C, d1, d2, d3, d4, d5⟩ := column_lau (t := a.t) (z := z) c1 c2 m (blocks (mult d) (pairs N))
    (unpack (mult d) (distinguished d))
  rw [line_length] at d2 d3 d4 d5
  have hsum : ∀ b : Variables N, ((blocks (mult d) (pairs N)).map (expand (mult d) a.η (centers a.η ζ b))).sum =
    ∑ i, 2 * d i * ζ i := fun b => expand_sum d a.η ζ b
  have hx : ∀ b ∈ U, lift (mult d) (A.w b) (unpack (mult d) (distinguished d)) = 1 := fun b hb => (h1 b hb).normalized
  refine ⟨C, d1, fun b hb => ⟨?_, ?_, fun y => ?_⟩⟩
  · rw [d3, d3]; beta_reduce; rw [hsum, hsum, hx _ hb, hx _ h0]
  · rw [d4, d4]; beta_reduce; rw [hsum, hsum, hx _ hb, hx _ h0]
  · exact (Frame.succ _ _ z m y).trans (d5 b y)

end Line

/-! ### Zero displacement -/

/-- The recursion (3.24) at zero displacement: if 𝒯_1, 𝒯_2 have the form (3.23), then so do all 𝒯_D. -/
theorem vac_rec {q : ℕ → ℂ → ℂ} {V : ℂ → ℂ} {η : ℂ} {z : ℝ} (h1 : ∀ y, q 1 y = V (y - η) * V (y + η))
    (h2 : ∀ y, q 2 y = chi z 2 * (V (y - 2*η) * V (y + 2*η)))
    (hf : ∀ D : ℕ, 1 ≤ D → ∀ y, q D (y - η) * q 2 (y + ((D:ℂ) - 1)*η) =
      q (D+1) y * q 1 (y + ((D:ℂ) - 2)*η) + q (D-1) (y - 2*η) * q 1 (y + D*η))
    (hc : ∀ D, Continuous (q D)) (hV : Continuous V) (hn : ∀ c, ∀ᶠ y in codiscrete ℂ, q 1 (y + c) ≠ 0) (D : ℕ) :
    ∀ y, q (D+1) y = chi z (D+1) * (V (y - (D+1:ℕ)*η) * V (y + (D+1:ℕ)*η)) := by
  induction D using Nat.twoStepInduction with
  | zero => intro y; rw [h1, chi_one]; simp
  | one => intro y; exact_mod_cast h2 y
  | more D i1 i2 =>
    intro y
    have hr1 : Continuous fun y => (chi z (D+2+1) : ℂ) * (V (y - (D+2+1:ℕ)*η) * V (y + (D+2+1:ℕ)*η)) := by fun_prop
    refine continuous_ext (hc _).continuousAt hr1.continuousAt ?_
    filter_upwards [hn ((D:ℂ)*η)] with u hu
    have hr := hf (D+2) (by omega) u
    have e0 : (((D+2:ℕ):ℂ) - 2) = D := by push_cast; ring
    rw [show D+2-1 = D+1 by omega, e0, i2, i1, h2, h1 (u + ((D+2:ℕ):ℂ)*η)] at hr
    refine mul_right_cancel₀ hu ?_
    have hχ : (chi z (D+2+1) : ℂ) = chi z 2 * chi z (D+2) - chi z (D+1) := by
      rw [Model.chi_two]; exact_mod_cast chi_rec z (D+1)
    have e1 : u - η - ((D+1+1:ℕ):ℂ)*η = u - ((D+2+1:ℕ):ℂ)*η := by push_cast; ring
    have e2 : u - η + ((D+1+1:ℕ):ℂ)*η = u + ((D+1:ℕ):ℂ)*η := by push_cast; ring
    have e3 : u + (((D+2:ℕ):ℂ) - 1)*η - 2*η = u + (D:ℂ)*η - η := by push_cast; ring
    have e4 : u + (((D+2:ℕ):ℂ) - 1)*η + 2*η = u + ((D+2+1:ℕ):ℂ)*η := by push_cast; ring
    have e5 : u - 2*η - ((D+1:ℕ):ℂ)*η = u - ((D+2+1:ℕ):ℂ)*η := by push_cast; ring
    have e6 : u - 2*η + ((D+1:ℕ):ℂ)*η = u + (D:ℂ)*η - η := by push_cast; ring
    have e7 : u + ((D+2:ℕ):ℂ)*η - η = u + ((D+1:ℕ):ℂ)*η := by push_cast; ring
    have e8 : u + ((D+2:ℕ):ℂ)*η + η = u + ((D+2+1:ℕ):ℂ)*η := by push_cast; ring
    have e9 : u + (D:ℂ)*η + η = u + ((D+1:ℕ):ℂ)*η := by push_cast; ring
    rw [e1, e2, e3, e4, e5, e6, e7, e8, h1, e9] at hr
    rw [h1, e9]
    change q (D+2+1) u * _ = (chi z (D+2+1) : ℂ) * _ * _
    rw [hχ]
    linear_combination -hr

section Vacuum
variable {N : ℕ} {d : Fin N → ℕ} {a : Angle} {z : ℝ} {ζ : Variables N} (A : Eigenline d a z ζ)

/-- (3.20) at zero displacement on the scalar vector: the trace is 2cosh(z/2) ∏ G_d(ζ - y). -/
theorem raw2_zero (hr : ∀ i, Pair.Regular (d i) a.η) (y : ℂ) : raw2 A 0 y = chi z 2 *
    ∏ i, Raw.phiH (ζ i - y + (d i + 1 : ℕ) * a.η) * Raw.phiH (ζ i - y - (d i + 1 : ℕ) * a.η) := by
  have h1 : raw2 A 0 y = matrix d a.η z (fun i => ζ i - y) 0 (A.w 0) (distinguished d) := by
    unfold raw2 matrix raw
    have e : origin (mult d) a.η (centers a.η ζ 0) y = origin (mult d) a.η (centers a.η (fun i => ζ i - y) 0) 0 := by
      funext j; unfold origin centers; ring
    rw [e]
  rw [h1, A.init, matrix_zero d hr, denominator_prod, Pi.smul_apply, tensor_one, smul_eq_mul, mul_one, Model.chi_two]
  congr 1
  unfold character; push_cast; rfl

theorem Qs_ends (η w : ℂ) {m : ℕ} (hm : 1 ≤ m) :
    Raw.phiH (w + (m + 1 : ℕ) * η) * Column.Qs Raw.phiH η (m - 1) (w + η) = Column.Qs Raw.phiH η m (w + 2*η) ∧
      Raw.phiH (w - (m + 1 : ℕ) * η) * Column.Qs Raw.phiH η (m - 1) (w - η) = Column.Qs Raw.phiH η m (w - 2*η) := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
  constructor
  · rw [add_comm r 1, Column.Qs_add, Column.Qs_one, show 1 + r - 1 = r by omega]
    congr 2 <;> push_cast <;> ring
  · rw [Column.Qs_add r 1, Column.Qs_one, Nat.add_sub_cancel, mul_comm]
    congr 2 <;> push_cast <;> ring

/-- **(3.23)**: the eigenvalues at zero displacement, for pairs of any dimensions and centres. -/
theorem line_vacuum (hd : ∀ i, 0 < d i) (hr : ∀ i, Pair.Regular (d i) a.η)
    (h : (A.siteFrame 0).Line (Q.hyperbolic a.t) z) {D : ℕ} (hD : 1 ≤ D) (y : ℂ) :
    A.q D y 0 = chi z D * ∏ i, Column.Qs Raw.phiH a.η (d i) (ζ i - y + D * a.η) *
      Column.Qs Raw.phiH a.η (d i) (ζ i - y - D * a.η) := by
  set V : ℂ → ℂ := fun y => ∏ i, Column.Qs Raw.phiH a.η (d i) (ζ i - y) with hVd
  have hφ : Differentiable ℂ Raw.phiH := by unfold Raw.phiH; fun_prop
  have hV : Continuous V := by
    refine Differentiable.continuous (𝕜 := ℂ) ?_
    exact Differentiable.fun_finsetProd fun i _ => (Column.Qs_diff hφ _).comp (by fun_prop)
  have e : ∀ (D : ℕ) y, V (y - D * a.η) * V (y + D * a.η) = ∏ i, Column.Qs Raw.phiH a.η (d i) (ζ i - y + D * a.η) *
      Column.Qs Raw.phiH a.η (d i) (ζ i - y - D * a.η) := fun D y => by
    rw [hVd, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 2 <;> ring
  have h1 : ∀ y, A.q 1 y 0 = V (y - a.η) * V (y + a.η) := fun y => by
    have e1 := e 1 y
    rw [Nat.cast_one, one_mul] at e1
    rw [line_one A h, e1]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Column.two
    rw [Pi.zero_apply, zero_div, add_zero]
  have h2 : ∀ y, A.q 2 y 0 = chi z 2 * (V (y - 2 * a.η) * V (y + 2 * a.η)) := fun y => by
    have e2 := e 2 y
    rw [Nat.cast_ofNat] at e2
    rw [line_two A hd, raw2_zero A hr, e2, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold Column.two
    rw [Pi.zero_apply, zero_div, add_zero, ← (Qs_ends a.η (ζ i - y) (hd i)).1, ← (Qs_ends a.η (ζ i - y) (hd i)).2]
    ring
  obtain ⟨m, rfl⟩ : ∃ m, D = m+1 := ⟨D-1, by omega⟩
  rw [← e]
  refine vac_rec (q := fun D y => A.q D y 0) h1 h2 (fun D hD y => ?_) (fun D => (line_diff A D 0).continuous) hV (fun c => ?_) m y
  · exact h.forward (Physical.sinh a.t) a.nonzero D hD y
  · filter_upwards [vacuum_nonzero (W := Q.hyperbolic a.t) a.nonzero (A.siteFrame 0).ξ (A.siteFrame 0).a (-c)] with y hy
    have := h.one (y + c)
    rw [sub_neg_eq_add] at hy
    exact fun h0 => hy (this.symm.trans h0)

end Vacuum

#print axioms line_vacuum
#print axioms line_degree
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraPair
end
