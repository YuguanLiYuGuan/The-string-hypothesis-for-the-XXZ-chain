import AnnalsGibbs.ClaudeTBAGerm
import AnnalsGibbs.ClaudeTBAPlaneTop

/-!
The impurity partition functions Z_d of Lemma 6.3 in the easy plane at an irrational angle, and the descent in the proof of
Lemma 6.4 (13c_distinct.tex).

`Impurity α z Z` lists what is used of Lemma 6.3 and of the formulas (6.7), (6.9), (6.10), (6.11).  It is the only input;
for the finite chain it is proved in the bridge module `ImpFinal` (`ImpZ.impurity`).  The nonvanishing of Z_d stated in Lemma 6.3 and the Plücker relations other than (6.9) are consequences and are
proved here (`Impurity.ne_near`, `Impurity.pair`, `Impurity.det`).

Near δ = 0 the relation (6.9) makes F_{0,d} a linear polynomial in E = exp(b(f_+ - f_-)) over the germs meromorphic at zero.
For b ≠ 0 a meromorphic ∂_b log(F_{0,d}/F_{0,v}) gives (6.12) for d, the shift δ ↦ δ - 2η gives (6.12) for d - 1, and at d = 2
the first row of (6.11) gives ∂_b l_1 = 0 (`Impurity.no_log`).  For b = 0 the first order of (6.9) shows a simple pole
(`Impurity.no_log_zero`).  Two rows with proportional ∂_b l contradict this (`Impurity.rows_false`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Raw (phiH)
open Plane

/-! ### Notation of the paper -/

/-- η = iπα. -/
def eta (α : ℝ) : ℂ := ((π * α : ℝ) : ℂ) * Complex.I

/-- g_d(y) = φ(-y+dη) φ(-y-dη), φ(w) = sinh(w/2). -/
def gI (α : ℝ) (d : ℕ) (y : ℂ) : ℂ := phiH (-y + d * eta α) * phiH (-y - d * eta α)

/-- (6.10): f(y) = [1] (φ'(y+η)/φ(y+η) - φ'(y-η)/φ(y-η)) with [1] = φ(2η) = sinh η. -/
def fI (α : ℝ) (y : ℂ) : ℂ := Complex.sinh (eta α) * (logDeriv phiH (y + eta α) - logDeriv phiH (y - eta α))

/-- F_ij(δ) = Z_{j-i}(δ + (i+j)η) for i < j.  The value for i = j is Z_0 = 0. -/
def FF (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (i j : ℤ) (b : ℝ) (δ : ℂ) : ℂ :=
  if i < j then Z (j - i).toNat b (δ + (i + j) * eta α) else 0

/-- F_ij is defined at δ: g_{j-i}(δ + (i+j)η) ≠ 0. -/
def Dfd (α : ℝ) (i j : ℤ) (δ : ℂ) : Prop := gI α (j - i).toNat (δ + (i + j) * eta α) ≠ 0

/-- The functions Z_d(y, b, z) of (6.7) for the infinite table of an irrational α at a fixed field z, with the statements of
Lemma 6.3 and the formulas (6.9)-(6.11) that are used for Lemma 6.4. -/
structure Impurity (α z : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) : Prop where
  /-- Lemma 6.3: Z_d is holomorphic in y where g_d(y) ≠ 0 -/
  holo : ∀ {d : ℕ} (b : ℝ) {y : ℂ}, 1 ≤ d → gI α d y ≠ 0 → DifferentiableAt ℂ (Z d b) y
  /-- Lemma 6.3: Z_d is real analytic in real b; only the first derivative is used -/
  diff : ∀ {d : ℕ} (b : ℝ) {y : ℂ}, 1 ≤ d → gI α d y ≠ 0 → DifferentiableAt ℝ (fun b => Z d b y) b
  /-- Lemma 6.3: the analyticity in b is locally uniform in y, so ∂_b Z_d is again holomorphic in y (`deriv_of_joint`) -/
  holo_deriv : ∀ {d : ℕ} (b : ℝ) {y : ℂ}, 1 ≤ d → gI α d y ≠ 0 →
    DifferentiableAt ℂ (fun y => deriv (fun b => Z d b y) b) y
  /-- (6.7) at b = 0: Z_d = Tr e^{zD_d} = χ_d(z) -/
  zero : ∀ {d : ℕ} {y : ℂ}, 1 ≤ d → gI α d y ≠ 0 → Z d 0 y = chi z d
  /-- (6.9), where its six functions are defined -/
  plucker : ∀ {d : ℕ} (b : ℝ) {δ : ℂ}, 2 ≤ d → Dfd α (-1) 1 δ → Dfd α 0 d δ → Dfd α (-1) d δ → Dfd α 0 1 δ →
    Dfd α 1 d δ → Dfd α (-1) 0 δ →
    FF α Z (-1) 1 b δ * FF α Z 0 d b δ = FF α Z (-1) d b δ * FF α Z 0 1 b δ + FF α Z 1 d b δ * FF α Z (-1) 0 b δ
  /-- (6.10) -/
  one : ∀ (b : ℝ) {y : ℂ}, gI α 1 y ≠ 0 → Z 1 b y = Complex.exp (b * fI α y)
  /-- (6.11), first identity, multiplied out, for every row: ξ = x + iφ_u, D = u + v.  At an irrational angle this includes the
  passage from rational angles (13c_distinct.tex:124-125). -/
  ratio : ∀ (j : ℕ) (b x : ℝ), 1 ≤ j →
    (Real.exp (lE α b z j x) : ℂ) *
        (Z (row α j).v b (x + phU α j * Complex.I + ((row α j).u + (row α j).v) * eta α) *
          Z (row α j).v b (x + phU α j * Complex.I - ((row α j).u + (row α j).v) * eta α)) =
      Z (row α j).u b (x + phU α j * Complex.I) * Z ((row α j).u + 2 * (row α j).v) b (x + phU α j * Complex.I)

/-- The form in which Lemma 6.3 gives `diff` and `holo_deriv`: if W is, for real b near b₀, the restriction of a function
that is holomorphic in (y, b) near (y₀, b₀), then ∂_b W exists at b₀ and is holomorphic in y at y₀. -/
theorem deriv_of_joint {F : ℂ × ℂ → ℂ} {W : ℝ → ℂ → ℂ} {b₀ : ℝ} {y₀ : ℂ} (hF : AnalyticAt ℂ F (y₀, (b₀ : ℂ)))
    (h : ∀ᶠ p : ℂ × ℝ in 𝓝 (y₀, b₀), W p.2 p.1 = F (p.1, (p.2 : ℂ))) :
    DifferentiableAt ℝ (fun b => W b y₀) b₀ ∧ DifferentiableAt ℂ (fun y => deriv (fun b => W b y) b₀) y₀ := by
  have c : Continuous fun y : ℂ => (y, (b₀ : ℂ)) := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun b : ℝ => W b y) (fderiv ℂ F (y, (b₀ : ℂ)) (0, 1)) b₀ := by
    have a1 : ∀ᶠ y in 𝓝 y₀, AnalyticAt ℂ F (y, (b₀ : ℂ)) := c.continuousAt.eventually hF.eventually_analyticAt
    have a2 : ∀ᶠ y in 𝓝 y₀, ∀ᶠ b in 𝓝 b₀, W b y = F (y, (b : ℂ)) := by
      rw [nhds_prod_eq] at h; exact h.curry
    filter_upwards [a1, a2] with y h2 h3
    have h5 : HasDerivAt (fun b : ℂ => (y, b)) ((0 : ℂ), (1 : ℂ)) b₀ := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have h4 : HasDerivAt (fun b : ℂ => F (y, b)) (fderiv ℂ F (y, (b₀ : ℂ)) (0, 1)) b₀ :=
      h2.differentiableAt.hasFDerivAt.comp_hasDerivAt _ h5
    exact h4.comp_ofReal.congr_of_eventuallyEq h3
  refine ⟨h1.self_of_nhds.differentiableAt, ?_⟩
  refine DifferentiableAt.congr_of_eventuallyEq ?_ (h1.mono fun y h => h.deriv)
  have h7 : DifferentiableAt ℂ (fun y => fderiv ℂ F (y, (b₀ : ℂ))) y₀ :=
    DifferentiableAt.comp (g := fderiv ℂ F) y₀ hF.fderiv.differentiableAt (by fun_prop)
  exact h7.clm_apply (differentiableAt_const _)

/-! ### The points where the functions are defined -/

variable {α z : ℝ} {Z : ℕ → ℝ → ℂ → ℂ}

/-- φ(δ + 2iη) ≠ 0: the endpoint factor of the index i. -/
def Reg (α : ℝ) (i : ℤ) (δ : ℂ) : Prop := phiH (δ + 2 * i * eta α) ≠ 0

theorem toNat_cast {i j : ℤ} (h : i < j) : (((j - i).toNat : ℕ) : ℂ) = j - i := by
  have h1 : (((j - i).toNat : ℕ) : ℤ) = j - i := Int.toNat_of_nonneg (by omega)
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) h1

/-- g_{j-i}(δ + (i+j)η) is the product of the two endpoint factors. -/
theorem gI_shift {i j : ℤ} (h : i < j) (δ : ℂ) :
    gI α (j - i).toNat (δ + (i + j) * eta α) = phiH (δ + 2 * i * eta α) * phiH (δ + 2 * j * eta α) := by
  unfold gI
  rw [toNat_cast h, show -(δ + (i + j) * eta α) + (j - i) * eta α = -(δ + 2 * i * eta α) by ring,
    show -(δ + (i + j) * eta α) - (j - i) * eta α = -(δ + 2 * j * eta α) by ring, phiH_neg, phiH_neg, neg_mul_neg]

theorem dfd_iff {i j : ℤ} (h : i < j) (δ : ℂ) : Dfd α i j δ ↔ Reg α i δ ∧ Reg α j δ := by
  unfold Dfd Reg
  rw [gI_shift h, mul_ne_zero_iff]

theorem reg_shift (i : ℤ) (δ : ℂ) : Reg α i (δ + 2 * eta α) ↔ Reg α (i+1) δ := by
  unfold Reg
  rw [show δ + 2 * eta α + 2 * i * eta α = δ + 2 * ((i+1 : ℤ) : ℂ) * eta α by push_cast; ring]

theorem reg_near (i : ℤ) (s : ℂ) : ∀ᶠ δ in 𝓝[≠] s, Reg α i δ := (thin_phiH _).iso s

theorem reg_nhds {i : ℤ} {s : ℂ} (h : Reg α i s) : ∀ᶠ δ in 𝓝 s, Reg α i δ :=
  (thin_phiH _).closed.isOpen_compl.mem_nhds h

/-- φ(x + iπm + nη) ≠ 0 for real x and integers m, n ≠ 0 at an irrational angle. -/
theorem phiH_ne (hi : Irrational α) (x : ℝ) (m : ℤ) {n : ℤ} (hn : n ≠ 0) :
    phiH (x + (π * m : ℝ) * Complex.I + n * eta α) ≠ 0 := by
  intro h
  obtain ⟨k, -, hk⟩ := Src.phiH_zero h
  have h1 : (x + (π * m : ℝ) * Complex.I + n * eta α : ℂ) = (x : ℂ) + ((π * m + n * (π * α) : ℝ) : ℂ) * Complex.I := by
    unfold eta; push_cast; ring
  rw [h1] at hk
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, zero_add, add_zero] at hk
  have hn' : (n:ℝ) ≠ 0 := Int.cast_ne_zero.2 hn
  have h2 : (n:ℝ) * α = 2 * k - m := by
    refine mul_left_cancel₀ Real.pi_ne_zero ?_
    linear_combination hk
  refine hi ⟨(2 * k - m) / n, ?_⟩
  push_cast
  rw [← h2, mul_div_cancel_left₀ _ hn']

theorem reg_of (hi : Irrational α) (x : ℝ) (m : ℤ) {n i : ℤ} (hn : n + 2 * i ≠ 0) :
    Reg α i (x + (π * m : ℝ) * Complex.I + n * eta α) := by
  have h := phiH_ne hi x m hn
  unfold Reg
  rwa [show (x + (π * m : ℝ) * Complex.I + n * eta α + 2 * i * eta α : ℂ) =
    x + (π * m : ℝ) * Complex.I + ((n + 2 * i : ℤ) : ℂ) * eta α by push_cast; ring]

/-- Nonzero indices are regular at δ = 0. -/
theorem reg_zero (hi : Irrational α) {i : ℤ} (h : i ≠ 0) : Reg α i 0 := by
  have h1 := reg_of hi 0 0 (n := 0) (i := i) (by omega)
  simpa using h1

/-! ### The logarithmic derivative of φ -/

theorem diff_logDeriv {w : ℂ} (h : phiH w ≠ 0) : DifferentiableAt ℂ (logDeriv phiH) w := by
  have h1 : DifferentiableAt ℂ (deriv phiH) w := by
    have e : deriv phiH = fun w => Complex.cosh (w / 2) / 2 := funext fun w => (hasDerivAt_phiH w).deriv
    rw [e]; fun_prop
  exact h1.div (differentiable_phiH w) h

theorem diff_fI {y : ℂ} (h1 : phiH (y + eta α) ≠ 0) (h2 : phiH (y - eta α) ≠ 0) : DifferentiableAt ℂ (fI α) y := by
  unfold fI
  refine (DifferentiableAt.sub ?_ ?_).const_mul _
  · exact DifferentiableAt.comp (f := fun y => y + eta α) y (diff_logDeriv h1) (by fun_prop)
  · exact DifferentiableAt.comp (f := fun y => y - eta α) y (diff_logDeriv h2) (by fun_prop)

theorem mero_fI (α : ℝ) (c s : ℂ) : MeromorphicAt (fun δ => fI α (δ + c)) s := by
  have h : ∀ w, MeromorphicAt (logDeriv phiH) w := fun w => (differentiable_phiH.analyticAt w).meromorphicAt.logDeriv
  have h1 : ∀ a, MeromorphicAt (fun δ => logDeriv phiH (δ + a)) s := fun a =>
    (h (s + a)).comp_analyticAt (g := fun δ => δ + a) (by fun_prop)
  have e : (fun δ => fI α (δ + c)) = fun δ => Complex.sinh (eta α) *
      (logDeriv phiH (δ + (c + eta α)) - logDeriv phiH (δ + (c - eta α))) := funext fun δ => by
    unfold fI; rw [add_assoc, add_sub_assoc]
  rw [e]
  exact (MeromorphicAt.const _ _).mul ((h1 _).sub (h1 _))

theorem sinh_eta_ne (hi : Irrational α) : Complex.sinh (eta α) ≠ 0 := by
  have h := phiH_ne hi 0 0 (n := 2) (by norm_num)
  unfold Raw.phiH at h
  simpa using h

/-- f(δ+η) - f(δ-η) has a simple pole at zero. -/
theorem gap_tendsto (hi : Irrational α) : Tendsto (fun δ => δ * (fI α (δ + eta α) - fI α (δ - eta α))) (𝓝[≠] 0)
    (𝓝 (-2 * Complex.sinh (eta α))) := by
  have h1 : Tendsto (fun δ => δ * logDeriv phiH δ) (𝓝[≠] 0) (𝓝 1) := by
    have h0 : phiH 0 = 0 := by unfold Raw.phiH; simp
    have h := (differentiable_phiH.analyticAt 0).tendsto_mul_logDeriv_simple_zero h0 (deriv_phiH_ne h0)
    simpa using h
  have h2 : ∀ a, phiH a ≠ 0 → Tendsto (fun δ => δ * logDeriv phiH (δ + a)) (𝓝[≠] 0) (𝓝 0) := fun a ha => by
    have h3 : ContinuousAt (fun δ => δ * logDeriv phiH (δ + a)) 0 := by
      refine continuousAt_id.mul ?_
      have h4 : ContinuousAt (logDeriv phiH) (0 + a) := by rw [zero_add]; exact (diff_logDeriv ha).continuousAt
      exact ContinuousAt.comp (f := fun δ => δ + a) h4 (by fun_prop)
    have h4 := h3.tendsto
    simp only [zero_mul] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  have a1 : phiH (2 * eta α) ≠ 0 := by simpa using phiH_ne hi 0 0 (n := 2) (by norm_num)
  have a2 : phiH (-(2 * eta α)) ≠ 0 := by rw [phiH_neg]; exact neg_ne_zero.2 a1
  have h3 := (((h2 _ a1).sub (h1.const_mul 2)).add (h2 _ a2)).const_mul (Complex.sinh (eta α))
  rw [show Complex.sinh (eta α) * (0 - 2 * 1 + 0) = -2 * Complex.sinh (eta α) by ring] at h3
  refine h3.congr fun δ => ?_
  unfold fI
  rw [show δ + eta α + eta α = δ + 2 * eta α by ring, add_sub_cancel_right, sub_add_cancel,
    show δ - eta α - eta α = δ + -(2 * eta α) by ring]
  ring

/-- E = exp(b(f_+ - f_-)). -/
def EI (α b : ℝ) (δ : ℂ) : ℂ := Complex.exp (b * (fI α (δ + eta α) - fI α (δ - eta α)))

theorem transc_EI (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) : Transc (EI α b) := by
  refine transc_exp (r := b * (-2 * Complex.sinh (eta α))) ?_ ?_
  · exact mul_ne_zero (Complex.ofReal_ne_zero.2 hb) (mul_ne_zero (by norm_num) (sinh_eta_ne hi))
  · refine ((gap_tendsto hi).const_mul (b:ℂ)).congr fun δ => ?_
    ring

/-! ### The functions F_ij and their derivatives in b -/

/-- ∂_b F_ij. -/
def FD (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (i j : ℤ) (b : ℝ) (δ : ℂ) : ℂ := deriv (fun b => FF α Z i j b δ) b

theorem FF_of_lt {i j : ℤ} (h : i < j) (b : ℝ) (δ : ℂ) : FF α Z i j b δ = Z (j - i).toNat b (δ + (i + j) * eta α) :=
  ite_eq_left h

theorem FF_of_ge {i j : ℤ} (h : ¬ i < j) (b : ℝ) (δ : ℂ) : FF α Z i j b δ = 0 := ite_eq_right h

theorem FD_of_ge {i j : ℤ} (h : ¬ i < j) (b : ℝ) (δ : ℂ) : FD α Z i j b δ = 0 := by
  unfold FD
  simp only [FF_of_ge h, deriv_const]

/-- F_{ij}(δ + 2η) = F_{i+1,j+1}(δ). -/
theorem FF_shift (i j : ℤ) (b : ℝ) (δ : ℂ) : FF α Z i j b (δ + 2 * eta α) = FF α Z (i+1) (j+1) b δ := by
  unfold FF
  rw [show (j + 1 - (i + 1)) = j - i by ring,
    show δ + 2 * eta α + (i + j) * eta α = δ + (((i+1 : ℤ) : ℂ) + ((j+1 : ℤ) : ℂ)) * eta α by push_cast; ring]
  simp only [add_lt_add_iff_right]

theorem FD_shift (i j : ℤ) (b : ℝ) (δ : ℂ) : FD α Z i j b (δ + 2 * eta α) = FD α Z (i+1) (j+1) b δ := by
  unfold FD
  simp only [FF_shift]

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

theorem FF_diff {i j : ℤ} (b : ℝ) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) : DifferentiableAt ℂ (FF α Z i j b) δ := by
  by_cases h : i < j
  · have h3 := hZ.holo b (d := (j - i).toNat) (by omega) ((dfd_iff h δ).2 ⟨h1, h2⟩)
    have e : FF α Z i j b = fun δ => Z (j - i).toNat b (δ + (i + j) * eta α) := funext fun δ => FF_of_lt h b δ
    rw [e]
    exact DifferentiableAt.comp (f := fun δ => δ + (i + j) * eta α) δ h3 (by fun_prop)
  · have e : FF α Z i j b = fun _ => 0 := funext fun δ => FF_of_ge h b δ
    rw [e]; exact differentiableAt_const _

theorem FD_diff {i j : ℤ} (b : ℝ) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) : DifferentiableAt ℂ (FD α Z i j b) δ := by
  by_cases h : i < j
  · have h3 := hZ.holo_deriv b (d := (j - i).toNat) (by omega) ((dfd_iff h δ).2 ⟨h1, h2⟩)
    have e : FD α Z i j b = fun δ => (fun y => deriv (fun b => Z (j - i).toNat b y) b) (δ + (i + j) * eta α) :=
      funext fun δ => by unfold FD; simp only [FF_of_lt h]
    rw [e]
    exact DifferentiableAt.comp (f := fun δ => δ + (i + j) * eta α) δ h3 (by fun_prop)
  · have e : FD α Z i j b = fun _ => 0 := funext fun δ => FD_of_ge h b δ
    rw [e]; exact differentiableAt_const _

theorem FF_an {i j : ℤ} (b : ℝ) {s : ℂ} (h1 : Reg α i s) (h2 : Reg α j s) : AnalyticAt ℂ (FF α Z i j b) s :=
  DifferentiableOn.analyticAt (s := {δ | Reg α i δ ∧ Reg α j δ})
    (fun _ h => (hZ.FF_diff b h.1 h.2).differentiableWithinAt) ((reg_nhds h1).and (reg_nhds h2))

theorem FD_an {i j : ℤ} (b : ℝ) {s : ℂ} (h1 : Reg α i s) (h2 : Reg α j s) : AnalyticAt ℂ (FD α Z i j b) s :=
  DifferentiableOn.analyticAt (s := {δ | Reg α i δ ∧ Reg α j δ})
    (fun _ h => (hZ.FD_diff b h.1 h.2).differentiableWithinAt) ((reg_nhds h1).and (reg_nhds h2))

theorem FF_deriv {i j : ℤ} (b : ℝ) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) :
    HasDerivAt (fun b => FF α Z i j b δ) (FD α Z i j b δ) b := by
  refine DifferentiableAt.hasDerivAt ?_
  by_cases h : i < j
  · have h3 := hZ.diff b (d := (j - i).toNat) (by omega) ((dfd_iff h δ).2 ⟨h1, h2⟩)
    simp only [FF_of_lt h]; exact h3
  · simp only [FF_of_ge h]; exact differentiableAt_const _

/-- F_{01} = exp(b f_+). -/
theorem FF_plus (b : ℝ) {δ : ℂ} (h0 : Reg α 0 δ) (h1 : Reg α 1 δ) :
    FF α Z 0 1 b δ = Complex.exp (b * fI α (δ + eta α)) := by
  have h := (dfd_iff (α := α) (by norm_num : (0:ℤ) < 1) δ).2 ⟨h0, h1⟩
  rw [FF_of_lt (by norm_num)]
  unfold Dfd at h
  have e : ((0:ℤ) + (1:ℤ) : ℂ) * eta α = eta α := by push_cast; ring
  rw [e] at h ⊢
  exact hZ.one b h

/-- F_{-1,0} = exp(b f_-). -/
theorem FF_minus (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h0 : Reg α 0 δ) :
    FF α Z (-1) 0 b δ = Complex.exp (b * fI α (δ - eta α)) := by
  have h := (dfd_iff (α := α) (by norm_num : (-1:ℤ) < 0) δ).2 ⟨h1, h0⟩
  rw [FF_of_lt (by norm_num)]
  unfold Dfd at h
  have e : δ + (((-1:ℤ):ℂ) + ((0:ℤ):ℂ)) * eta α = δ - eta α := by push_cast; ring
  rw [e] at h ⊢
  exact hZ.one b h

theorem FD_plus (b : ℝ) {δ : ℂ} (h0 : Reg α 0 δ) (h1 : Reg α 1 δ) :
    FD α Z 0 1 b δ = fI α (δ + eta α) * FF α Z 0 1 b δ := by
  have h2 : HasDerivAt (fun b : ℝ => Complex.exp (b * fI α (δ + eta α)))
      (Complex.exp (b * fI α (δ + eta α)) * (1 * fI α (δ + eta α))) b :=
    ((Complex.ofRealCLM.hasDerivAt (x := b)).mul_const _).cexp
  have e : (fun b => FF α Z 0 1 b δ) = fun b : ℝ => Complex.exp (b * fI α (δ + eta α)) :=
    funext fun b => hZ.FF_plus b h0 h1
  unfold FD
  rw [e, h2.deriv, hZ.FF_plus b h0 h1]; ring

theorem FD_minus (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h0 : Reg α 0 δ) :
    FD α Z (-1) 0 b δ = fI α (δ - eta α) * FF α Z (-1) 0 b δ := by
  have h2 : HasDerivAt (fun b : ℝ => Complex.exp (b * fI α (δ - eta α)))
      (Complex.exp (b * fI α (δ - eta α)) * (1 * fI α (δ - eta α))) b :=
    ((Complex.ofRealCLM.hasDerivAt (x := b)).mul_const _).cexp
  have e : (fun b => FF α Z (-1) 0 b δ) = fun b : ℝ => Complex.exp (b * fI α (δ - eta α)) :=
    funext fun b => hZ.FF_minus b h1 h0
  unfold FD
  rw [e, h2.deriv, hZ.FF_minus b h1 h0]; ring

/-- (6.9) for d ≥ 1; it is trivial for d = 1 because F_11 = 0. -/
theorem three {d : ℕ} (hd : 1 ≤ d) (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h2 : Reg α 0 δ) (h3 : Reg α 1 δ) (h4 : Reg α d δ) :
    FF α Z (-1) 1 b δ * FF α Z 0 d b δ = FF α Z (-1) d b δ * FF α Z 0 1 b δ + FF α Z 1 d b δ * FF α Z (-1) 0 b δ := by
  rcases hd.eq_or_lt with h | h
  · subst h
    rw [Nat.cast_one, FF_of_ge (i := 1) (j := 1) (by norm_num)]; ring
  · exact hZ.plucker b h ((dfd_iff (by norm_num) δ).2 ⟨h1, h3⟩) ((dfd_iff (by omega) δ).2 ⟨h2, h4⟩)
      ((dfd_iff (by omega) δ).2 ⟨h1, h4⟩) ((dfd_iff (by norm_num) δ).2 ⟨h2, h3⟩) ((dfd_iff (by omega) δ).2 ⟨h3, h4⟩)
      ((dfd_iff (by norm_num) δ).2 ⟨h1, h2⟩)

/-- The derivative of (6.9) in b. -/
theorem three_deriv {d : ℕ} (hd : 1 ≤ d) (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h2 : Reg α 0 δ) (h3 : Reg α 1 δ)
    (h4 : Reg α d δ) :
    FD α Z (-1) 1 b δ * FF α Z 0 d b δ + FF α Z (-1) 1 b δ * FD α Z 0 d b δ =
      (FD α Z (-1) d b δ + fI α (δ + eta α) * FF α Z (-1) d b δ) * FF α Z 0 1 b δ +
        (FD α Z 1 d b δ + fI α (δ - eta α) * FF α Z 1 d b δ) * FF α Z (-1) 0 b δ := by
  have e : (fun b => FF α Z (-1) 1 b δ * FF α Z 0 d b δ) =
      fun b => FF α Z (-1) d b δ * FF α Z 0 1 b δ + FF α Z 1 d b δ * FF α Z (-1) 0 b δ :=
    funext fun b => hZ.three hd b h1 h2 h3 h4
  have a := (hZ.FF_deriv b h1 h3).mul (hZ.FF_deriv b h2 h4)
  have c := ((hZ.FF_deriv b h1 h4).mul (hZ.FF_deriv b h2 h3)).add ((hZ.FF_deriv b h3 h4).mul (hZ.FF_deriv b h1 h2))
  have a' : HasDerivAt (fun b => FF α Z (-1) 1 b δ * FF α Z 0 d b δ) _ b := a
  rw [e] at a'
  have k := a'.unique c
  rw [hZ.FD_plus b h2 h3, hZ.FD_minus b h1 h2] at k
  linear_combination k

theorem plus_ne (b : ℝ) {δ : ℂ} (h0 : Reg α 0 δ) (h1 : Reg α 1 δ) : FF α Z 0 1 b δ ≠ 0 := by
  rw [hZ.FF_plus b h0 h1]; exact Complex.exp_ne_zero _

theorem minus_ne (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h0 : Reg α 0 δ) : FF α Z (-1) 0 b δ ≠ 0 := by
  rw [hZ.FF_minus b h1 h0]; exact Complex.exp_ne_zero _

/-- The Plücker relations for the indices 0, 1, v, d and -1, 0, v, d follow from (6.9). -/
theorem pair (b : ℝ) : ∀ v : ℕ, 1 ≤ v → ∀ d : ℕ, v < d → ∀ δ : ℂ, (∀ i : ℤ, -1 ≤ i → i ≤ d → Reg α i δ) →
    FF α Z 0 v b δ * FF α Z 1 d b δ - FF α Z 1 v b δ * FF α Z 0 d b δ = FF α Z 0 1 b δ * FF α Z v d b δ ∧
      FF α Z (-1) v b δ * FF α Z 0 d b δ - FF α Z 0 v b δ * FF α Z (-1) d b δ = FF α Z (-1) 0 b δ * FF α Z v d b δ := by
  intro v hv
  induction v, hv using Nat.le_induction with
  | base =>
    intro d hd δ hr
    have h1 := hr (-1) (by omega) (by omega)
    have h2 := hr 0 (by omega) (by omega)
    have h3 := hr 1 (by omega) (by omega)
    have h4 := hr d (by omega) le_rfl
    have a := hZ.three (by omega : 1 ≤ d) b h1 h2 h3 h4
    rw [Nat.cast_one, FF_of_ge (i := 1) (j := 1) (by norm_num)]
    exact ⟨by ring, by linear_combination a⟩
  | succ v hv ih =>
    intro d hd δ hr
    obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    have hr' : ∀ i : ℤ, -1 ≤ i → i ≤ d → Reg α i (δ + 2 * eta α) := fun i h1 h2 =>
      (reg_shift i δ).2 (hr (i+1) (by omega) (by push_cast; omega))
    have h1 := hr (-1) (by omega) (by omega)
    have h2 := hr 0 (by omega) (by omega)
    have h3 := hr 1 (by omega) (by push_cast; omega)
    have h4 := hr ((d+1 : ℕ) : ℤ) (by omega) le_rfl
    have h5 := hr ((v+1 : ℕ) : ℤ) (by omega) (by push_cast; omega)
    have k := (ih d (by omega) _ hr').2
    simp only [FF_shift] at k
    rw [show (-1 + 1 : ℤ) = 0 by norm_num, show (0 + 1 : ℤ) = 1 by norm_num] at k
    have k1 : FF α Z 0 ((v+1 : ℕ) : ℤ) b δ * FF α Z 1 ((d+1 : ℕ) : ℤ) b δ -
        FF α Z 1 ((v+1 : ℕ) : ℤ) b δ * FF α Z 0 ((d+1 : ℕ) : ℤ) b δ =
          FF α Z 0 1 b δ * FF α Z ((v+1 : ℕ) : ℤ) ((d+1 : ℕ) : ℤ) b δ := by
      push_cast; exact k
    refine ⟨k1, ?_⟩
    have a := hZ.three (by omega : 1 ≤ d + 1) b h1 h2 h3 h4
    have a' := hZ.three (by omega : 1 ≤ v + 1) b h1 h2 h3 h5
    refine mul_left_cancel₀ (hZ.plus_ne b h2 h3) ?_
    linear_combination FF α Z (-1) 0 b δ * k1 + FF α Z 0 ((v+1 : ℕ) : ℤ) b δ * a - FF α Z 0 ((d+1 : ℕ) : ℤ) b δ * a'

/-- The Plücker relation for -1, 1, v, d: the two linear polynomials in E for F_0d and F_0v are coprime. -/
theorem det {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) (b : ℝ) {δ : ℂ} (hr : ∀ i : ℤ, -1 ≤ i → i ≤ d → Reg α i δ) :
    FF α Z (-1) d b δ * FF α Z 1 v b δ - FF α Z 1 d b δ * FF α Z (-1) v b δ = -(FF α Z (-1) 1 b δ * FF α Z v d b δ) := by
  have h1 := hr (-1) (by omega) (by omega)
  have h2 := hr 0 (by omega) (by omega)
  have h3 := hr 1 (by omega) (by omega)
  have a := hZ.three (by omega : 1 ≤ d) b h1 h2 h3 (hr d (by omega) le_rfl)
  have a' := hZ.three hv b h1 h2 h3 (hr v (by omega) (by omega))
  have k := (hZ.pair b v hv d hd δ hr).1
  refine mul_left_cancel₀ (hZ.plus_ne b h2 h3) ?_
  linear_combination -(FF α Z 1 v b δ) * a + FF α Z 1 d b δ * a' - FF α Z (-1) 1 b δ * k

end Impurity

/-! ### Continuation in δ and nonvanishing -/

/-- The zeros of the endpoint factors of finitely many indices form a thin set. -/
theorem thin_regs (I : Finset ℤ) : Thin {δ | ¬ ∀ i ∈ I, Reg α i δ} := by
  induction I using Finset.induction_on with
  | empty => simpa using thin_empty
  | insert i I _ ih =>
    have e : {δ | ¬ ∀ j ∈ insert i I, Reg α j δ} = {δ | phiH (δ + 2 * i * eta α) = 0} ∪ {δ | ¬ ∀ j ∈ I, Reg α j δ} := by
      ext δ
      simp only [Finset.forall_mem_insert, not_and_or, mem_ofPred_eq, mem_union]
      exact or_congr_left not_not
    rw [e]; exact (thin_phiH _).union ih

/-- A function that is holomorphic where the endpoint factors of finitely many indices do not vanish, and that vanishes near one
point, vanishes at all these places. -/
theorem zero_of_near (I : Finset ℤ) {f : ℂ → ℂ} (hf : ∀ δ, (∀ i ∈ I, Reg α i δ) → DifferentiableAt ℂ f δ) {s : ℂ}
    (h : ∀ᶠ δ in 𝓝[≠] s, f δ = 0) {δ : ℂ} (hδ : ∀ i ∈ I, Reg α i δ) : f δ = 0 :=
  (thin_regs I).eq_zero_of_near (fun δ hδ => hf δ (not_not.1 hδ)) h (not_not.2 hδ)

theorem reg_two {i j : ℤ} {δ : ℂ} : (∀ k ∈ ({i, j} : Finset ℤ), Reg α k δ) ↔ Reg α i δ ∧ Reg α j δ := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

theorem reg_four {i j k l : ℤ} {δ : ℂ} : (∀ n ∈ ({i, j, k, l} : Finset ℤ), Reg α n δ) ↔
    Reg α i δ ∧ Reg α j δ ∧ Reg α k δ ∧ Reg α l δ := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

theorem tendsto_add (s a : ℂ) : Tendsto (fun δ => δ + a) (𝓝[≠] s) (𝓝[≠] (s + a)) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have h : Continuous fun δ : ℂ => δ + a := by fun_prop
    exact (h.tendsto s).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with δ h h1
    exact h (add_right_cancel h1)

/-- F_{ij}(δ) = F_{0,j-i}(δ + 2iη). -/
theorem FF_base {i j : ℤ} (h : i < j) (b : ℝ) (δ : ℂ) :
    FF α Z i j b δ = FF α Z 0 ((j - i).toNat : ℕ) b (δ + 2 * i * eta α) := by
  rw [FF_of_lt h, FF_of_lt (by omega), sub_zero, Int.toNat_natCast]
  congr 1
  rw [Int.cast_natCast, toNat_cast h, Int.cast_zero]
  ring

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

/-- F_{01} = E F_{-1,0}. -/
theorem plus_eq (b : ℝ) {δ : ℂ} (h1 : Reg α (-1) δ) (h2 : Reg α 0 δ) (h3 : Reg α 1 δ) :
    FF α Z 0 1 b δ = EI α b δ * FF α Z (-1) 0 b δ := by
  rw [hZ.FF_plus b h2 h3, hZ.FF_minus b h1 h2, EI, ← Complex.exp_add]
  congr 1; ring

/-- For b ≠ 0 no Z_d vanishes identically: by (6.9) and the transcendence of E this would descend to Z_1. -/
theorem not_zero (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) : ∀ d : ℕ, 1 ≤ d → ∀ s : ℂ,
    ¬ ∀ᶠ δ in 𝓝[≠] s, FF α Z 0 d b δ = 0 := by
  intro d hd
  induction d, hd using Nat.le_induction with
  | base =>
    intro s h
    obtain ⟨δ, h1, h2, h3⟩ := (h.and ((reg_near (α := α) 0 s).and (reg_near 1 s))).exists
    exact hZ.plus_ne b h2 h3 h1
  | succ d hd ih =>
    intro s h
    have hne : ((d+1 : ℕ) : ℤ) ≠ 0 := by omega
    have h1 : ∀ᶠ δ in 𝓝[≠] (0:ℂ), FF α Z 1 ((d+1 : ℕ) : ℤ) b δ + FF α Z (-1) ((d+1 : ℕ) : ℤ) b δ * EI α b δ +
        0 * EI α b δ ^ 2 = 0 := by
      filter_upwards [reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0,
        reg_near (α := α) ((d+1 : ℕ) : ℤ) 0] with δ r1 r2 r3 r4
      have k := hZ.three (by omega : 1 ≤ d + 1) b r1 r2 r3 r4
      have k0 : FF α Z 0 ((d+1 : ℕ) : ℤ) b δ = 0 := by
        refine zero_of_near {0, ((d+1 : ℕ) : ℤ)} (fun δ hδ => ?_) h (reg_two.2 ⟨r2, r4⟩)
        exact hZ.FF_diff b (reg_two.1 hδ).1 (reg_two.1 hδ).2
      rw [k0, hZ.plus_eq b r1 r2 r3] at k
      refine mul_left_cancel₀ (hZ.minus_ne b r1 r2) ?_
      linear_combination -k
    have h2 := transc_EI hi hb _ _ _ (hZ.FF_an b (reg_zero hi one_ne_zero) (reg_zero hi hne)).meromorphicAt
      (hZ.FF_an b (reg_zero hi (by norm_num)) (reg_zero hi hne)).meromorphicAt (MeromorphicAt.const 0 0) h1
    refine ih (2 * eta α) ?_
    have h3 := tendsto_add (2 * eta α) (-(2 * eta α))
    rw [add_neg_cancel] at h3
    filter_upwards [h3.eventually h2] with δ h4
    have h5 := FF_shift (α := α) (Z := Z) 0 d b (δ + -(2 * eta α))
    rw [neg_add_cancel_right] at h5
    rw [h5]
    exact_mod_cast h4.1

/-- At b = 0 the functions are the characters. -/
theorem FF_zero {i j : ℤ} (h : i < j) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) :
    FF α Z i j 0 δ = chi z (j - i).toNat := by
  rw [FF_of_lt h]
  exact hZ.zero (by omega) ((dfd_iff h δ).2 ⟨h1, h2⟩)

/-- Every F_ij, i < j, is different from zero in a punctured neighbourhood of each point where it is defined. -/
theorem ne_near (hi : Irrational α) (b : ℝ) {i j : ℤ} (h : i < j) {s : ℂ} (h1 : Reg α i s) (h2 : Reg α j s) :
    ∀ᶠ δ in 𝓝[≠] s, FF α Z i j b δ ≠ 0 := by
  by_cases hb : b = 0
  · subst hb
    filter_upwards [reg_near i s, reg_near j s] with δ r1 r2
    rw [hZ.FF_zero h r1 r2]
    exact Complex.ofReal_ne_zero.2 (chi_pos z (by omega)).ne'
  · refine ((hZ.FF_an b h1 h2).meromorphicAt.eventually_eq_zero_or_eventually_ne_zero).resolve_left fun h3 => ?_
    refine hZ.not_zero hi hb (j - i).toNat (by omega) (s + 2 * i * eta α) ?_
    have h4 := tendsto_add (s + 2 * i * eta α) (-(2 * i * eta α))
    rw [add_neg_cancel_right] at h4
    filter_upwards [h4.eventually h3] with δ h5
    rw [FF_base h, neg_add_cancel_right] at h5
    exact h5

end Impurity

/-! ### The stationarity relation (6.12) and the descent -/

/-- (6.12) multiplied out: ∂_b log F_{-1,d} + f_+ = ∂_b log F_{1,d} + f_-. -/
def Stat (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (d : ℤ) (b : ℝ) (δ : ℂ) : Prop :=
  FD α Z (-1) d b δ * FF α Z 1 d b δ - FF α Z (-1) d b δ * FD α Z 1 d b δ +
    (fI α (δ + eta α) - fI α (δ - eta α)) * (FF α Z (-1) d b δ * FF α Z 1 d b δ) = 0

/-- The algebra of a logarithmic derivative that is a quotient of polynomials in E. -/
theorem log_alg {U U' x x' y y' p p' q q' a a' s s' g g' e E H : ℂ} (he : e ≠ 0) (h1 : U * x = p * (E * e) + q * e)
    (h2 : U * y = a * (E * e) + s * e) (h3 : U' * x + U * x' = (p' + g * p) * (E * e) + (q' + g' * q) * e)
    (h4 : U' * y + U * y' = (a' + g * a) * (E * e) + (s' + g' * s) * e) (h : x' * y - x * y' = H * (x * y)) :
    ((U * (p' + g * p) - U' * p) * E + (U * (q' + g' * q) - U' * q)) * (a * E + s) -
        (p * E + q) * ((U * (a' + g * a) - U' * a) * E + (U * (s' + g' * s) - U' * s)) =
      U * H * ((p * E + q) * (a * E + s)) := by
  have a1 : ((U * (p' + g * p) - U' * p) * E + (U * (q' + g' * q) - U' * q)) * e = U ^ 2 * x' := by
    linear_combination (-U) * h3 + U' * h1
  have a2 : ((U * (a' + g * a) - U' * a) * E + (U * (s' + g' * s) - U' * s)) * e = U ^ 2 * y' := by
    linear_combination (-U) * h4 + U' * h2
  have b1 : (p * E + q) * e = U * x := by linear_combination -h1
  have b2 : (a * E + s) * e = U * y := by linear_combination -h2
  generalize (U * (p' + g * p) - U' * p) * E + (U * (q' + g' * q) - U' * q) = L at a1 ⊢
  generalize (U * (a' + g * a) - U' * a) * E + (U * (s' + g' * s) - U' * s) = L' at a2 ⊢
  generalize p * E + q = M at b1 ⊢
  generalize a * E + s = M' at b2 ⊢
  refine mul_left_cancel₀ (pow_ne_zero 2 he) ?_
  linear_combination (M' * e) * a1 + U ^ 2 * x' * b2 - (M * e) * a2 - U ^ 2 * y' * b1 -
    U * H * ((M' * e) * b1 + U * x * b2) + U ^ 3 * h

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

/-- If ∂_b log(F_{0d}/F_{0v}) is meromorphic at zero for some 1 ≤ v < d and b ≠ 0, then (6.12) holds for d. -/
theorem stat_of_log (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) {H : ℂ → ℂ}
    (hH : MeromorphicAt H 0) (h : ∀ᶠ δ in 𝓝[≠] 0, FD α Z 0 d b δ * FF α Z 0 v b δ - FF α Z 0 d b δ * FD α Z 0 v b δ =
      H δ * (FF α Z 0 d b δ * FF α Z 0 v b δ)) : ∀ᶠ δ in 𝓝[≠] 0, Stat α Z d b δ := by
  have n1 : (-1 : ℤ) ≠ 0 := by norm_num
  have n2 : (1 : ℤ) ≠ 0 := one_ne_zero
  have n3 : (d : ℤ) ≠ 0 := by omega
  have n4 : (v : ℤ) ≠ 0 := by omega
  have mF : ∀ {i j : ℤ}, i ≠ 0 → j ≠ 0 → MeromorphicAt (FF α Z i j b) 0 := fun h1 h2 =>
    (hZ.FF_an b (reg_zero hi h1) (reg_zero hi h2)).meromorphicAt
  have mD : ∀ {i j : ℤ}, i ≠ 0 → j ≠ 0 → MeromorphicAt (FD α Z i j b) 0 := fun h1 h2 =>
    (hZ.FD_an b (reg_zero hi h1) (reg_zero hi h2)).meromorphicAt
  have mp : MeromorphicAt (fun δ => fI α (δ + eta α)) 0 := mero_fI α _ _
  have mm : MeromorphicAt (fun δ => fI α (δ - eta α)) 0 := by simpa only [sub_eq_add_neg] using mero_fI α (-eta α) 0
  have k := (transc_EI hi hb).wronskian (mF n1 n3) (mF n2 n3)
    (((mF n1 n2).mul ((mD n1 n3).add (mp.mul (mF n1 n3)))).sub ((mD n1 n2).mul (mF n1 n3)))
    (((mF n1 n2).mul ((mD n2 n3).add (mm.mul (mF n2 n3)))).sub ((mD n1 n2).mul (mF n2 n3)))
    (mF n1 n4) (mF n2 n4)
    (((mF n1 n2).mul ((mD n1 n4).add (mp.mul (mF n1 n4)))).sub ((mD n1 n2).mul (mF n1 n4)))
    (((mF n1 n2).mul ((mD n2 n4).add (mm.mul (mF n2 n4)))).sub ((mD n1 n2).mul (mF n2 n4)))
    ((mF n1 n2).mul hH) (by
      filter_upwards [h, reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0, reg_near (α := α) d 0,
        reg_near (α := α) v 0] with δ h1 r1 r2 r3 r4 r5
      have a1 := hZ.three (by omega : 1 ≤ d) b r1 r2 r3 r4
      have a2 := hZ.three hv b r1 r2 r3 r5
      have a3 := hZ.three_deriv (by omega : 1 ≤ d) b r1 r2 r3 r4
      have a4 := hZ.three_deriv hv b r1 r2 r3 r5
      rw [hZ.plus_eq b r1 r2 r3] at a1 a2 a3 a4
      exact log_alg (hZ.minus_ne b r1 r2) a1 a2 a3 a4 h1)
  have hr : ∀ᶠ δ in 𝓝[≠] (0:ℂ), ∀ i ∈ Finset.Icc (-1 : ℤ) d, Reg α i δ :=
    (Finset.eventually_all _).2 fun i _ => reg_near i 0
  filter_upwards [k, hr, hZ.ne_near hi b (by norm_num : (-1:ℤ) < 1) (reg_zero hi n1) (reg_zero hi n2),
    hZ.ne_near hi b (by omega : (v:ℤ) < d) (reg_zero hi n4) (reg_zero hi n3)] with δ k1 r u1 u2
  have a := hZ.det hv hd b (δ := δ) fun i h1 h2 => r i (Finset.mem_Icc.2 ⟨h1, h2⟩)
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply] at k1
  rw [a] at k1
  have k3 : FF α Z (-1) 1 b δ * FF α Z v d b δ * FF α Z (-1) 1 b δ ≠ 0 := mul_ne_zero (mul_ne_zero u1 u2) u1
  unfold Stat
  refine mul_left_cancel₀ k3 ?_
  linear_combination -k1

/-- (6.12) extends from a neighbourhood of one point to the whole plane without the zeros of the endpoint factors. -/
theorem stat_everywhere {d : ℤ} {b : ℝ} {s : ℂ} (h : ∀ᶠ δ in 𝓝[≠] s, Stat α Z d b δ) {δ : ℂ} (h1 : Reg α (-1) δ)
    (h2 : Reg α 0 δ) (h3 : Reg α 1 δ) (h4 : Reg α d δ) : Stat α Z d b δ := by
  refine zero_of_near {-1, 0, 1, d} (fun δ hδ => ?_) h (reg_four.2 ⟨h1, h2, h3, h4⟩)
  obtain ⟨r1, r2, r3, r4⟩ := reg_four.1 hδ
  have a1 : DifferentiableAt ℂ (fun δ => fI α (δ + eta α)) δ := by
    refine DifferentiableAt.comp (f := fun δ => δ + eta α) δ (diff_fI ?_ ?_) (by fun_prop)
    · unfold Reg at r3; convert r3 using 2; push_cast; ring
    · unfold Reg at r2; convert r2 using 2; push_cast; ring
  have a2 : DifferentiableAt ℂ (fun δ => fI α (δ - eta α)) δ := by
    refine DifferentiableAt.comp (f := fun δ => δ - eta α) δ (diff_fI ?_ ?_) (by fun_prop)
    · unfold Reg at r2; convert r2 using 2; push_cast; ring
    · unfold Reg at r1; convert r1 using 2; push_cast; ring
  exact (((hZ.FD_diff b r1 r4).mul (hZ.FF_diff b r3 r4)).sub ((hZ.FF_diff b r1 r4).mul (hZ.FD_diff b r3 r4))).add
    ((a1.sub a2).mul ((hZ.FF_diff b r1 r4).mul (hZ.FF_diff b r3 r4)))

/-- The descent: (6.12) for d + 1, continued to δ = -2η, says that ∂_b log F_{0,d} is meromorphic at zero, and this gives
(6.12) for d. -/
theorem descend (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d)
    (h : ∀ᶠ δ in 𝓝[≠] 0, Stat α Z ((d+1 : ℕ) : ℤ) b δ) : ∀ᶠ δ in 𝓝[≠] 0, Stat α Z d b δ := by
  have n1 : (-2 : ℤ) ≠ 0 := by norm_num
  have n2 : (d : ℤ) ≠ 0 := by omega
  refine hZ.stat_of_log hi hb (v := 1) le_rfl (by omega) (H := fun ε => FD α Z (-2) d b ε / FF α Z (-2) d b ε +
    fI α (ε + -eta α) - fI α (ε + -(3 * eta α)) - fI α (ε + eta α)) ?_ ?_
  · exact ((((hZ.FD_an b (reg_zero hi n1) (reg_zero hi n2)).meromorphicAt.div
      (hZ.FF_an b (reg_zero hi n1) (reg_zero hi n2)).meromorphicAt).add (mero_fI α _ _)).sub (mero_fI α _ _)).sub
        (mero_fI α _ _)
  · filter_upwards [reg_near (α := α) (-2) 0, reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0,
      reg_near (α := α) d 0, hZ.ne_near hi b (by omega : (-2:ℤ) < d) (reg_zero hi n1) (reg_zero hi n2)]
      with ε r1 r2 r3 r4 r5 u
    have sh : ∀ i j : ℤ, j = i + 1 → Reg α i ε → Reg α j (ε + -(2 * eta α)) := fun i j hj h => by
      rw [hj]; exact (reg_shift i _).1 (by rwa [neg_add_cancel_right])
    have sF : ∀ i j i' j' : ℤ, i' = i + 1 → j' = j + 1 → FF α Z i' j' b (ε + -(2 * eta α)) = FF α Z i j b ε :=
      fun i j i' j' h1 h2 => by rw [h1, h2, ← FF_shift, neg_add_cancel_right]
    have sD : ∀ i j i' j' : ℤ, i' = i + 1 → j' = j + 1 → FD α Z i' j' b (ε + -(2 * eta α)) = FD α Z i j b ε :=
      fun i j i' j' h1 h2 => by rw [h1, h2, ← FD_shift, neg_add_cancel_right]
    have k := hZ.stat_everywhere h (sh (-2) (-1) (by norm_num) r1) (sh (-1) 0 (by norm_num) r2) (sh 0 1 (by norm_num) r3)
      (sh d _ (by push_cast; ring) r5)
    unfold Stat at k
    rw [sF (-2) d (-1) _ (by norm_num) (by push_cast; ring), sD (-2) d (-1) _ (by norm_num) (by push_cast; ring),
      sF 0 d 1 _ (by norm_num) (by push_cast; ring), sD 0 d 1 _ (by norm_num) (by push_cast; ring),
      show ε + -(2 * eta α) + eta α = ε + -eta α by ring, show ε + -(2 * eta α) - eta α = ε + -(3 * eta α) by ring] at k
    rw [Nat.cast_one, hZ.FD_plus b r3 r4]
    generalize fI α (ε + -eta α) = f₁ at k ⊢
    generalize fI α (ε + -(3 * eta α)) = f₂ at k ⊢
    generalize fI α (ε + eta α) = f₃ at k ⊢
    field_simp
    linear_combination (-(FF α Z 0 1 b ε)) * k

/-- Repeated descent from d to 2. -/
theorem descend_two (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) {d : ℕ} (hd : 2 ≤ d) :
    (∀ᶠ δ in 𝓝[≠] 0, Stat α Z d b δ) → ∀ᶠ δ in 𝓝[≠] 0, Stat α Z 2 b δ := by
  induction d, hd using Nat.le_induction with
  | base => exact fun h => h
  | succ d hd ih => exact fun h => ih (hZ.descend hi hb hd h)

end Impurity

/-! ### The rows of the table -/

/-- The numerator of (6.11) as a function of δ = ξ - (u+2v)η. -/
def NN (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (u v : ℕ) (b : ℝ) (δ : ℂ) : ℂ :=
  FF α Z v ((u + v : ℕ) : ℤ) b δ * FF α Z 0 ((u + 2 * v : ℕ) : ℤ) b δ

/-- The denominator of (6.11) as a function of δ = ξ - (u+2v)η. -/
def DD (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (u v : ℕ) (b : ℝ) (δ : ℂ) : ℂ :=
  FF α Z ((u + v : ℕ) : ℤ) ((u + 2 * v : ℕ) : ℤ) b δ * FF α Z 0 v b δ

/-- The Wronskian of the numerator and the denominator of (6.11) in the variable b. -/
def WW (α : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (u v : ℕ) (b : ℝ) (δ : ℂ) : ℂ :=
  (FD α Z v ((u + v : ℕ) : ℤ) b δ * FF α Z 0 ((u + 2 * v : ℕ) : ℤ) b δ +
      FF α Z v ((u + v : ℕ) : ℤ) b δ * FD α Z 0 ((u + 2 * v : ℕ) : ℤ) b δ) * DD α Z u v b δ -
    NN α Z u v b δ * (FD α Z ((u + v : ℕ) : ℤ) ((u + 2 * v : ℕ) : ℤ) b δ * FF α Z 0 v b δ +
      FF α Z ((u + v : ℕ) : ℤ) ((u + 2 * v : ℕ) : ℤ) b δ * FD α Z 0 v b δ)

/-- The four endpoint factors of the row are different from zero at δ. -/
def RegR (α : ℝ) (u v : ℕ) (δ : ℂ) : Prop :=
  Reg α 0 δ ∧ Reg α v δ ∧ Reg α ((u + v : ℕ) : ℤ) δ ∧ Reg α ((u + 2 * v : ℕ) : ℤ) δ

/-- The shift iφ_u - (u+2v)η of row j. -/
def sft (α : ℝ) (j : ℕ) : ℂ := phU α j * Complex.I - ((row α j).u + 2 * (row α j).v) * eta α

/-- At real rapidities all endpoint factors of all rows are different from zero. -/
theorem regR_real (hi : Irrational α) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) : RegR α (row α j).u (row α j).v (x + sft α j) := by
  have hu := u_pos α j hj
  have hv := v_pos α j
  obtain ⟨m, hm⟩ := (phases_int α j).1
  have k : ∀ i : ℤ, 2 * i ≠ (row α j).u + 2 * (row α j).v → Reg α i (x + sft α j) := fun i h => by
    have h1 := reg_of hi x m (n := -((row α j).u + 2 * (row α j).v)) (i := i) (by omega)
    unfold sft
    rw [hm]
    convert h1 using 1
    push_cast; ring
  exact ⟨k _ (by omega), k _ (by omega), k _ (by push_cast; omega), k _ (by push_cast; omega)⟩

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

/-- (6.11) in terms of the functions F_ij. -/
theorem row_eq {j : ℕ} (hj : 1 ≤ j) (b x : ℝ) : (Real.exp (lE α b z j x) : ℂ) *
    DD α Z (row α j).u (row α j).v b (x + sft α j) = NN α Z (row α j).u (row α j).v b (x + sft α j) := by
  have hu := u_pos α j hj
  have hv := v_pos α j
  have h := hZ.ratio j b x hj
  unfold DD NN
  rw [FF_of_lt (by push_cast; omega), FF_of_lt (by omega), FF_of_lt (by push_cast; omega), FF_of_lt (by push_cast; omega)]
  rw [show ((((row α j).u + 2 * (row α j).v : ℕ) : ℤ) - (((row α j).u + (row α j).v : ℕ) : ℤ)).toNat = (row α j).v by omega,
    show (((row α j).v : ℤ) - 0).toNat = (row α j).v by omega,
    show ((((row α j).u + (row α j).v : ℕ) : ℤ) - ((row α j).v : ℤ)).toNat = (row α j).u by omega,
    show ((((row α j).u + 2 * (row α j).v : ℕ) : ℤ) - 0).toNat = (row α j).u + 2 * (row α j).v by omega]
  convert h using 3
  · congr 1; unfold sft; push_cast; ring
  · congr 1; unfold sft; push_cast; ring
  · unfold sft; push_cast; ring
  · unfold sft; push_cast; ring

/-- The derivative of (6.11) in b. -/
theorem row_deriv (hi : Irrational α) {j : ℕ} (hj : 1 ≤ j) {b x l' : ℝ} (hl : HasDerivAt (fun b => lE α b z j x) l' b) :
    WW α Z (row α j).u (row α j).v b (x + sft α j) =
      l' * (NN α Z (row α j).u (row α j).v b (x + sft α j) * DD α Z (row α j).u (row α j).v b (x + sft α j)) := by
  obtain ⟨r1, r2, r3, r4⟩ := regR_real hi hj x
  have e : (fun b : ℝ => (Real.exp (lE α b z j x) : ℂ) * DD α Z (row α j).u (row α j).v b (x + sft α j)) =
      fun b => NN α Z (row α j).u (row α j).v b (x + sft α j) := funext fun b => hZ.row_eq hj b x
  have a1 := (hl.exp.ofReal_comp).mul ((hZ.FF_deriv b r3 r4).mul (hZ.FF_deriv b r1 r2))
  have a2 := (hZ.FF_deriv b r2 r3).mul (hZ.FF_deriv b r1 r4)
  have a3 : HasDerivAt (fun b : ℝ => (Real.exp (lE α b z j x) : ℂ) * DD α Z (row α j).u (row α j).v b (x + sft α j)) _ b := a1
  rw [e] at a3
  have a4 := a3.unique a2
  have a5 := hZ.row_eq hj b x
  unfold WW
  rw [← a4, ← a5]
  unfold DD
  simp only [Pi.mul_apply]
  push_cast
  ring

/-- For the first row (6.12) at d = 2 says ∂_b l_1 = 0. -/
theorem stat_two (hi : Irrational α) {b : ℝ} (h : ∀ᶠ δ in 𝓝[≠] 0, Stat α Z 2 b δ) {x l' : ℝ}
    (hl : HasDerivAt (fun b => lE α b z 1 x) l' b) : l' = 0 := by
  have k : WW α Z 1 1 b (x + sft α 1) = l' * (NN α Z 1 1 b (x + sft α 1) * DD α Z 1 1 b (x + sft α 1)) :=
    hZ.row_deriv hi le_rfl hl
  have k0 : (Real.exp (lE α b z 1 x) : ℂ) * DD α Z 1 1 b (x + sft α 1) = NN α Z 1 1 b (x + sft α 1) :=
    hZ.row_eq le_rfl b x
  have hr : RegR α 1 1 (x + sft α 1) := regR_real hi le_rfl x
  generalize (x + sft α 1 : ℂ) = δ at k k0 hr
  obtain ⟨r0, r1, r2, r3⟩ := hr
  have q0 : Reg α (-1) (δ + 2 * eta α) := (reg_shift _ δ).2 r0
  have q1 : Reg α 0 (δ + 2 * eta α) := (reg_shift _ δ).2 r1
  have q2 : Reg α 1 (δ + 2 * eta α) := (reg_shift _ δ).2 r2
  have q3 : Reg α 2 (δ + 2 * eta α) := (reg_shift _ δ).2 r3
  have s := hZ.stat_everywhere h q0 q1 q2 q3
  have a1 := hZ.FD_plus b q1 q2
  have a2 := hZ.FD_minus b q0 q1
  have n1 := hZ.plus_ne b q1 q2
  have n2 := hZ.minus_ne b q0 q1
  have n3 : FF α Z 1 2 b (δ + 2 * eta α) ≠ 0 := by
    have h1 := hZ.plus_ne b (δ := δ + 2 * eta α + 2 * eta α) ((reg_shift _ _).2 q2) ((reg_shift _ _).2 q3)
    rw [FF_shift] at h1
    exact h1
  unfold Stat at s
  have e1 : DD α Z 1 1 b δ = FF α Z 1 2 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α) := by
    rw [FF_shift, FF_shift]; rfl
  have e2 : NN α Z 1 1 b δ = FF α Z 0 1 b (δ + 2 * eta α) * FF α Z (-1) 2 b (δ + 2 * eta α) := by
    rw [FF_shift, FF_shift]; rfl
  have e3 : WW α Z 1 1 b δ = (FD α Z 0 1 b (δ + 2 * eta α) * FF α Z (-1) 2 b (δ + 2 * eta α) +
        FF α Z 0 1 b (δ + 2 * eta α) * FD α Z (-1) 2 b (δ + 2 * eta α)) *
          (FF α Z 1 2 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α)) -
      FF α Z 0 1 b (δ + 2 * eta α) * FF α Z (-1) 2 b (δ + 2 * eta α) *
        (FD α Z 1 2 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α) +
          FF α Z 1 2 b (δ + 2 * eta α) * FD α Z (-1) 0 b (δ + 2 * eta α)) := by
    rw [← e1, ← e2]; simp only [FF_shift, FD_shift]; rfl
  rw [e1, e2] at k k0
  rw [e3, a1, a2, ← k0] at k
  have n4 : (Real.exp (lE α b z 1 x) : ℂ) * (FF α Z 1 2 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α)) *
      (FF α Z 1 2 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne') (mul_ne_zero n3 n2)) (mul_ne_zero n3 n2)
  refine Complex.ofReal_eq_zero.1 ((mul_eq_zero.1 ?_).resolve_right n4)
  rw [← k, k0]
  linear_combination (FF α Z 0 1 b (δ + 2 * eta α) * FF α Z (-1) 0 b (δ + 2 * eta α)) * s

/-- For b ≠ 0 the logarithmic derivative ∂_b log(F_{0d}/F_{0v}), 1 ≤ v < d, is not meromorphic at δ = 0. -/
theorem no_log (hi : Irrational α) {b : ℝ} (hb : b ≠ 0) {x l' : ℝ} (hl : HasDerivAt (fun b => lE α b z 1 x) l' b)
    (hl' : l' ≠ 0) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) {H : ℂ → ℂ} (hH : MeromorphicAt H 0) :
    ¬ ∀ᶠ δ in 𝓝[≠] 0, FD α Z 0 d b δ * FF α Z 0 v b δ - FF α Z 0 d b δ * FD α Z 0 v b δ =
      H δ * (FF α Z 0 d b δ * FF α Z 0 v b δ) := fun h =>
  hl' (hZ.stat_two hi (hZ.descend_two hi hb (by omega) (hZ.stat_of_log hi hb hv hd hH h)) hl)

end Impurity

/-- χ_{d+1} χ_v - χ_{v+1} χ_d = -χ_{d-v}. -/
theorem chi_cross (z : ℝ) {v d : ℕ} (h : v ≤ d) :
    chi z (d+1) * chi z v - chi z (v+1) * chi z d = -chi z (d - v) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold chi
  split_ifs with hz
  · push_cast; ring
  · have hs := sinh_half_ne hz
    have e1 : ((v + n + 1 : ℕ) : ℝ) * z / 2 = (v * z / 2 + n * z / 2) + z / 2 := by push_cast; ring
    have e2 : ((v + n : ℕ) : ℝ) * z / 2 = v * z / 2 + n * z / 2 := by push_cast; ring
    have e3 : ((v + 1 : ℕ) : ℝ) * z / 2 = v * z / 2 + z / 2 := by push_cast; ring
    rw [e1, e2, e3, Real.sinh_add (v * z / 2 + n * z / 2), Real.sinh_add (v * z / 2) (z / 2), Real.sinh_add (v * z / 2),
      Real.cosh_add (v * z / 2)]
    have c1 := Real.cosh_sq (v * z / 2)
    generalize Real.sinh (z / 2) = s at hs ⊢
    generalize Real.cosh (z / 2) = c
    generalize Real.sinh (n * z / 2) = s₁
    generalize Real.cosh (n * z / 2) = c₁
    generalize Real.sinh (v * z / 2) = s₂ at c1 ⊢
    generalize Real.cosh (v * z / 2) = c₂ at c1 ⊢
    field_simp
    linear_combination (-(s₁ * s)) * c1

/-- χ_{d-1} χ_v - χ_{v-1} χ_d = χ_{d-v}. -/
theorem chi_cross' (z : ℝ) {v d : ℕ} (hv : 1 ≤ v) (h : v ≤ d) :
    chi z (d-1) * chi z v - chi z (v-1) * chi z d = chi z (d - v) := by
  obtain ⟨v, rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have k := chi_cross z (v := v) (d := d) (by omega)
  rw [Nat.add_sub_cancel, Nat.add_sub_cancel, Nat.add_sub_add_right]
  linear_combination -k

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

/-- At b = 0 the function ∂_b log(F_{0d}/F_{0v}), 1 ≤ v < d, has a pole at δ = 0. -/
theorem no_log_zero (hi : Irrational α) {v d : ℕ} (hv : 1 ≤ v) (hd : v < d) {H : ℂ → ℂ} (hH : ContinuousAt H 0) :
    ¬ ∀ᶠ δ in 𝓝[≠] 0, FD α Z 0 d 0 δ * FF α Z 0 v 0 δ - FF α Z 0 d 0 δ * FD α Z 0 v 0 δ =
      H δ * (FF α Z 0 d 0 δ * FF α Z 0 v 0 δ) := fun h => by
  have n1 : (-1 : ℤ) ≠ 0 := by norm_num
  have n2 : (1 : ℤ) ≠ 0 := one_ne_zero
  have cD : ∀ {i j : ℤ}, i ≠ 0 → j ≠ 0 → ContinuousAt (FD α Z i j 0) 0 := fun h1 h2 =>
    (hZ.FD_an 0 (reg_zero hi h1) (reg_zero hi h2)).continuousAt
  -- the first order of (6.9) at b = 0
  have first : ∀ i : ℕ, 1 ≤ i → ∀ᶠ δ in 𝓝[≠] (0:ℂ), chi z 2 * FD α Z 0 i 0 δ =
      FD α Z (-1) i 0 δ + FD α Z 1 i 0 δ - FD α Z (-1) 1 0 δ * chi z i +
        fI α (δ + eta α) * chi z (i+1) + fI α (δ - eta α) * chi z (i-1) := fun i hi1 => by
    filter_upwards [reg_near (α := α) (-1) 0, reg_near (α := α) 0 0, reg_near (α := α) 1 0, reg_near (α := α) i 0]
      with δ r1 r2 r3 r4
    have k := hZ.three_deriv hi1 0 r1 r2 r3 r4
    have k1 : FF α Z 1 i 0 δ = chi z (i-1) := by
      rcases hi1.eq_or_lt with h1 | h1
      · subst h1
        rw [FF_of_ge (by norm_num), Nat.sub_self, chi_zero, Complex.ofReal_zero]
      · rw [hZ.FF_zero (by omega) r3 r4, show ((i:ℤ) - 1).toNat = i - 1 by omega]
    rw [k1, hZ.FF_zero (by norm_num) r1 r3, hZ.FF_zero (by omega) r2 r4, hZ.FF_zero (by omega) r1 r4,
      hZ.FF_zero (by norm_num) r2 r3, hZ.FF_zero (by norm_num) r1 r2, show ((1:ℤ) - -1).toNat = 2 by norm_num,
      show ((i:ℤ) - 0).toNat = i by omega, show ((i:ℤ) - -1).toNat = i + 1 by omega,
      show ((1:ℤ) - 0).toNat = 1 by norm_num, show ((0:ℤ) - -1).toNat = 1 by norm_num, chi_one, Complex.ofReal_one] at k
    linear_combination k
  set R : ℂ → ℂ := fun δ => chi z v * (FD α Z (-1) d 0 δ + FD α Z 1 d 0 δ - FD α Z (-1) 1 0 δ * chi z d) -
    chi z d * (FD α Z (-1) v 0 δ + FD α Z 1 v 0 δ - FD α Z (-1) 1 0 δ * chi z v) with hR
  have nd : (d : ℤ) ≠ 0 := by omega
  have nv : (v : ℤ) ≠ 0 := by omega
  have cR : ContinuousAt R 0 :=
    (continuousAt_const.mul (((cD n1 nd).add (cD n2 nd)).sub ((cD n1 n2).mul continuousAt_const))).sub
      (continuousAt_const.mul (((cD n1 nv).add (cD n2 nv)).sub ((cD n1 n2).mul continuousAt_const)))
  -- the regular side, multiplied by δ, tends to zero
  have l1 : Tendsto (fun δ => δ * (chi z 2 * H δ * (chi z d * chi z v) - R δ)) (𝓝[≠] 0) (𝓝 0) := by
    have h1 : ContinuousAt (fun δ => δ * (chi z 2 * H δ * (chi z d * chi z v) - R δ)) 0 :=
      continuousAt_id.mul (((continuousAt_const.mul hH).mul continuousAt_const).sub cR)
    have h2 := h1.tendsto
    simp only [zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have l2 := (gap_tendsto hi).const_mul (-(chi z (d - v) : ℂ))
  have e : (fun δ => δ * (chi z 2 * H δ * (chi z d * chi z v) - R δ)) =ᶠ[𝓝[≠] 0]
      fun δ => -(chi z (d - v) : ℂ) * (δ * (fI α (δ + eta α) - fI α (δ - eta α))) := by
    filter_upwards [h, first d (by omega), first v hv, reg_near (α := α) 0 0, reg_near (α := α) d 0,
      reg_near (α := α) v 0] with δ h1 h2 h3 r1 r2 r3
    rw [hZ.FF_zero (by omega) r1 r2, hZ.FF_zero (by omega) r1 r3, show ((d:ℤ) - 0).toNat = d by omega,
      show ((v:ℤ) - 0).toNat = v by omega] at h1
    have c1 := congrArg (Complex.ofReal) (chi_cross z hd.le)
    have c2 := congrArg (Complex.ofReal) (chi_cross' z hv hd.le)
    push_cast at c1 c2
    rw [hR]
    linear_combination (-(δ * chi z 2)) * h1 + δ * chi z v * h2 - δ * chi z d * h3 + δ * fI α (δ + eta α) * c1 +
      δ * fI α (δ - eta α) * c2
  have k := tendsto_nhds_unique l1 (l2.congr' e.symm)
  exact mul_ne_zero (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (chi_pos z (by omega)).ne'))
    (mul_ne_zero (by norm_num) (sinh_eta_ne hi)) k.symm

end Impurity

/-! ### Two rows -/

/-- Translates of thin sets are thin. -/
theorem Thin.shift {S : Set ℂ} (hS : Thin S) (a : ℂ) : Thin {w | w + a ∈ S} := by
  have hc : Continuous fun w : ℂ => w + a := by fun_prop
  exact ⟨hS.closed.preimage hc, hS.countable.preimage_of_injOn (add_left_injective a).injOn, fun s =>
    (tendsto_add s a).eventually (hS.iso (s + a))⟩

/-- An identity f'(x+a') g(x+a) = c f(x+a) g'(x+a') at real points x that accumulate at one point holds at all complex points
where the four functions are holomorphic. -/
theorem ident_shift {S S' : Set ℂ} (hS : Thin S) (hS' : Thin S') {f g f' g' : ℂ → ℂ}
    (hf : ∀ δ, δ ∉ S → DifferentiableAt ℂ f δ) (hg : ∀ δ, δ ∉ S → DifferentiableAt ℂ g δ)
    (hf' : ∀ δ, δ ∉ S' → DifferentiableAt ℂ f' δ) (hg' : ∀ δ, δ ∉ S' → DifferentiableAt ℂ g' δ) {a a' : ℂ} (c : ℂ) {x₀ : ℝ}
    (h0 : (x₀ + a : ℂ) ∉ S) (h0' : (x₀ + a' : ℂ) ∉ S')
    (h : ∃ᶠ x : ℝ in 𝓝[≠] x₀, f' (x + a') * g (x + a) = c * (f (x + a) * g' (x + a'))) {w : ℂ} (h1 : w + a ∉ S)
    (h1' : w + a' ∉ S') : f' (w + a') * g (w + a) = c * (f (w + a) * g' (w + a')) := by
  have h2 : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] x₀) (𝓝[≠] (x₀:ℂ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(Complex.continuous_ofReal.tendsto x₀).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx h3
    exact hx (Complex.ofReal_injective h3)
  have cp : ∀ {F : ℂ → ℂ} {b w : ℂ}, DifferentiableAt ℂ F (w + b) → DifferentiableAt ℂ (fun w => F (w + b)) w :=
    fun {F b w} h => DifferentiableAt.comp (f := fun w => w + b) w h (by fun_prop)
  have k := ((hS.shift a).union (hS'.shift a')).eq_zero
    (f := fun w => f' (w + a') * g (w + a) - c * (f (w + a) * g' (w + a')))
    (fun w hw => by
      have q1 : w + a ∉ S := fun h => hw (Or.inl h)
      have q2 : w + a' ∉ S' := fun h => hw (Or.inr h)
      exact ((cp (hf' _ q2)).mul (cp (hg _ q1))).sub (((cp (hf _ q1)).mul (cp (hg' _ q2))).const_mul c))
    (s := x₀) (fun h => h.elim h0 h0') (h2.frequently (h.mono fun x hx => sub_eq_zero.2 hx)) (δ := w)
    (fun h => h.elim h1 h1')
  exact sub_eq_zero.1 k

theorem regR_iff {u v : ℕ} {δ : ℂ} :
    RegR α u v δ ↔ ∀ n ∈ ({0, (v : ℤ), ((u + v : ℕ) : ℤ), ((u + 2 * v : ℕ) : ℤ)} : Finset ℤ), Reg α n δ := reg_four.symm

theorem thin_regR (α : ℝ) (u v : ℕ) : Thin {δ | ¬ RegR α u v δ} := by
  simp only [regR_iff]; exact thin_regs _

theorem notMem_regR {u v : ℕ} {δ : ℂ} : δ ∉ {δ | ¬ RegR α u v δ} ↔ RegR α u v δ := by
  rw [mem_ofPred_eq, not_not]

/-- The algebra that isolates the two factors with index zero in (6.11). -/
theorem row_alg {A A' B B' X X' Y Y' M W c : ℂ} (hA : A ≠ 0) (hB : B ≠ 0) (hM : M ≠ 0)
    (h : ((A' * X + A * X') * (B * Y) - A * X * (B' * Y + B * Y')) * M = c * (W * (A * X * (B * Y)))) :
    X' * Y - X * Y' = (c * (W / M) - A' / A + B' / B) * (X * Y) := by
  field_simp
  linear_combination h

namespace Impurity
variable (hZ : Impurity α z Z)
include hZ

theorem NN_diff {u v : ℕ} (b : ℝ) {δ : ℂ} (h : RegR α u v δ) : DifferentiableAt ℂ (NN α Z u v b) δ :=
  (hZ.FF_diff b h.2.1 h.2.2.1).mul (hZ.FF_diff b h.1 h.2.2.2)

theorem DD_diff {u v : ℕ} (b : ℝ) {δ : ℂ} (h : RegR α u v δ) : DifferentiableAt ℂ (DD α Z u v b) δ :=
  (hZ.FF_diff b h.2.2.1 h.2.2.2).mul (hZ.FF_diff b h.1 h.2.1)

theorem WW_diff {u v : ℕ} (b : ℝ) {δ : ℂ} (h : RegR α u v δ) : DifferentiableAt ℂ (WW α Z u v b) δ :=
  ((((hZ.FD_diff b h.2.1 h.2.2.1).mul (hZ.FF_diff b h.1 h.2.2.2)).add
      ((hZ.FF_diff b h.2.1 h.2.2.1).mul (hZ.FD_diff b h.1 h.2.2.2))).mul (hZ.DD_diff b h)).sub
    ((hZ.NN_diff b h).mul (((hZ.FD_diff b h.2.2.1 h.2.2.2).mul (hZ.FF_diff b h.1 h.2.1)).add
      ((hZ.FF_diff b h.2.2.1 h.2.2.2).mul (hZ.FD_diff b h.1 h.2.1))))

theorem NN_an {u v : ℕ} (b : ℝ) {s : ℂ} (h : RegR α u v s) : AnalyticAt ℂ (NN α Z u v b) s :=
  (hZ.FF_an b h.2.1 h.2.2.1).mul (hZ.FF_an b h.1 h.2.2.2)

theorem DD_an {u v : ℕ} (b : ℝ) {s : ℂ} (h : RegR α u v s) : AnalyticAt ℂ (DD α Z u v b) s :=
  (hZ.FF_an b h.2.2.1 h.2.2.2).mul (hZ.FF_an b h.1 h.2.1)

theorem WW_an {u v : ℕ} (b : ℝ) {s : ℂ} (h : RegR α u v s) : AnalyticAt ℂ (WW α Z u v b) s :=
  ((((hZ.FD_an b h.2.1 h.2.2.1).mul (hZ.FF_an b h.1 h.2.2.2)).add
      ((hZ.FF_an b h.2.1 h.2.2.1).mul (hZ.FD_an b h.1 h.2.2.2))).mul (hZ.DD_an b h)).sub
    ((hZ.NN_an b h).mul (((hZ.FD_an b h.2.2.1 h.2.2.2).mul (hZ.FF_an b h.1 h.2.1)).add
      ((hZ.FF_an b h.2.2.1 h.2.2.2).mul (hZ.FD_an b h.1 h.2.1))))

/-- Numerator and denominator of (6.11) do not vanish in a punctured neighbourhood of a regular point. -/
theorem ND_near (hi : Irrational α) (b : ℝ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) {s : ℂ} (h : RegR α u v s) :
    ∀ᶠ δ in 𝓝[≠] s, NN α Z u v b δ * DD α Z u v b δ ≠ 0 := by
  obtain ⟨r1, r2, r3, r4⟩ := h
  filter_upwards [hZ.ne_near hi b (by push_cast; omega) r2 r3, hZ.ne_near hi b (by push_cast; omega) r1 r4,
    hZ.ne_near hi b (by push_cast; omega) r3 r4, hZ.ne_near hi b (by omega) r1 r2] with δ h1 h2 h3 h4
  exact mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)

theorem FF_zero_ne {i j : ℤ} (h : i < j) {δ : ℂ} (h1 : Reg α i δ) (h2 : Reg α j δ) : FF α Z i j 0 δ ≠ 0 := by
  rw [hZ.FF_zero h h1 h2]
  exact Complex.ofReal_ne_zero.2 (chi_pos z (by omega)).ne'

/-- Proportional b-derivatives of two rows near one real point, multiplied out and continued to all δ = ξ - (u+2v)η. -/
theorem rows_near {u v u' v' : ℕ} {a a' : ℂ} {b c x₀ : ℝ} {L L' : ℝ → ℝ} (r : ∀ x : ℝ, RegR α u v (x + a))
    (r' : ∀ x : ℝ, RegR α u' v' (x + a'))
    (hL : ∀ x : ℝ, WW α Z u v b (x + a) = L x * (NN α Z u v b (x + a) * DD α Z u v b (x + a)))
    (hL' : ∀ x : ℝ, WW α Z u' v' b (x + a') = L' x * (NN α Z u' v' b (x + a') * DD α Z u' v' b (x + a')))
    (h : ∃ᶠ x in 𝓝[≠] x₀, L' x = c * L x) {δ : ℂ} (h1 : RegR α u' v' δ) (h2 : RegR α u v (δ + (a - a'))) :
    WW α Z u' v' b δ * (NN α Z u v b (δ + (a - a')) * DD α Z u v b (δ + (a - a'))) =
      c * (WW α Z u v b (δ + (a - a')) * (NN α Z u' v' b δ * DD α Z u' v' b δ)) := by
  have d1 : ∀ {u v : ℕ} (δ : ℂ), δ ∉ {δ | ¬ RegR α u v δ} → DifferentiableAt ℂ (WW α Z u v b) δ := fun δ hδ =>
    hZ.WW_diff b (notMem_regR.1 hδ)
  have d2 : ∀ {u v : ℕ} (δ : ℂ), δ ∉ {δ | ¬ RegR α u v δ} →
      DifferentiableAt ℂ (fun δ => NN α Z u v b δ * DD α Z u v b δ) δ := fun δ hδ =>
    (hZ.NN_diff b (notMem_regR.1 hδ)).mul (hZ.DD_diff b (notMem_regR.1 hδ))
  have e1 : δ - a' + a = δ + (a - a') := by ring
  have e2 : δ - a' + a' = δ := sub_add_cancel _ _
  have g := ident_shift (thin_regR α u v) (thin_regR α u' v') d1 d2 d1 d2 (a := a) (a' := a') c (x₀ := x₀)
    (notMem_regR.2 (r x₀)) (notMem_regR.2 (r' x₀)) (h.mono fun x hx => by
      rw [hL x, hL' x, hx]
      push_cast; ring) (w := δ - a') (notMem_regR.2 (e1.symm ▸ h2)) (notMem_regR.2 (e2.symm ▸ h1))
  rw [e1, e2] at g
  exact g

/-- The contradiction for two rows: the first one is holomorphic at the shift, the second one has a transcendental
singularity there for b ≠ 0 and a pole for b = 0. -/
theorem rows_false (hi : Irrational α) {u v u' v' : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) (hu' : 1 ≤ u') (hv' : 1 ≤ v') {s : ℂ}
    (rs : RegR α u v s) {b c : ℝ} {x₁ l₁ : ℝ} (h1 : HasDerivAt (fun b => lE α b z 1 x₁) l₁ b) (hl : l₁ ≠ 0)
    (h : ∀ δ : ℂ, RegR α u' v' δ → RegR α u v (δ + s) →
      WW α Z u' v' b δ * (NN α Z u v b (δ + s) * DD α Z u v b (δ + s)) =
        c * (WW α Z u v b (δ + s) * (NN α Z u' v' b δ * DD α Z u' v' b δ))) : False := by
  have n1 : (v' : ℤ) ≠ 0 := by omega
  have n2 : ((u' + v' : ℕ) : ℤ) ≠ 0 := by omega
  have n3 : ((u' + 2 * v' : ℕ) : ℤ) ≠ 0 := by omega
  have z1 := reg_zero hi n1
  have z2 := reg_zero hi n2
  have z3 := reg_zero hi n3
  have hs := tendsto_add 0 s
  rw [zero_add] at hs
  set H : ℂ → ℂ := fun δ => c * (WW α Z u v b (δ + s) / (NN α Z u v b (δ + s) * DD α Z u v b (δ + s))) -
    FD α Z v' ((u' + v' : ℕ) : ℤ) b δ / FF α Z v' ((u' + v' : ℕ) : ℤ) b δ +
    FD α Z ((u' + v' : ℕ) : ℤ) ((u' + 2 * v' : ℕ) : ℤ) b δ / FF α Z ((u' + v' : ℕ) : ℤ) ((u' + 2 * v' : ℕ) : ℤ) b δ with hH
  have key : ∀ᶠ δ in 𝓝[≠] (0:ℂ), FD α Z 0 ((u' + 2 * v' : ℕ) : ℤ) b δ * FF α Z 0 v' b δ -
      FF α Z 0 ((u' + 2 * v' : ℕ) : ℤ) b δ * FD α Z 0 v' b δ =
        H δ * (FF α Z 0 ((u' + 2 * v' : ℕ) : ℤ) b δ * FF α Z 0 v' b δ) := by
    have t := thin_regR α u v
    filter_upwards [reg_near (α := α) 0 0, reg_near (α := α) v' 0, reg_near (α := α) ((u' + v' : ℕ) : ℤ) 0,
      reg_near (α := α) ((u' + 2 * v' : ℕ) : ℤ) 0, hs.eventually (t.iso s), hs.eventually (hZ.ND_near hi b hu hv rs),
      hZ.ne_near hi b (by push_cast; omega) z1 z2, hZ.ne_near hi b (by push_cast; omega) z2 z3]
      with δ r1 r2 r3 r4 q1 q2 q3 q4
    exact row_alg q3 q4 q2 (h δ ⟨r1, r2, r3, r4⟩ (notMem_regR.1 q1))
  by_cases hb : b = 0
  · subst hb
    refine hZ.no_log_zero hi hv' (by omega) ?_ key
    have cp : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F s → ContinuousAt (fun δ => F (δ + s)) 0 := fun {F} h2 => by
      have h3 : ContinuousAt F (0 + s) := by rw [zero_add]; exact h2.continuousAt
      exact ContinuousAt.comp (f := fun δ => δ + s) h3 (by fun_prop)
    have ne : NN α Z u v 0 (0 + s) * DD α Z u v 0 (0 + s) ≠ 0 := by
      rw [zero_add]
      obtain ⟨r1, r2, r3, r4⟩ := rs
      exact mul_ne_zero (mul_ne_zero (hZ.FF_zero_ne (by push_cast; omega) r2 r3) (hZ.FF_zero_ne (by omega) r1 r4))
        (mul_ne_zero (hZ.FF_zero_ne (by push_cast; omega) r3 r4) (hZ.FF_zero_ne (by omega) r1 r2))
    exact ((continuousAt_const.mul ((cp (hZ.WW_an 0 rs)).div ((cp (hZ.NN_an 0 rs)).mul (cp (hZ.DD_an 0 rs))) ne)).sub
      ((hZ.FD_an 0 z1 z2).continuousAt.div (hZ.FF_an 0 z1 z2).continuousAt
        (hZ.FF_zero_ne (by push_cast; omega) z1 z2))).add
          ((hZ.FD_an 0 z2 z3).continuousAt.div (hZ.FF_an 0 z2 z3).continuousAt
            (hZ.FF_zero_ne (by push_cast; omega) z2 z3))
  · refine hZ.no_log hi hb h1 hl hv' (by omega) ?_ key
    have cp : ∀ {F : ℂ → ℂ}, AnalyticAt ℂ F s → MeromorphicAt (fun δ => F (δ + s)) 0 := fun {F} h2 => by
      have h3 : MeromorphicAt F (0 + s) := by rw [zero_add]; exact h2.meromorphicAt
      exact h3.comp_analyticAt (g := fun δ => δ + s) (by fun_prop)
    exact (((MeromorphicAt.const _ _).mul ((cp (hZ.WW_an b rs)).div ((cp (hZ.NN_an b rs)).mul (cp (hZ.DD_an b rs))))).sub
      ((hZ.FD_an b z1 z2).meromorphicAt.div (hZ.FF_an b z1 z2).meromorphicAt)).add
        ((hZ.FD_an b z2 z3).meromorphicAt.div (hZ.FF_an b z2 z3).meromorphicAt)

end Impurity

#print axioms deriv_of_joint
#print axioms Impurity.det
#print axioms Impurity.ne_near
#print axioms Impurity.no_log
#print axioms Impurity.no_log_zero
#print axioms Impurity.rows_near
#print axioms Impurity.rows_false
end XXZ.AnnalsGibbs.TBA.Imp
end
