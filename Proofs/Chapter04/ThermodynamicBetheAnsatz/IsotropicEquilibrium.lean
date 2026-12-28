import AnnalsGibbs.ClaudeTBAAe

/-!
Statement file for Lemmas 4.1 and 4.2 (thermal/06_hyperbolic.tex:33-89), Δ ≥ 1.

The objects of Section 4.1 are written out once in this file and used by the other statement files for Δ ≥ 1:
the kernels (4.1), the functions χ_j, the operator 𝒦, the equations (4.2), (4.3) and the class (4.4).
At Δ = 1 the rapidities form the line ℝ with Lebesgue measure and t = g = 1.  For Δ > 1 they form the circle
ℝ/2πℤ with the measure of total mass 2π, and t = arcosh Δ, g = sinh t.  The rows are j = 1, 2, 3, …; the
value of a family of functions at j = 0 is never used.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Main

/-! ### The kernels (4.1) and χ_j -/

/-- (4.1), Δ = 1: s(x) = 1/(4 cosh(πx/2)). -/
def sLin (x : ℝ) : ℝ := 1 / (4 * Real.cosh (π * x / 2))

/-- (4.1), Δ = 1: a_j(x) = j/(π(x²+j²)). -/
def aLin (j : ℕ) (x : ℝ) : ℝ := j / (π * (x ^ 2 + (j:ℝ) ^ 2))

theorem sLine_eq (t x : ℝ) : sLine t x = 1 / (4 * t * Real.cosh (π * x / (2 * t))) := by
  unfold sLine
  rw [div_mul_eq_mul_div, one_div, mul_inv, div_eq_mul_inv, mul_comm]

theorem sCir_periodic (t : ℝ) : Function.Periodic
    (fun x : ℝ => ∑' n : ℤ, 1 / (4 * t * Real.cosh (π * (x + n * (2 * π)) / (2 * t)))) (2 * π) := by
  simp only [← sLine_eq]
  exact periodic_tsum (sLine t)

/-- (4.1), Δ > 1: s(x) = Σ_{n∈ℤ} 1/(4t cosh(π(x+2πn)/(2t))) on the circle ℝ/2πℤ. -/
def sCir (t : ℝ) : AddCircle (2 * π) → ℝ := (sCir_periodic t).lift

theorem sCir_coe (t x : ℝ) : sCir t (x : AddCircle (2 * π)) =
    ∑' n : ℤ, 1 / (4 * t * Real.cosh (π * (x + n * (2 * π)) / (2 * t))) := rfl

theorem aCir_periodic (t : ℝ) (j : ℕ) : Function.Periodic
    (fun x : ℝ => Real.sinh (j * t) / (2 * π * (Real.cosh (j * t) - Real.cos x))) (2 * π) :=
  aPer_periodic (j * t)

/-- (4.1), Δ > 1: a_j(x) = sinh(jt)/(2π(cosh(jt) - cos x)) on the circle ℝ/2πℤ. -/
def aCir (t : ℝ) (j : ℕ) : AddCircle (2 * π) → ℝ := (aCir_periodic t j).lift

theorem aCir_coe (t : ℝ) (j : ℕ) (x : ℝ) : aCir t j (x : AddCircle (2 * π)) =
    Real.sinh (j * t) / (2 * π * (Real.cosh (j * t) - Real.cos x)) := rfl

/-- χ_j(z) = sinh(jz/2)/sinh(z/2), and χ_j(0) = j. -/
def chiJ (j : ℕ) (z : ℝ) : ℝ := if z = 0 then (j:ℝ) else Real.sinh (j * z / 2) / Real.sinh (z / 2)

/-! ### The equations -/

section Equations
variable {X : Type*} [AddCommGroup X] [MeasureSpace X]

/-- (𝒦h)_j(x) = ∫ s(x-y) (h_{j-1}(y) + h_{j+1}(y)) dy with h_0 = 0. -/
def halfK (s : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ :=
  ∫ y, s (x - y) * ((if j = 1 then 0 else h (j-1) y) + h (j+1) y)

/-- The first row of 𝒦. -/
theorem halfK_one (s : X → ℝ) (h : ℕ → X → ℝ) (x : X) : halfK s h 1 x = ∫ y, s (x - y) * h 2 y := by
  simp [halfK]

/-- The rows of 𝒦 from the second one on. -/
theorem halfK_succ (s : X → ℝ) (h : ℕ → X → ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    halfK s h (j+1) x = ∫ y, s (x - y) * (h j y + h (j+2) y) := by
  have h1 : j ≠ 0 := by omega
  simp [halfK, h1]

/-- H_j = q_j T_j with q_j = e^{l_j}/(1 + e^{l_j}), the hole densities in (4.3). -/
def hole (l T : ℕ → X → ℝ) (j : ℕ) (x : X) : ℝ := Real.exp (l j x) / (1 + Real.exp (l j x)) * T j x

/-- (4.2): l = 4πbg e₁ s + 𝒦h with h_j = log(1 + e^{l_j}), in every row and at every rapidity. -/
def Eq42 (s : X → ℝ) (g b : ℝ) (l : ℕ → X → ℝ) : Prop :=
  ∀ j, 1 ≤ j → ∀ x, l j x = (if j = 1 then 4 * π * b * g * s x else 0) +
    halfK s (fun i y => Real.log (1 + Real.exp (l i y))) j x

/-- (4.3): T = e₁ s + 𝒦H with H_j = e^{l_j}/(1 + e^{l_j}) T_j, in every row and at every rapidity. -/
def Eq43 (s : X → ℝ) (l T : ℕ → X → ℝ) : Prop :=
  ∀ j, 1 ≤ j → ∀ x, T j x = (if j = 1 then s x else 0) + halfK s (hole l T) j x

/-- The class (4.4): measurable functions with sup_j ‖l_j - l_j⁰‖_∞ < ∞, l_j⁰ = log(χ_j χ_{j+2}). -/
def Class44 (z : ℝ) (l : ℕ → X → ℝ) : Prop :=
  (∀ j, 1 ≤ j → Measurable (l j)) ∧
    ∃ C, ∀ j, 1 ≤ j → ∀ x, |l j x - Real.log (chiJ j z * chiJ (j+2) z)| ≤ C

/-- Measurable functions T_j with sup_j ‖T_j‖_∞ < ∞. -/
def BddRows (T : ℕ → X → ℝ) : Prop :=
  (∀ j, 1 ≤ j → Measurable (T j)) ∧ ∃ C, ∀ j, 1 ≤ j → ∀ x, |T j x| ≤ C

/-- (4.2) row by row: l_1 = 4πbg s + s*h_2 and l_{j+1} = s*(h_j + h_{j+2}) for j ≥ 1. -/
theorem Eq42_rows {s : X → ℝ} {g b : ℝ} {l : ℕ → X → ℝ} : Eq42 s g b l ↔
    (∀ x, l 1 x = 4 * π * b * g * s x + ∫ y, s (x - y) * Real.log (1 + Real.exp (l 2 y))) ∧
    ∀ j, 1 ≤ j → ∀ x, l (j+1) x = ∫ y, s (x - y) *
      (Real.log (1 + Real.exp (l j y)) + Real.log (1 + Real.exp (l (j+2) y))) := by
  refine ⟨fun h => ⟨fun x => ?_, fun j hj x => ?_⟩, fun h j hj x => ?_⟩
  · rw [h 1 le_rfl x, ite_eq_left rfl, halfK_one]
  · rw [h (j+1) (by omega) x, ite_eq_right (by omega), zero_add, halfK_succ _ _ hj]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, h.1 x, ite_eq_left rfl, halfK_one]
    · rw [h.2 n hn x, ite_eq_right (by omega), zero_add, halfK_succ _ _ hn]

/-- (4.3) row by row: T_1 = s + s*H_2 and T_{j+1} = s*(H_j + H_{j+2}) for j ≥ 1. -/
theorem Eq43_rows {s : X → ℝ} {l T : ℕ → X → ℝ} : Eq43 s l T ↔
    (∀ x, T 1 x = s x + ∫ y, s (x - y) * hole l T 2 y) ∧
    ∀ j, 1 ≤ j → ∀ x, T (j+1) x = ∫ y, s (x - y) * (hole l T j y + hole l T (j+2) y) := by
  refine ⟨fun h => ⟨fun x => ?_, fun j hj x => ?_⟩, fun h j hj x => ?_⟩
  · rw [h 1 le_rfl x, ite_eq_left rfl, halfK_one]
  · rw [h (j+1) (by omega) x, ite_eq_right (by omega), zero_add, halfK_succ _ _ hj]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [zero_add, h.1 x, ite_eq_left rfl, halfK_one]
    · rw [h.2 n hn x, ite_eq_right (by omega), zero_add, halfK_succ _ _ hn]

end Equations

/-! ### Identification with the objects of the library -/

theorem sLin_eq : sLin = lineModel.S.s := funext fun x => (sLine_one x).symm

theorem aLin_eq : aLin = lineModel.a := rfl

theorem sCir_eq (t : ℝ) : sCir t = sCirc t := funext fun u => by
  induction u using QuotientAddGroup.induction_on with
  | H x => rw [sCir_coe, sCirc_coe]; exact tsum_congr fun n => (sLine_eq t _).symm

theorem aCir_eq (t : ℝ) (j : ℕ) : aCir t j = aCirc (j * t) := rfl

theorem chiJ_eq (j : ℕ) (z : ℝ) : chiJ j z = chi z j := rfl

/-- The kernels at Δ = 1 are positive, with masses 1/2 and 1 (thermal/06_hyperbolic.tex:12-15). -/
theorem kernels_isotropic : (∀ x, 0 < sLin x) ∧ ∫ x, sLin x = 1 / 2 ∧
    ∀ j, 1 ≤ j → (∀ x, 0 < aLin j x) ∧ ∫ x, aLin j x = 1 := by
  rw [sLin_eq]
  refine ⟨lineModel.S.pos, lineModel.S.half, fun j hj => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ⟨lineModel.a_pos n, lineModel.a_mass n⟩

/-- The kernels for Δ > 1 are positive, with masses 1/2 and 1 on the circle of length 2π
(thermal/06_hyperbolic.tex:12-15). -/
theorem kernels_easyAxis {t : ℝ} (ht : 0 < t) : (∀ x, 0 < sCir t x) ∧ ∫ x, sCir t x = 1 / 2 ∧
    ∀ j, 1 ≤ j → (∀ x, 0 < aCir t j x) ∧ ∫ x, aCir t j x = 1 := by
  rw [sCir_eq]
  refine ⟨sCirc_pos ht, integral_sCirc ht, fun j hj => ?_⟩
  have h : 0 < (j:ℝ) * t := mul_pos (by exact_mod_cast hj) ht
  exact ⟨aCirc_pos h, integral_aCirc h⟩

section Identification
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]
  {s : X → ℝ} {g b z : ℝ} {l T : ℕ → X → ℝ}

theorem halfK_eq (s : X → ℝ) (h : ℕ → X → ℝ) (j : ℕ) (x : X) : halfK s h j x = KOp volume s h j x :=
  convolution_mul_swap.symm

theorem src_eq (s : X → ℝ) (c : ℝ) (j : ℕ) (x : X) : (if j = 1 then c * s x else 0) = c * src s j x := by
  unfold src
  split_ifs <;> simp

theorem nonlinear_iff : NonlinearTBA volume s g b z l ↔ Class44 z l ∧ Eq42 s g b l := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun j hj x => by rw [h3 j hj x, halfK_eq, src_eq]⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun j hj x => by rw [h3 j hj x, halfK_eq, src_eq]⟩

theorem linear_iff : LinearTBA volume s (fun j x => fill (l j x)) T ↔ BddRows T ∧ Eq43 s l T := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, fun j hj x => by rw [h3 j hj x, halfK_eq]; rfl⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, fun j hj x => by rw [h3 j hj x, halfK_eq]; rfl⟩

/-- The rows n + 1, n ≥ 0, of a bounded continuous function of the row and the rapidity. -/
def shiftRow (X : Type*) [TopologicalSpace X] : ((ℕ × X) →ᵇ ℝ) →L[ℝ] (ℕ × X) →ᵇ ℝ :=
  BoundedContinuousFunction.compContinuousCLM ℝ ℝ
    ⟨fun p => (p.1 + 1, p.2), (continuous_of_discreteTopology.comp continuous_fst).prodMk continuous_snd⟩

end Identification

/-! ### Lemma 4.1 -/

/-- Lemma 4.1 (lem:halfline, thermal/06_hyperbolic.tex:33-41) at Δ = 1, for every real field z.
For every real b, (4.2) has a solution l in the class (4.4) and no other one, and (4.3) has a bounded solution T and
no other one.  Both are even in x.  As functions of b with values in the bounded continuous functions of the row
and the rapidity, l - l⁰ and T are real analytic, and ∂_b l = 4πT holds there.  (4.5): 0 < H_j < T_j ≤ a_j,
|l_j - l_j⁰| ≤ 4π|b| a_j and ∂_b l_j = 4πT_j at every point. -/
theorem lemma_4_1_isotropic (z : ℝ) :
    ∃ l T : ℝ → ℕ → ℝ → ℝ,
      -- (4.2) in the class (4.4)
      (∀ b, Class44 z (l b) ∧ Eq42 sLin 1 b (l b) ∧
        ∀ l', Class44 z l' → Eq42 sLin 1 b l' → ∀ j, 1 ≤ j → l' j = l b j) ∧
      -- (4.3) in the bounded functions
      (∀ b, BddRows (T b) ∧ Eq43 sLin (l b) (T b) ∧
        ∀ T', BddRows T' → Eq43 sLin (l b) T' → ∀ j, 1 ≤ j → T' j = T b j) ∧
      -- evenness
      (∀ b j, 1 ≤ j → ∀ x, l b j (-x) = l b j x ∧ T b j (-x) = T b j x) ∧
      -- analyticity in the uniform norm; the value at (n, x) belongs to the row j = n + 1
      (∃ u v : ℝ → (ℕ × ℝ) →ᵇ ℝ,
        (∀ b n x, u b (n, x) = l b (n+1) x - Real.log (chiJ (n+1) z * chiJ (n+3) z) ∧
          v b (n, x) = T b (n+1) x) ∧
        AnalyticOnNhd ℝ u univ ∧ AnalyticOnNhd ℝ v univ ∧ ∀ b, HasDerivAt u ((4 * π) • v b) b) ∧
      -- (4.5)
      ∀ b j, 1 ≤ j → ∀ x,
        0 < hole (l b) (T b) j x ∧ hole (l b) (T b) j x < T b j x ∧ T b j x ≤ aLin j x ∧
        |l b j x - Real.log (chiJ j z * chiJ (j+2) z)| ≤ 4 * π * |b| * aLin j x ∧
        HasDerivAt (fun b => l b j x) (4 * π * T b j x) b := by
  obtain ⟨l, T, u, v, h1, h2, h3, -, h5, h6, h7, h8, h9⟩ := TBA.lemma_4_1_isotropic z
  simp only [mul_one] at h8 h9
  exact ⟨l, T,
    fun b => ⟨(nonlinear_iff.1 (h1 b).1).1, (nonlinear_iff.1 (h1 b).1).2, fun l' a c j hj =>
      funext ((h1 b).2 l' (nonlinear_iff.2 ⟨a, c⟩) j hj)⟩,
    fun b => ⟨(linear_iff.1 (h2 b).1).1, (linear_iff.1 (h2 b).1).2, fun T' a c j hj =>
      funext ((h2 b).2 T' (linear_iff.2 ⟨a, c⟩) j hj)⟩, h3,
    ⟨fun b => shiftRow ℝ (u b), fun b => shiftRow ℝ (v b), fun b n x => h5 b (n+1) (by omega) x,
      (shiftRow ℝ).comp_analyticOnNhd h6, (shiftRow ℝ).comp_analyticOnNhd h7, fun b => by
        have h := (shiftRow ℝ).hasFDerivAt.comp_hasDerivAt b (h8 b)
        rwa [map_smul] at h⟩, h9⟩

/-- Lemma 4.1 (lem:halfline, thermal/06_hyperbolic.tex:33-41) for Δ > 1, with t = arcosh Δ and g = sinh t, for
every real field z.  The assertions are those listed at `lemma_4_1_isotropic`. -/
theorem lemma_4_1_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) (z : ℝ) :
    ∃ l T : ℝ → ℕ → AddCircle (2 * π) → ℝ,
      -- (4.2) in the class (4.4)
      (∀ b, Class44 z (l b) ∧ Eq42 (sCir t) (Real.sinh t) b (l b) ∧
        ∀ l', Class44 z l' → Eq42 (sCir t) (Real.sinh t) b l' → ∀ j, 1 ≤ j → l' j = l b j) ∧
      -- (4.3) in the bounded functions
      (∀ b, BddRows (T b) ∧ Eq43 (sCir t) (l b) (T b) ∧
        ∀ T', BddRows T' → Eq43 (sCir t) (l b) T' → ∀ j, 1 ≤ j → T' j = T b j) ∧
      -- evenness
      (∀ b j, 1 ≤ j → ∀ x, l b j (-x) = l b j x ∧ T b j (-x) = T b j x) ∧
      -- analyticity in the uniform norm; the value at (n, x) belongs to the row j = n + 1
      (∃ u v : ℝ → (ℕ × AddCircle (2 * π)) →ᵇ ℝ,
        (∀ b n x, u b (n, x) = l b (n+1) x - Real.log (chiJ (n+1) z * chiJ (n+3) z) ∧
          v b (n, x) = T b (n+1) x) ∧
        AnalyticOnNhd ℝ u univ ∧ AnalyticOnNhd ℝ v univ ∧
        ∀ b, HasDerivAt u ((4 * π * Real.sinh t) • v b) b) ∧
      -- (4.5)
      ∀ b j, 1 ≤ j → ∀ x,
        0 < hole (l b) (T b) j x ∧ hole (l b) (T b) j x < T b j x ∧ T b j x ≤ aCir t j x ∧
        |l b j x - Real.log (chiJ j z * chiJ (j+2) z)| ≤ 4 * π * |b| * Real.sinh t * aCir t j x ∧
        HasDerivAt (fun b => l b j x) (4 * π * Real.sinh t * T b j x) b := by
  subst ht
  obtain ⟨l, T, u, v, h1, h2, h3, -, h5, h6, h7, h8, h9⟩ := TBA.lemma_4_1_easyAxis hΔ z
  simp only [sCir_eq]
  exact ⟨l, T,
    fun b => ⟨(nonlinear_iff.1 (h1 b).1).1, (nonlinear_iff.1 (h1 b).1).2, fun l' a c j hj =>
      funext ((h1 b).2 l' (nonlinear_iff.2 ⟨a, c⟩) j hj)⟩,
    fun b => ⟨(linear_iff.1 (h2 b).1).1, (linear_iff.1 (h2 b).1).2, fun T' a c j hj =>
      funext ((h2 b).2 T' (linear_iff.2 ⟨a, c⟩) j hj)⟩, h3,
    ⟨fun b => shiftRow _ (u b), fun b => shiftRow _ (v b), fun b n x => h5 b (n+1) (by omega) x,
      (shiftRow _).comp_analyticOnNhd h6, (shiftRow _).comp_analyticOnNhd h7, fun b => by
        have h := (shiftRow (AddCircle (2 * π))).hasFDerivAt.comp_hasDerivAt b (h8 b)
        rwa [map_smul] at h⟩, h9⟩

/-- Lemma 4.1, uniqueness modulo null sets, at Δ = 1.  If (4.2) and (4.3) hold for almost every x in every row and the
bounds in (4.4) and on T_j are essential bounds, then the functions agree almost everywhere with the solutions of
Lemma 4.1. -/
theorem lemma_4_1_ae_isotropic {b z : ℝ} {l T l' T' : ℕ → ℝ → ℝ}
    (hl : Class44 z l) (h42 : Eq42 sLin 1 b l) (hT : BddRows T) (h43 : Eq43 sLin l T)
    (hm : ∀ j, 1 ≤ j → AEStronglyMeasurable (l' j) ∧ AEStronglyMeasurable (T' j))
    (hl' : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x, |l' j x - Real.log (chiJ j z * chiJ (j+2) z)| ≤ C)
    (hT' : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x, |T' j x| ≤ C)
    (h42' : ∀ j, 1 ≤ j → ∀ᵐ x, l' j x = (if j = 1 then 4 * π * b * sLin x else 0) +
      halfK sLin (fun i y => Real.log (1 + Real.exp (l' i y))) j x)
    (h43' : ∀ j, 1 ≤ j → ∀ᵐ x, T' j x = (if j = 1 then sLin x else 0) +
      halfK sLin (hole l' T') j x) :
    ∀ j, 1 ≤ j → l' j =ᵐ[volume] l j ∧ T' j =ᵐ[volume] T j := fun j hj =>
  unique_ae_isotropic (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩)
    ⟨fun j hj => (hm j hj).1, hl', fun j hj => (h42' j hj).mono fun x hx => by
      rw [hx, halfK_eq, ← src_eq, mul_one]; rfl⟩
    ⟨fun j hj => (hm j hj).2, hT', fun j hj => (h43' j hj).mono fun x hx => by rw [hx, halfK_eq]; rfl⟩ hj

/-- Lemma 4.1, uniqueness modulo null sets, for Δ > 1; see `lemma_4_1_ae_isotropic`. -/
theorem lemma_4_1_ae_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ}
    {l T l' T' : ℕ → AddCircle (2 * π) → ℝ}
    (hl : Class44 z l) (h42 : Eq42 (sCir t) (Real.sinh t) b l) (hT : BddRows T) (h43 : Eq43 (sCir t) l T)
    (hm : ∀ j, 1 ≤ j → AEStronglyMeasurable (l' j) ∧ AEStronglyMeasurable (T' j))
    (hl' : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x, |l' j x - Real.log (chiJ j z * chiJ (j+2) z)| ≤ C)
    (hT' : ∃ C, ∀ j, 1 ≤ j → ∀ᵐ x, |T' j x| ≤ C)
    (h42' : ∀ j, 1 ≤ j → ∀ᵐ x, l' j x = (if j = 1 then 4 * π * b * Real.sinh t * sCir t x else 0) +
      halfK (sCir t) (fun i y => Real.log (1 + Real.exp (l' i y))) j x)
    (h43' : ∀ j, 1 ≤ j → ∀ᵐ x, T' j x = (if j = 1 then sCir t x else 0) +
      halfK (sCir t) (hole l' T') j x) :
    ∀ j, 1 ≤ j → l' j =ᵐ[volume] l j ∧ T' j =ᵐ[volume] T j := fun j hj => by
  subst ht
  rw [sCir_eq] at h42 h43 h42' h43'
  exact unique_ae_easyAxis hΔ (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩)
    ⟨fun j hj => (hm j hj).1, hl', fun j hj => (h42' j hj).mono fun x hx => by
      rw [hx, halfK_eq, src_eq]⟩
    ⟨fun j hj => (hm j hj).2, hT', fun j hj => (h43' j hj).mono fun x hx => by rw [hx, halfK_eq]; rfl⟩ hj

/-! ### Lemma 4.2 -/

/-- Lemma 4.2 (lem:lower, thermal/06_hyperbolic.tex:68-72) at Δ = 1.  For every compact set K of rapidities there are
c_K > 0 and j₀ with H_j(x) ≥ c_K/j² for all j ≥ j₀ and all x in K. -/
theorem lemma_4_2_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : Class44 z l) (h42 : Eq42 sLin 1 b l) (hT : BddRows T) (h43 : Eq43 sLin l T)
    {K : Set ℝ} (hK : IsCompact K) :
    ∃ c, 0 < c ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ x ∈ K, c / (j:ℝ) ^ 2 ≤ hole l T j x :=
  TBA.lemma_4_2_isotropic (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩) hK

/-- Lemma 4.2 (lem:lower, thermal/06_hyperbolic.tex:68-72) for Δ > 1.  There are c > 0 and j₀ with H_j(x) ≥ c/j for all
j ≥ j₀ and all x on the circle. -/
theorem lemma_4_2_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ}
    {l T : ℕ → AddCircle (2 * π) → ℝ}
    (hl : Class44 z l) (h42 : Eq42 (sCir t) (Real.sinh t) b l) (hT : BddRows T) (h43 : Eq43 (sCir t) l T) :
    ∃ c, 0 < c ∧ ∃ j₀ : ℕ, ∀ j : ℕ, j₀ ≤ j → ∀ x, c / (j:ℝ) ≤ hole l T j x := by
  subst ht
  rw [sCir_eq] at h42 h43
  exact TBA.lemma_4_2_easyAxis hΔ (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩)

/-- (4.6) (eq:refholes, thermal/06_hyperbolic.tex:74-77) at Δ = 1: for b = z = 0 the hole densities are
B_j = ((j+2)a_j - j a_{j+2})/(2(j+1)) = 2j(j+2)/(π(x²+j²)(x²+(j+2)²)). -/
theorem eq_4_6_isotropic {l T : ℕ → ℝ → ℝ} (hl : Class44 0 l) (h42 : Eq42 sLin 1 0 l) (hT : BddRows T)
    (h43 : Eq43 sLin l T) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    hole l T j x = ((j + 2) * aLin j x - j * aLin (j+2) x) / (2 * (j + 1)) ∧
    ((j + 2) * aLin j x - j * aLin (j+2) x) / (2 * (j + 1)) =
      2 * j * (j + 2) / (π * (x ^ 2 + (j:ℝ) ^ 2) * (x ^ 2 + ((j:ℝ) + 2) ^ 2)) := by
  rw [sLin_eq] at h42 h43
  have h := lineModel.solution_eq (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩) hj x
  refine ⟨?_, line_B hj x⟩
  rw [hole, h.1, h.2]
  exact (lineModel.B_eq_H j hj x).symm

/-- (4.6) (eq:refholes, thermal/06_hyperbolic.tex:74-77) for Δ > 1: for b = z = 0 the hole densities are
B_j = ((j+2)a_j - j a_{j+2})/(2(j+1)). -/
theorem eq_4_6_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℕ → AddCircle (2 * π) → ℝ}
    (hl : Class44 0 l) (h42 : Eq42 (sCir t) (Real.sinh t) 0 l) (hT : BddRows T) (h43 : Eq43 (sCir t) l T)
    {j : ℕ} (hj : 1 ≤ j) (x : AddCircle (2 * π)) :
    hole l T j x = ((j + 2) * aCir t j x - j * aCir t (j+2) x) / (2 * (j + 1)) := by
  subst ht
  rw [sCir_eq] at h42 h43
  have h := (circleModel Δ hΔ).solution_eq (nonlinear_iff.2 ⟨hl, h42⟩) (linear_iff.2 ⟨hT, h43⟩) hj x
  rw [hole, h.1, h.2]
  exact ((circleModel Δ hΔ).B_eq_H j hj x).symm

#print axioms lemma_4_1_isotropic
#print axioms lemma_4_1_easyAxis
#print axioms lemma_4_1_ae_isotropic
#print axioms lemma_4_1_ae_easyAxis
#print axioms lemma_4_2_isotropic
#print axioms lemma_4_2_easyAxis
#print axioms eq_4_6_isotropic
#print axioms eq_4_6_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
