import AnnalsGibbs.ClaudeTBAMainA
import AnnalsGibbs.ClaudeTBAField

/-!
Statement file for the identities (4.7), (4.8), (4.10) (thermal/06_hyperbolic.tex:91-135), Δ ≥ 1, with the competitors and
the functionals S, e, ν, P of Proposition 4.3.  Proposition 4.3 and the field z ≤ 0 with prescribed density are in
`ClaudeTBAMainB2`.

The kernels, the equations (4.2), (4.3) and the class (4.4) are those of `ClaudeTBAMainA`.  The row j = 1, 2, … of the paper
is the term j - 1 of a series over ℕ.  P is the function (4.8) of the solution; its equality with the pressure p of the
chain (Section 4.2) is not used and not asserted.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main

section Functionals
variable {X : Type*} [AddCommGroup X] [MeasureSpace X]

/-- H₂(v) = -v log v - (1-v) log(1-v), with the values H₂(0) = H₂(1) = 0. -/
def H2 (v : ℝ) : ℝ := -v * Real.log v - (1 - v) * Real.log (1 - v)

/-- The competitors (thermal/06_hyperbolic.tex:92-93): integrable H_j with 0 ≤ H ≤ T, sup_j ∫H_j < ∞ and
T = e₁ s + 𝒦H.  The pointwise relations hold almost everywhere. -/
def Competes (s : X → ℝ) (H T : ℕ → X → ℝ) : Prop :=
  (∀ j, 1 ≤ j → Integrable (H j)) ∧ (∀ j, 1 ≤ j → ∀ᵐ x, 0 ≤ H j x ∧ H j x ≤ T j x) ∧
    (∃ C, ∀ j, 1 ≤ j → ∫ x, H j x ≤ C) ∧
    ∀ j, 1 ≤ j → ∀ᵐ x, T j x = (if j = 1 then s x else 0) + halfK s H j x

/-- The masses m_0 = 1 and m_j = ∫H_j. -/
def massM (H : ℕ → X → ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else ∫ x, H j x

/-- S = Σ_j ∫ T_j H₂(ρ_j/T_j) with ρ = T - H. -/
def entropyS (H T : ℕ → X → ℝ) : ℝ :=
  ∑' j : ℕ, ∫ x, T (j+1) x * H2 ((T (j+1) x - H (j+1) x) / T (j+1) x)

/-- (4.7): ν = Σ_j j ∫ρ_j with ρ = T - H. -/
def densityN (H T : ℕ → X → ℝ) : ℝ := ∑' j : ℕ, ((j:ℝ) + 1) * ∫ x, (T (j+1) x - H (j+1) x)

/-- (4.8): e = 4πg Σ_j ∫ a_j ρ_j with ρ = T - H. -/
def energyE (a : ℕ → X → ℝ) (g : ℝ) (H T : ℕ → X → ℝ) : ℝ :=
  4 * π * g * ∑' j : ℕ, ∫ x, a (j+1) x * (T (j+1) x - H (j+1) x)

/-- (4.8): P = (s*h_1)(0) - b e_* with e_* = 4πg (s*a_1)(0) and h_1 = log(1 + e^{l_1}). -/
def pressureP (s : X → ℝ) (a : ℕ → X → ℝ) (g b : ℝ) (l : ℕ → X → ℝ) : ℝ :=
  (∫ y, s (0 - y) * Real.log (1 + Real.exp (l 1 y))) - b * (4 * π * g * ∫ y, s (0 - y) * a 1 y)

/-- (4.10): R_n = ⟨H_{n+1}, s*h_n⟩ - ⟨H_n, s*h_{n+1}⟩ with h_j = log(1 + e^{l_j}). -/
def remR (s : X → ℝ) (H l : ℕ → X → ℝ) (n : ℕ) : ℝ :=
  (∫ x, H (n+1) x * ∫ y, s (x - y) * Real.log (1 + Real.exp (l n y))) -
    ∫ x, H n x * ∫ y, s (x - y) * Real.log (1 + Real.exp (l (n+1) y))

theorem H2_eq (v : ℝ) : H2 v = Real.binEntropy v := (binEntropy_eq v).symm

theorem entropyS_eq (H T : ℕ → X → ℝ) : entropyS H T = entropyYY volume H T := by
  unfold entropyS entropyYY
  simp only [H2_eq]

theorem densityN_eq (H T : ℕ → X → ℝ) : densityN H T = densityTBA volume H T := rfl

theorem energyE_eq (a : ℕ → X → ℝ) (g : ℝ) (H T : ℕ → X → ℝ) :
    energyE a g H T = energyTBA volume a g H T := rfl

theorem massM_eq (H : ℕ → X → ℝ) : massM H = ms volume H := rfl

end Functionals

/-! ### Identification with the objects of the library -/

section Identification
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasureSpace X] [BorelSpace X] [SecondCountableTopology X] [SFinite (volume : Measure X)]
  [(volume : Measure X).IsAddLeftInvariant] [(volume : Measure X).IsNegInvariant]
  {s : X → ℝ} {a : ℕ → X → ℝ} {g : ℝ} {l T : ℝ → ℝ → ℕ → X → ℝ}

theorem competes_iff {H T : ℕ → X → ℝ} : Competes s H T ↔ Competitor volume s H T := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, fun j hj => (h2 j hj).mono fun x hx => hx.1, fun j hj => (h2 j hj).mono fun x hx => hx.2, h3,
      fun j hj => (h4 j hj).mono fun x hx => by rw [hx, halfK_eq]; rfl⟩
  · rintro ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1, fun j hj => (h2 j hj).and (h3 j hj), h4,
      fun j hj => (h5 j hj).mono fun x hx => by rw [hx, halfK_eq]; rfl⟩

theorem conv_eq (s f : X → ℝ) (x : X) : conv volume s f x = ∫ y, s (x - y) * f y := convolution_mul_swap

theorem pressureP_eq (s : X → ℝ) (a : ℕ → X → ℝ) (g b : ℝ) (l : ℕ → X → ℝ) :
    pressureP s a g b l = pressureTBA volume s a g b l := by
  unfold pressureP pressureTBA
  rw [conv_eq, conv_eq]

theorem remR_eq (s : X → ℝ) (H l : ℕ → X → ℝ) (n : ℕ) :
    remR s H l (n+1) = remainder volume s H l n := by
  unfold remR remainder
  simp only [conv_eq]

theorem sum_rows (f : ℕ → ℝ) (n : ℕ) : ∑ j ∈ Finset.Icc 1 (n+1), f j = ∑ j ∈ Finset.range (n+1), f (j+1) := by
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' f 0 (n+1) 1]
  rfl

theorem mass_lim {H' : ℕ → X → ℝ} {c : ℝ} :
    Tendsto (massM H') atTop (𝓝 c) ↔ Tendsto (fun j => ∫ x, H' j x) atTop (𝓝 c) := by
  rw [← tendsto_add_atTop_iff_nat 1, ← tendsto_add_atTop_iff_nat (f := fun j => ∫ x, H' j x) 1]
  simp only [massM_eq, ms_succ]

variable (h : VariationalStatement volume s a g l T)
include h

/-- (4.7) from the library's statement. -/
theorem mass_of {H' T' : ℕ → X → ℝ} (hc : Competes s H' T') :
    (∀ j, 1 ≤ j → Integrable (fun x => T' j x - H' j x) ∧
      massM H' (j+1) - 2 * massM H' j + massM H' (j-1) = 2 * ∫ x, (T' j x - H' j x)) ∧
    Antitone (massM H') ∧ Tendsto (fun n : ℕ => n * (massM H' n - massM H' (n+1))) atTop (𝓝 0) ∧
    ∃ c, 0 ≤ c ∧ Tendsto (massM H') atTop (𝓝 c) ∧
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T' (j+1) x - H' (j+1) x)) ((1 - c) / 2) := by
  have h1 := h.mass H' T' (competes_iff.1 hc)
  refine ⟨fun j hj => ?_, h1.2⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  exact ⟨(h1.1 n).1, (h1.1 n).2.1⟩

/-- c = 0 at equilibrium and z = 0, from the library's statement. -/
theorem zero_of (b : ℝ) : Tendsto (fun j => ∫ x, hole (l 0 b) (T 0 b) j x) atTop (𝓝 0) ∧
    HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T 0 b (j+1) x - hole (l 0 b) (T 0 b) (j+1) x)) (1 / 2) := by
  have h1 : Tendsto (massM (hole (l 0 b) (T 0 b))) atTop (𝓝 0) := h.mass_zero b
  obtain ⟨c, -, h2, h3⟩ := (mass_of h (competes_iff.2 (h.admissible 0 b))).2.2.2
  rw [tendsto_nhds_unique h2 h1, sub_zero] at h3
  exact ⟨mass_lim.1 h1, h3⟩

/-- (4.8) from the library's statement. -/
theorem energy_of {H' T' : ℕ → X → ℝ} (hc : Competes s H' T') :
    (∀ j, 1 ≤ j → Integrable fun x => a j x * (T' j x - H' j x)) ∧
    (Summable fun j : ℕ => ∫ x, a (j+1) x * (T' (j+1) x - H' (j+1) x)) ∧
    energyE a g H' T' = 4 * π * g * (∫ y, s (0 - y) * a 1 y) - 4 * π * g * ∫ y, s (0 - y) * H' 1 y := by
  have h1 := h.energy H' T' (competes_iff.1 hc)
  refine ⟨fun j hj => ?_, h1.2.summable, ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    exact h1.1 n
  · rw [energyE, h1.2.tsum_eq, conv_eq, conv_eq, mul_sub]

/-- (4.10) from the library's statement. -/
theorem tangent_of (z b : ℝ) (hl : Class44 z (l z b)) {H' T' : ℕ → X → ℝ} (hc : Competes s H' T') :
    (∀ j, 1 ≤ j → Integrable (fun x => T' j x * H2 ((T' j x - H' j x) / T' j x)) ∧
      Integrable fun x => T' j x * Real.log (1 + Real.exp (l z b j x)) - H' j x * l z b j x) ∧
    (∀ n, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, ∫ x, T' j x * H2 ((T' j x - H' j x) / T' j x) ≤
        ∑ j ∈ Finset.Icc 1 n, ∫ x, (T' j x * Real.log (1 + Real.exp (l z b j x)) - H' j x * l z b j x) ∧
      ∑ j ∈ Finset.Icc 1 n, ∫ x, (T' j x * Real.log (1 + Real.exp (l z b j x)) - H' j x * l z b j x) =
        (∫ y, s (0 - y) * Real.log (1 + Real.exp (l z b 1 y))) - 4 * π * b * g * (∫ y, s (0 - y) * H' 1 y) +
          remR s H' (l z b) n) ∧
    ∀ c, Tendsto (fun j => ∫ x, H' j x) atTop (𝓝 c) →
      Tendsto (remR s H' (l z b)) atTop (𝓝 (-(|z| * c / 2))) := by
  have hc' := competes_iff.1 hc
  refine ⟨fun j hj => ⟨?_, ?_⟩, fun n hn => ?_, fun c h1 => ?_⟩
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [H2_eq]
    exact (h.finite H' T' hc').1 n
  · obtain ⟨C, hC⟩ := hl.2
    have hT : Integrable (T' j) := by
      have h1 := ((mass_of h hc).1 j hj).1.add (hc.1 j hj)
      exact h1.congr (Eventually.of_forall fun x => by simp)
    have h2 : BM (l z b j) := by
      refine ⟨hl.1 j hj, C + |Real.log (chiJ j z * chiJ (j+2) z)|, fun x => ?_⟩
      have h3 := abs_sub_abs_le_abs_sub (l z b j x) (Real.log (chiJ j z * chiJ (j+2) z))
      rw [Real.norm_eq_abs]
      linarith [hC j hj x]
    exact (mul_bm_int hT (Model.soft_bm (hl.1 j hj) (hC j hj))).sub (mul_bm_int (hc.1 j hj) h2)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have h1 := h.tangent z b H' T' hc' n
    rw [sum_rows, sum_rows, remR_eq, ← conv_eq, ← conv_eq]
    simp only [H2_eq]
    exact h1
  · refine (tendsto_add_atTop_iff_nat 1).1 ?_
    simp only [remR_eq]
    exact h.rem_limit z b H' T' c hc' (mass_lim.2 h1)

end Identification

/-- Solutions for all z, b can be chosen through a given one. -/
theorem through {Y : Type*} {P : ℝ → ℝ → Y → Prop} (h₀ : ∀ z b, ∃ y, P z b y) {z b : ℝ} {y : Y}
    (h : P z b y) : ∃ L : ℝ → ℝ → Y, (∀ z b, P z b (L z b)) ∧ L z b = y := by
  classical
  choose L hL using h₀
  refine ⟨fun z' b' => if z' = z ∧ b' = b then y else L z' b', fun z' b' => ?_, by simp⟩
  dsimp only
  split_ifs with h1
  · rw [h1.1, h1.2]; exact h
  · exact hL z' b'

section Line
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ}

theorem variational_line (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) : VariationalStatement volume sLin aLin 1 l T :=
  TBA.prop_4_3_isotropic (fun z b => nonlinear_iff.2 (hl z b)) fun z b => linear_iff.2 (hT z b)

theorem field_line (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) : FieldStatement volume sLin aLin 1 l T :=
  TBA.field_isotropic (fun z b => nonlinear_iff.2 (hl z b)) fun z b => linear_iff.2 (hT z b)

theorem family_line {z b : ℝ} {l₀ T₀ : ℕ → ℝ → ℝ} (hl : Class44 z l₀ ∧ Eq42 sLin 1 b l₀)
    (hT : BddRows T₀ ∧ Eq43 sLin l₀ T₀) :
    ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ, (∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) ∧
      (∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) ∧ l z b = l₀ ∧ T z b = T₀ := by
  obtain ⟨L, h, e⟩ := through (P := fun z b (y : (ℕ → ℝ → ℝ) × (ℕ → ℝ → ℝ)) =>
    (Class44 z y.1 ∧ Eq42 sLin 1 b y.1) ∧ BddRows y.2 ∧ Eq43 sLin y.1 y.2) (fun z b => by
      obtain ⟨l, T, h1, h2, _⟩ := lemma_4_1_isotropic z
      exact ⟨(l b, T b), ⟨(h1 b).1, (h1 b).2.1⟩, (h2 b).1, (h2 b).2.1⟩) (y := (l₀, T₀)) ⟨hl, hT⟩
  exact ⟨fun z b => (L z b).1, fun z b => (L z b).2, fun z b => (h z b).1, fun z b => (h z b).2,
    congrArg Prod.fst e, congrArg Prod.snd e⟩

/-- The bounded solution of (4.3) for a given solution of (4.2). -/
theorem companion_line {z b : ℝ} {l₀ : ℕ → ℝ → ℝ} (hl : Class44 z l₀ ∧ Eq42 sLin 1 b l₀) :
    ∃ T₀, BddRows T₀ ∧ Eq43 sLin l₀ T₀ := by
  obtain ⟨l, T, h1, h2, _⟩ := lemma_4_1_isotropic z
  have e := (h1 b).2.2 _ hl.1 hl.2
  exact ⟨T b, linear_iff.1 ((linear_iff.2 ⟨(h2 b).1, (h2 b).2.1⟩).congr fun i hi y => by rw [e i hi])⟩

/-- Some family of solutions. -/
theorem exists_line : ∃ l T : ℝ → ℝ → ℕ → ℝ → ℝ, VariationalStatement volume sLin aLin 1 l T := by
  obtain ⟨l₀, T₀, h1, h2, _⟩ := lemma_4_1_isotropic 0
  obtain ⟨l, T, hl, hT, -⟩ := family_line ⟨(h1 0).1, (h1 0).2.1⟩ ⟨(h2 0).1, (h2 0).2.1⟩
  exact ⟨l, T, variational_line hl hT⟩

end Line

section Circle
variable {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
include hΔ ht

theorem variational_circle (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) :
    VariationalStatement volume (sCir t) (aCir t) (Real.sinh t) l T := by
  subst ht
  rw [sCir_eq] at hl hT ⊢
  exact TBA.prop_4_3_easyAxis hΔ (fun z b => nonlinear_iff.2 (hl z b)) fun z b => linear_iff.2 (hT z b)

theorem field_circle (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) :
    FieldStatement volume (sCir t) (aCir t) (Real.sinh t) l T := by
  subst ht
  rw [sCir_eq] at hl hT ⊢
  exact TBA.field_easyAxis hΔ (fun z b => nonlinear_iff.2 (hl z b)) fun z b => linear_iff.2 (hT z b)

theorem family_circle {z b : ℝ} {l₀ T₀ : ℕ → AddCircle (2 * π) → ℝ}
    (hl : Class44 z l₀ ∧ Eq42 (sCir t) (Real.sinh t) b l₀) (hT : BddRows T₀ ∧ Eq43 (sCir t) l₀ T₀) :
    ∃ l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ,
      (∀ z b, Class44 z (l z b) ∧ Eq42 (sCir t) (Real.sinh t) b (l z b)) ∧
      (∀ z b, BddRows (T z b) ∧ Eq43 (sCir t) (l z b) (T z b)) ∧ l z b = l₀ ∧ T z b = T₀ := by
  obtain ⟨L, h, e⟩ := through (P := fun z b (y : (ℕ → AddCircle (2 * π) → ℝ) × (ℕ → AddCircle (2 * π) → ℝ)) =>
    (Class44 z y.1 ∧ Eq42 (sCir t) (Real.sinh t) b y.1) ∧ BddRows y.2 ∧ Eq43 (sCir t) y.1 y.2) (fun z b => by
      obtain ⟨l, T, h1, h2, _⟩ := lemma_4_1_easyAxis hΔ ht z
      exact ⟨(l b, T b), ⟨(h1 b).1, (h1 b).2.1⟩, (h2 b).1, (h2 b).2.1⟩) (y := (l₀, T₀)) ⟨hl, hT⟩
  exact ⟨fun z b => (L z b).1, fun z b => (L z b).2, fun z b => (h z b).1, fun z b => (h z b).2,
    congrArg Prod.fst e, congrArg Prod.snd e⟩

theorem companion_circle {z b : ℝ} {l₀ : ℕ → AddCircle (2 * π) → ℝ}
    (hl : Class44 z l₀ ∧ Eq42 (sCir t) (Real.sinh t) b l₀) : ∃ T₀, BddRows T₀ ∧ Eq43 (sCir t) l₀ T₀ := by
  obtain ⟨l, T, h1, h2, _⟩ := lemma_4_1_easyAxis hΔ ht z
  have e := (h1 b).2.2 _ hl.1 hl.2
  exact ⟨T b, linear_iff.1 ((linear_iff.2 ⟨(h2 b).1, (h2 b).2.1⟩).congr fun i hi y => by rw [e i hi])⟩

theorem exists_circle : ∃ l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ,
    VariationalStatement volume (sCir t) (aCir t) (Real.sinh t) l T := by
  obtain ⟨l₀, T₀, h1, h2, _⟩ := lemma_4_1_easyAxis hΔ ht 0
  obtain ⟨l, T, hl, hT, -⟩ := family_circle hΔ ht ⟨(h1 0).1, (h1 0).2.1⟩ ⟨(h2 0).1, (h2 0).2.1⟩
  exact ⟨l, T, variational_circle hΔ ht hl hT⟩

end Circle

/-! ### Magnetization, energy and entropy -/

/-- (4.7) (eq:massaxis, thermal/06_hyperbolic.tex:91-102) at Δ = 1.  For a competitor with ρ = T - H the masses m_0 = 1,
m_j = ∫H_j satisfy m_{j+1} - 2m_j + m_{j-1} = 2∫ρ_j.  They decrease to some c ≥ 0, n(m_n - m_{n+1}) → 0, and
Σ_j j∫ρ_j = (1-c)/2. -/
theorem eq_4_7_isotropic {H T : ℕ → ℝ → ℝ} (h : Competes sLin H T) :
    (∀ j, 1 ≤ j → Integrable (fun x => T j x - H j x) ∧
      massM H (j+1) - 2 * massM H j + massM H (j-1) = 2 * ∫ x, (T j x - H j x)) ∧
    Antitone (massM H) ∧ Tendsto (fun n : ℕ => n * (massM H n - massM H (n+1))) atTop (𝓝 0) ∧
    ∃ c, 0 ≤ c ∧ Tendsto (massM H) atTop (𝓝 c) ∧
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T (j+1) x - H (j+1) x)) ((1 - c) / 2) := by
  obtain ⟨l, L, hV⟩ := exists_line
  exact mass_of hV h

/-- (4.7) (eq:massaxis, thermal/06_hyperbolic.tex:91-102) for Δ > 1; the assertions are those of `eq_4_7_isotropic`. -/
theorem eq_4_7_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {H T : ℕ → AddCircle (2 * π) → ℝ}
    (h : Competes (sCir t) H T) :
    (∀ j, 1 ≤ j → Integrable (fun x => T j x - H j x) ∧
      massM H (j+1) - 2 * massM H j + massM H (j-1) = 2 * ∫ x, (T j x - H j x)) ∧
    Antitone (massM H) ∧ Tendsto (fun n : ℕ => n * (massM H n - massM H (n+1))) atTop (𝓝 0) ∧
    ∃ c, 0 ≤ c ∧ Tendsto (massM H) atTop (𝓝 c) ∧
      HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T (j+1) x - H (j+1) x)) ((1 - c) / 2) := by
  obtain ⟨l, L, hV⟩ := exists_circle hΔ ht
  exact mass_of hV h

/-- (4.7) at equilibrium and z = 0 (thermal/06_hyperbolic.tex:101-102), Δ = 1: here c = 0, that is, ∫H_j → 0, and
Σ_j j∫ρ_j = 1/2 with ρ = T - H. -/
theorem eq_4_7_zero_isotropic {b : ℝ} {l T : ℕ → ℝ → ℝ} (hl : Class44 0 l) (h42 : Eq42 sLin 1 b l)
    (hT : BddRows T) (h43 : Eq43 sLin l T) : Tendsto (fun j => ∫ x, hole l T j x) atTop (𝓝 0) ∧
    HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T (j+1) x - hole l T (j+1) x)) (1 / 2) := by
  obtain ⟨L, T', h1, h2, rfl, rfl⟩ := family_line ⟨hl, h42⟩ ⟨hT, h43⟩
  exact zero_of (variational_line h1 h2) b

/-- (4.7) at equilibrium and z = 0 (thermal/06_hyperbolic.tex:101-102), Δ > 1: here c = 0, that is, ∫H_j → 0, and
Σ_j j∫ρ_j = 1/2 with ρ = T - H. -/
theorem eq_4_7_zero_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b : ℝ}
    {l T : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 0 l) (h42 : Eq42 (sCir t) (Real.sinh t) b l)
    (hT : BddRows T) (h43 : Eq43 (sCir t) l T) : Tendsto (fun j => ∫ x, hole l T j x) atTop (𝓝 0) ∧
    HasSum (fun j : ℕ => ((j:ℝ) + 1) * ∫ x, (T (j+1) x - hole l T (j+1) x)) (1 / 2) := by
  obtain ⟨L, T', h1, h2, rfl, rfl⟩ := family_circle hΔ ht ⟨hl, h42⟩ ⟨hT, h43⟩
  exact zero_of (variational_circle hΔ ht h1 h2) b

/-- (4.8) (eq:energyaxis, thermal/06_hyperbolic.tex:102-112) at Δ = 1.  For a competitor with ρ = T - H the energy
e' = 4π Σ_j ∫a_jρ_j is a convergent series and equals e_* - 4π(s*H_1)(0), where e_* = 4π(s*a_1)(0). -/
theorem eq_4_8_isotropic {H T : ℕ → ℝ → ℝ} (h : Competes sLin H T) :
    (∀ j, 1 ≤ j → Integrable fun x => aLin j x * (T j x - H j x)) ∧
    (Summable fun j : ℕ => ∫ x, aLin (j+1) x * (T (j+1) x - H (j+1) x)) ∧
    energyE aLin 1 H T = 4 * π * (∫ y, sLin (0 - y) * aLin 1 y) - 4 * π * ∫ y, sLin (0 - y) * H 1 y := by
  obtain ⟨l, L, hV⟩ := exists_line
  simpa only [mul_one] using energy_of hV h

/-- (4.8) (eq:energyaxis, thermal/06_hyperbolic.tex:102-112) for Δ > 1.  For a competitor with ρ = T - H the energy
e' = 4πg Σ_j ∫a_jρ_j is a convergent series and equals e_* - 4πg(s*H_1)(0), where e_* = 4πg(s*a_1)(0). -/
theorem eq_4_8_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {H T : ℕ → AddCircle (2 * π) → ℝ}
    (h : Competes (sCir t) H T) :
    (∀ j, 1 ≤ j → Integrable fun x => aCir t j x * (T j x - H j x)) ∧
    (Summable fun j : ℕ => ∫ x, aCir t (j+1) x * (T (j+1) x - H (j+1) x)) ∧
    energyE (aCir t) (Real.sinh t) H T = 4 * π * Real.sinh t * (∫ y, sCir t (0 - y) * aCir t 1 y) -
      4 * π * Real.sinh t * ∫ y, sCir t (0 - y) * H 1 y := by
  obtain ⟨l, L, hV⟩ := exists_circle hΔ ht
  exact energy_of hV h

/-- (4.10) (eq:bdent, thermal/06_hyperbolic.tex:123-135) at Δ = 1, for the solution l of (4.2), (4.4) at real b, z and
a competitor H, T with ρ = T - H: through every row n ≥ 1
Σ_{j≤n} ∫T_jH₂(ρ_j/T_j) ≤ Σ_{j≤n} ∫(T_jh_j - H_jl_j) = (s*h_1)(0) - 4πb(s*H_1)(0) + R_n, h_j = log(1+e^{l_j}),
and R_n → -|z|c/2 for c = lim_j ∫H_j. -/
theorem eq_4_10_isotropic {b z : ℝ} {l : ℕ → ℝ → ℝ} (hl : Class44 z l) (h42 : Eq42 sLin 1 b l)
    {H T : ℕ → ℝ → ℝ} (h : Competes sLin H T) :
    (∀ j, 1 ≤ j → Integrable (fun x => T j x * H2 ((T j x - H j x) / T j x)) ∧
      Integrable fun x => T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) ∧
    (∀ n, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, ∫ x, T j x * H2 ((T j x - H j x) / T j x) ≤
        ∑ j ∈ Finset.Icc 1 n, ∫ x, (T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) ∧
      ∑ j ∈ Finset.Icc 1 n, ∫ x, (T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) =
        (∫ y, sLin (0 - y) * Real.log (1 + Real.exp (l 1 y))) - 4 * π * b * (∫ y, sLin (0 - y) * H 1 y) +
          remR sLin H l n) ∧
    ∀ c, Tendsto (fun j => ∫ x, H j x) atTop (𝓝 c) → Tendsto (remR sLin H l) atTop (𝓝 (-(|z| * c / 2))) := by
  obtain ⟨T₀, h0⟩ := companion_line ⟨hl, h42⟩
  obtain ⟨L, T', h1, h2, rfl, -⟩ := family_line ⟨hl, h42⟩ h0
  simpa only [mul_one] using tangent_of (variational_line h1 h2) z b hl h

/-- (4.10) (eq:bdent, thermal/06_hyperbolic.tex:123-135) for Δ > 1; the assertions are those of `eq_4_10_isotropic`, with
4πbg in place of 4πb. -/
theorem eq_4_10_easyAxis {Δ t : ℝ} (hΔ : 1 < Δ) (ht : t = Real.arcosh Δ) {b z : ℝ}
    {l : ℕ → AddCircle (2 * π) → ℝ} (hl : Class44 z l) (h42 : Eq42 (sCir t) (Real.sinh t) b l)
    {H T : ℕ → AddCircle (2 * π) → ℝ} (h : Competes (sCir t) H T) :
    (∀ j, 1 ≤ j → Integrable (fun x => T j x * H2 ((T j x - H j x) / T j x)) ∧
      Integrable fun x => T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) ∧
    (∀ n, 1 ≤ n →
      ∑ j ∈ Finset.Icc 1 n, ∫ x, T j x * H2 ((T j x - H j x) / T j x) ≤
        ∑ j ∈ Finset.Icc 1 n, ∫ x, (T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) ∧
      ∑ j ∈ Finset.Icc 1 n, ∫ x, (T j x * Real.log (1 + Real.exp (l j x)) - H j x * l j x) =
        (∫ y, sCir t (0 - y) * Real.log (1 + Real.exp (l 1 y))) -
          4 * π * b * Real.sinh t * (∫ y, sCir t (0 - y) * H 1 y) + remR (sCir t) H l n) ∧
    ∀ c, Tendsto (fun j => ∫ x, H j x) atTop (𝓝 c) → Tendsto (remR (sCir t) H l) atTop (𝓝 (-(|z| * c / 2))) := by
  obtain ⟨T₀, h0⟩ := companion_circle hΔ ht ⟨hl, h42⟩
  obtain ⟨L, T', h1, h2, rfl, -⟩ := family_circle hΔ ht ⟨hl, h42⟩ h0
  exact tangent_of (variational_circle hΔ ht h1 h2) z b hl h

#print axioms eq_4_7_isotropic
#print axioms eq_4_7_easyAxis
#print axioms eq_4_7_zero_isotropic
#print axioms eq_4_7_zero_easyAxis
#print axioms eq_4_8_isotropic
#print axioms eq_4_8_easyAxis
#print axioms eq_4_10_isotropic
#print axioms eq_4_10_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
