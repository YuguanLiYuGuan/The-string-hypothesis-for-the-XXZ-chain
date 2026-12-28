import Bridge.SixChainEvents

/-!
Theorems 6.1 and 6.2 (13b_precision.tex, l. 5-15; 13c_distinct.tex, l. 2-7) for the laws of Theorem A in the notation of the
statement files, from the corresponding statements for chains with fixed boundary terms (`Chains`).

The exponents are chosen before the law and before the sequence h_L: for the laws conditioned on N = M_L, all sequences M_L/L → ν,
and for the full Gibbs law they are the same.

* `run_line`, `run_circle`: the strings of Theorem 6.1 with the exponents of Theorem 6.2, for centres in ℝ and in ℝ/2πℤ;
* `run_exp`: the strings of Theorem 6.1 with the exponents of its second sentence.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis Asg Trunc
open Raw (Dn)

section Line
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0)
  (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
  (hw : ∀ n, K.Admits (B n) (w n)) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
  {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}

theorem shift_scale {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) :
    Tendsto (fun L => h L + 1) atTop atTop ∧ Tendsto (fun L => (h L + 1) / (L:ℝ)) atTop (𝓝 0) := by
  refine ⟨tendsto_atTop_add_const_right _ 1 hh, ?_⟩
  have h2 := hh'.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [add_zero] at h2
  exact h2.congr fun L => (add_div _ _ _).symm

include hJ hw h0 h1 hc

/-- **Theorems 6.1 and 6.2 for centres in ℝ and the laws of Theorem A** (Δ = 1 and irrational easy-plane angles).  `hR`, `hP`,
`hF` are the hypotheses on the roots, on the strings over one interval for every sequence h, and on the loss of few strings on
the second scale for h_L = √L, for all chains with fixed boundary terms; `Av d L x j` are the available positions of the type j
for the boundary terms d, the length L and the roots x. -/
theorem run_line {ρ : ι → ℝ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ R.E → Option (ℝ × Z)} {a : ℂ → ℝ × Z}
    {Av : Lim.Ends → ℕ → RootList R → ι → Set ℝ}
    (H : Chart R (e.conv J neg 0) volume len hgt ρ θ ρ (halfR ((e.conv J neg 0).toEnds 0)) {0} pos a id id)
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ C : Chains K ν, C.e.r = e.r → ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
        OnPiece volume len hgt ρ T (Ioo x₁ x₂) (e.r * L) (fun k => pos (C.r L i k)) (Real.exp (-h L)) δ S ∧
          (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0))
    (hF : ∀ i₀, 1 ≤ len i₀ → ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} →
      ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0)) (e.r * L)
            (fun k => pos (C.r L i k)) ε S →
          S.Near hgt (halfR ((e.conv J neg 0).toEnds 0)) (fun k => pos (C.r L i k)) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
          (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) → Sep S →
          ((far S hgt (fun k => pos (C.r L i k)) i₀ (Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (e.r * L : ℕ)})
            atTop (𝓝 0)) :
    ∃ c : ι → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) → ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings R P (e.conv J neg 0) w len θ ρ
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        FixedWith R P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity R P (e.conv J neg 0) (occupiedBy S j) (ρ j) := by
  obtain ⟨c, h2, h3⟩ := fixed_line_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := fun L => Spins (L-2+2)) (n := fun L i => (rootsOf w L i).1) (A := Shifted B (turn neg b) z ν) (r := e.r)
    (rowNumber_pos e) (w := fun L i k => pos ((rootsOf w L i).2 k)) (on_roots hJ B hw h0 h1 hc hR) hD
    (Pos := fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j)
    (fun P hP' h hh hh' x₁ x₂ h12 hx T hT δ hδ => on_piece hJ B hw h0 h1 hc (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j)
      (η := fun L => Real.exp (-h L)) (fun C hC => hP C hC h hh hh' x₁ x₂ h12 hx T hT δ hδ) P hP')
    fun i hi x₁ x₂ h12 hx => on_far hJ B hw h0 h1 hc (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j)
      (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (hF i hi x₁ x₂ h12 hx)
  refine ⟨fun j a₁ a₂ => c j (id '' Icc a₁ a₂) / 2, fun _ _ _ => half_pos (h2 _ _), fun P hP' h hh hh' => ?_⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨P, hP', rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j)
      (fun L => h L + 1) S := by
    rintro _ rfl
    exact h4
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.fixed (P := P) (w := w) (S := S) (c := c) h2 h5
  exact ⟨fun n i => toChoice id (S (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_line (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S)
      h7 hD hj fun x hx => (H.inner x hx).1⟩

/-- **Theorem 6.1, both parts, for the laws of Theorem A** (rational easy-plane angles), from the strings over one interval. -/
theorem run_exp {ρ : ι → ℝ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ R.E → Option (ℝ × Z)} {a : ℂ → ℝ × Z}
    {Av : Lim.Ends → ℕ → RootList R → ι → Set ℝ}
    (H : Chart R (e.conv J neg 0) volume len hgt ρ θ ρ (halfR ((e.conv J neg 0).toEnds 0)) {0} pos a id id)
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ x₁ x₂ : ℝ, x₁ < x₂ → Icc x₁ x₂ ⊆ halfR ((e.conv J neg 0).toEnds 0) \ {0} → ∀ C : Chains K ν, C.e.r = e.r →
      ∃ c : ℝ, 0 < c ∧ ∀ y₁ y₂ : ℝ, y₁ < y₂ → Icc y₁ y₂ ⊆ Ioo x₁ x₂ → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) → ∀ δ : ℝ, 0 < δ →
        Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
          OnPiece volume len hgt ρ T (Ioo y₁ y₂) (e.r * L) (fun k => pos (C.r L i k)) (Real.exp (-c * L)) δ S ∧
            (∀ s, S.c s ≠ 0 ∧ S.c s ∈ Av C.e L (C.list L i) (S.t s)) ∧ Sep S}) atTop (𝓝 0)) :
    ∃ c : ℝ → ℝ → ℝ, (∀ a₁ a₂, 0 < c a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) → ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings R P (e.conv J neg 0) w len θ ρ
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        ExpWith R P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity R P (e.conv J neg 0) (occupiedBy S j) (ρ j) := by
  obtain ⟨c, h2, h3⟩ := exp_line_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := fun L => Spins (L-2+2)) (n := fun L i => (rootsOf w L i).1) (A := Shifted B (turn neg b) z ν) (r := e.r)
    (rowNumber_pos e) (w := fun L i k => pos ((rootsOf w L i).2 k)) (on_roots hJ B hw h0 h1 hc hR) hD
    (Pos := fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j) fun x₁ x₂ h12 hx => by
      obtain ⟨c, h4, h5⟩ := on_expPiece hJ B hw h0 h1 hc (Av := fun d L x j y => y ≠ 0 ∧ y ∈ Av d L x j) (lam := volume)
        (β := {q : (ℝ × ℝ) × Finset ι × ℝ // q.1.1 < q.1.2 ∧ Icc q.1.1 q.1.2 ⊆ Ioo x₁ x₂ ∧ (∀ i ∈ q.2.1, 1 ≤ len i) ∧ 0 < q.2.2})
        (len := len) (hgt := hgt) (ρ := ρ) (pos := pos) (T := fun q => q.1.2.1) (U := fun q => Ioo q.1.1.1 q.1.1.2)
        (δ := fun q => q.1.2.2) fun C hC => by
          obtain ⟨c, h4, h5⟩ := hP x₁ x₂ h12 hx C hC
          exact ⟨c, h4, fun q => h5 _ _ q.2.1 q.2.2.1 _ q.2.2.2.1 _ q.2.2.2.2⟩
      exact ⟨c, h4, fun P hP' y₁ y₂ a1 a2 T a3 δ a4 => h5 P hP' ⟨((y₁, y₂), T, δ), a1, a2, a3, a4⟩⟩
  refine ⟨fun a₁ a₂ => c (id '' Icc a₁ a₂) / 2, fun _ _ => half_pos (h2 _), fun P hP' h hh hh' => ?_⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨P, hP', rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfR ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => x ≠ 0 ∧ x ∈ Av (bdryOf B L i) L (rootsOf w L i) j)
      (fun L => h L + 1) S := by
    rintro _ rfl
    exact h4
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.exp (P := P) (w := w) (S := S) (c := c) h2 h5
  exact ⟨fun n i => toChoice id (S (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_line (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S)
      h7 hD hj fun x hx => (H.inner x hx).1⟩

end Line

/-- The point c of ℝ/2πℤ with the representative 0 < x ≤ 2π satisfies x ∈ A, x ≠ π and x ≠ 2π. -/
def InCirc (A : Set ℝ) (c : Circ) : Prop := Real.sin (Regime.rep c) ≠ 0 ∧ Regime.rep c ∈ A

section Circle
variable {Δ' : ℝ} {K : Rules (trigonometric Δ')} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0)
  (B : ∀ n, JointBasis J h' (turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ (trigonometric Δ').E}
  (hw : ∀ n, K.Admits (B n) (w n)) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs (turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
  {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {len : ι → ℕ} {hgt : ι → ℕ → Z}
include hJ hw h0 h1 hc

/-- **Theorems 6.1 and 6.2 for centres in ℝ/2πℤ and the laws of Theorem A** (Δ > 1), as `run_line`.  The centres are
represented by 0 < x ≤ 2π. -/
theorem run_circle {ρ : ι → Circ → ℝ} {θ : ι → ℕ → ℝ} {pos : ℂ ⊕ (trigonometric Δ').E → Option (Circ × Z)} {a : ℂ → Circ × Z}
    {Av : Lim.Ends → ℕ → RootList (trigonometric Δ') → ι → Set ℝ}
    (H : Chart (trigonometric Δ') (e.conv J neg 0) volume len hgt ρ θ (fun j x => ρ j (x : Circ))
      (halfC ((e.conv J neg 0).toEnds 0)) {0, ((π:ℝ) : Circ)} pos a Regime.rep fun x => (x : Circ))
    (hD : Dn volume len ρ)
    (hR : ∀ C : Chains K ν, C.e.r = e.r →
      RootsTo (C.law Δ b) (fun L => e.r * L) (fun L i k => pos (C.r L i k)) (strP volume len hgt ρ))
    (hP : ∀ C : Chains K ν, C.e.r = e.r → ∀ h : ℕ → ℝ, Tendsto h atTop atTop → Tendsto (fun L => h L / L) atTop (𝓝 0) →
      ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) →
      (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC ((e.conv J neg 0).toEnds 0) → ∀ T : Finset ι, (∀ i ∈ T, 1 ≤ len i) →
      ∀ δ : ℝ, 0 < δ → Tendsto (fun L => C.law Δ b L {i | ¬ ∃ S,
        OnPiece volume len hgt ρ T ((fun x : ℝ => (x : Circ)) '' Ioo x₁ x₂) (e.r * L) (fun k => pos (C.r L i k))
          (Real.exp (-h L)) δ S ∧ (∀ s, InCirc (Av C.e L (C.list L i) (S.t s)) (S.c s)) ∧ Sep S})
            atTop (𝓝 0))
    (hF : ∀ i₀, 1 ≤ len i₀ → ∀ x₁ x₂ : ℝ, x₁ < x₂ → (0 < x₁ ∧ x₂ < π ∨ π < x₁ ∧ x₂ < 2 * π) →
      (fun x : ℝ => (x : Circ)) '' Icc x₁ x₂ ⊆ halfC ((e.conv J neg 0).toEnds 0) →
      ∀ C : Chains K ν, C.e.r = e.r → ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧
        Tendsto (fun L => C.law Δ b L {i | ¬ ∀ S, Fits volume len hgt ρ (halfC ((e.conv J neg 0).toEnds 0)) (e.r * L)
            (fun k => pos (C.r L i k)) ε S →
          S.Near hgt (halfC ((e.conv J neg 0).toEnds 0)) (fun k => pos (C.r L i k)) (Real.exp (-(10 * bL (√(L:ℝ)) L))) →
          (∀ s, InCirc (Av C.e L (C.list L i) (S.t s)) (S.c s)) → Sep S →
          ((far S hgt (fun k => pos (C.r L i k)) i₀ ((fun x : ℝ => (x : Circ)) '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤
            κ * (e.r * L : ℕ)}) atTop (𝓝 0)) :
    ∃ c : ι → ℝ → ℝ → ℝ, (∀ j a₁ a₂, 0 < c j a₁ a₂) ∧ ∀ P ∈ Laws B (turn neg b) z ν, ∀ h : ℕ → ℝ, Tendsto h atTop atTop →
      Tendsto (fun L => h L / L) atTop (𝓝 0) → ∃ S : ∀ n i, Choice len (e.r * (B n).minority i),
        StrongStrings (trigonometric Δ') P (e.conv J neg 0) w len θ (fun j x => ρ j (x : Circ))
          (fun n i j => Av ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩ j) h S ∧
        FixedWith (trigonometric Δ') P (e.conv J neg 0) w len θ c S ∧
        ∀ j, 1 ≤ len j → HasDensity (trigonometric Δ') P (e.conv J neg 0) (occupiedBy S j) fun x => ρ j (x : Circ) := by
  obtain ⟨c, h2, h3⟩ := fixed_circle_family (len := len) (hgt := hgt) ((e.conv J neg 0).toEnds 0)
    (Ω := fun L => Spins (L-2+2)) (n := fun L i => (rootsOf w L i).1) (A := Shifted B (turn neg b) z ν) (r := e.r)
    (rowNumber_pos e) (w := fun L i k => pos ((rootsOf w L i).2 k)) (on_roots hJ B hw h0 h1 hc hR) hD
    (Pos := fun L i j x => InCirc (Av (bdryOf B L i) L (rootsOf w L i) j) x)
    (fun P hP' h hh hh' x₁ x₂ h12 hx hx' T hT δ hδ => on_piece hJ B hw h0 h1 hc
      (Av := fun d L x j y => InCirc (Av d L x j) y)
      (η := fun L => Real.exp (-h L)) (fun C hC => hP C hC h hh hh' x₁ x₂ h12 hx hx' T hT δ hδ) P hP')
    fun i hi x₁ x₂ h12 hx hx' => on_far hJ B hw h0 h1 hc (Av := fun d L x j y => InCirc (Av d L x j) y)
      (η := fun L => Real.exp (-(10 * bL (√(L:ℝ)) L))) (hF i hi x₁ x₂ h12 hx hx')
  refine ⟨fun j a₁ a₂ => c j ((fun x : ℝ => (x : Circ)) '' Icc a₁ a₂) / 2, fun _ _ _ => half_pos (h2 _ _),
    fun P hP' h hh hh' => ?_⟩
  obtain ⟨S, h4, h5⟩ := h3 _ ⟨P, hP', rfl⟩ _ (shift_scale hh hh').1 (shift_scale hh hh').2
  have h6 : ∀ r', r' = e.r → Strong (fun L => P (L-2)) r' volume len hgt ρ (halfC ((e.conv J neg 0).toEnds 0))
      (fun L i k => pos (w (L-2) i k)) (fun L i j x => InCirc (Av (bdryOf B L i) L (rootsOf w L i) j) x)
      (fun L => h L + 1) S := by
    rintro _ rfl
    exact h4
  have h7 := h6 _ (e.conv_r J neg 0)
  have h8 := H.fixed (P := P) (w := w) (S := S) (c := c) h2 h5
  exact ⟨fun n i => toChoice Regime.rep (S (n+2) i), H.strong h7 fun _ _ _ _ _ h9 => h9.2, h8, fun j hj =>
    Strong.occupied_circle (P := P) (m := fun n i => e.r * (B n).minority i) (w := fun L i k => pos (w (L-2) i k)) (S := S)
      h7 hD hj⟩

end Circle

#print axioms run_line
#print axioms run_exp
#print axioms run_circle
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
