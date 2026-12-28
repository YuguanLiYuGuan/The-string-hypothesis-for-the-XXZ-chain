import Bridge.SixScale

/-!
Theorem 6.2: the strings of a fixed type on the second scale, 13c_distinct.tex:234-272, in probability.

`far_of_contours`: let the contours of `Trunc.Contours` for a finite set T of types with i ∈ T be given on an interval of centres
that contains [x₁,x₂] in its interior, and let the positions of row i and of every other row have o(N) pairs at distance o(1/N).
There is c > 0, depending on the type and the interval only, such that for every κ > 0 all but κN strings of type i with centre
over [x₁,x₂] have a deviation at most e^{-cL}, with probability tending to one, for every family of strings that satisfies
Theorem A up to a small error and has the deviations e^{-10 b_L} of the first scale.  This is the hypothesis `hF` of
`fixed_line_uniform` and `fixed_circle_uniform`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc
open Har (Rect Rect_open)
open Inv (CRect)
open XXZ.Step70.Angles

/-- The numbers of the strings that are given up, together at most κN. -/
theorem loss_sum {𝔐 : Finset (Set ℂ)} {N M L ε₁ κ δ f g : ℝ} (hN : 0 < N) (hM : 0 < M) (hLN : L ≤ N) (hε : 0 ≤ ε₁)
    (h1 : (𝔐.card : ℝ) ≤ ε₁ * L) (h2 : ∑ D ∈ 𝔐, diam D ≤ ε₁) (h3 : N * (20 * δ) * M ≤ 1/2) (h4 : 2 * ε₁ * (1 + M) = κ/4)
    (h5 : f ≤ κ/2 * N) (h6 : g ≤ κ/8 * N) (hκ : 0 < κ) :
    ∑ D ∈ 𝔐, (1 + 2 * (diam D + 2 * (10 * δ)) / (1 / (N * M))) + f + g ≤ κ * N := by
  have e1 : ∀ D ∈ 𝔐, 1 + 2 * (diam D + 2 * (10 * δ)) / (1 / (N * M)) ≤ 2 + 2 * (N * M) * diam D := fun D _ => by
    rw [div_div_eq_mul_div, div_one]
    nlinarith
  have e2 : ∑ D ∈ 𝔐, (1 + 2 * (diam D + 2 * (10 * δ)) / (1 / (N * M))) ≤ 𝔐.card * 2 + 2 * (N * M) * ∑ D ∈ 𝔐, diam D := by
    refine (Finset.sum_le_sum e1).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  have e3 : 2 * (N * M) * ∑ D ∈ 𝔐, diam D ≤ 2 * (N * M) * ε₁ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have e4 : ε₁ * L ≤ ε₁ * N := mul_le_mul_of_nonneg_left hLN hε
  have e5 : 2 * ε₁ * (1 + M) * N = κ/4 * N := by rw [h4]
  nlinarith [mul_pos hκ hN]

theorem eta_le {B : ℝ} (hB : 1 ≤ B) : 2 * Real.exp (-(10 * B)) ≤ Real.exp (-2 * B) := by
  have h1 : Real.exp (-(10 * B)) = Real.exp (-(8 * B)) * Real.exp (-2 * B) := by
    rw [← Real.exp_add]
    ring_nf
  have h2 : Real.exp (-(8 * B)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
  have h3 := Real.exp_neg_one_lt_half
  rw [h1, ← mul_assoc]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (by linarith)

theorem second_le {s c γ b ℓ : ℝ} (hb : 0 < b) (hℓ : 0 ≤ ℓ) (hc : c ≤ γ/2)
    (h : (4 * s + 3 / b) * Real.exp (-(c/2 * ℓ)) ≤ 1) :
    4 * s * Real.exp (-(c * ℓ)) + 3 * Real.exp (-(γ/2 * ℓ)) / b ≤ Real.exp (-(c/2) * ℓ) := by
  have h1 : Real.exp (-(γ/2 * ℓ)) ≤ Real.exp (-(c * ℓ)) := Real.exp_le_exp.2 (by nlinarith)
  have h2 : Real.exp (-(c * ℓ)) = Real.exp (-(c/2 * ℓ)) * Real.exp (-(c/2) * ℓ) := by
    rw [← Real.exp_add]
    ring_nf
  calc _ ≤ 4 * s * Real.exp (-(c * ℓ)) + 3 * Real.exp (-(c * ℓ)) / b := by gcongr
    _ = (4 * s + 3 / b) * Real.exp (-(c/2 * ℓ)) * Real.exp (-(c/2) * ℓ) := by rw [h2]; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le h

/-! ### All strings of one type -/

section Prob
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {T : Finset ι}
  {E : ι → Finset Z} {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ}
  {P : ∀ L, Measure (Ω L)} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {q : ℕ}

/-- N δ_L → 0 for N = qL and δ_L = e^{-2b_L}. -/
theorem scale_small {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L : ℕ => h L / L) atTop (𝓝 0)) (q : ℕ)
    (C : ℝ) : Tendsto (fun L : ℕ => ((q * L : ℕ) : ℝ) * (C * Real.exp (-2 * bL (h L) L))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ => |(q:ℝ) * C| * Real.exp (-2 * h L)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp (hh.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))).const_mul |(q:ℝ) * C|
    simpa using this
  refine squeeze_zero_norm' ?_ h1
  filter_upwards [n_delta (n := fun L : ℕ => L) (h := h) (F := atTop) tendsto_id hh hh'] with L hL
  have e : ((q * L : ℕ) : ℝ) * (C * Real.exp (-2 * bL (h L) L)) = (q * C) * (L * Real.exp (-2 * bL (h L) L)) := by
    push_cast
    ring
  rw [e, norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left hL (abs_nonneg _)

/-- **The roots outside the strings of finitely many types**: for κ > 0 there are a finite set T₁ of types and ε > 0 such that,
with probability tending to one, for every family of strings that satisfies Theorem A up to ε at most κN/2 roots over G₀ belong
to no string with a type in T₁. -/
theorem foreign_likely [Nonempty X] (hq : 0 < q) (hR : RootsTo P (fun L => q * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ)
    {G₀ : Set X} (hG₀ : lam (frontier G₀) = 0) {κ : ℝ} (hκ : 0 < κ) :
    ∃ T₁ : Finset ι, (∀ k ∈ T₁, 1 ≤ len k) ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a : Σ L, Ω L in likely P, ∀ S : Strings len X (n a.1 a.2),
      Fits lam len hgt ρ G₀ (q * a.1) (w a.1 a.2) ε S → ((foreign S (w a.1 a.2) G₀ T₁).ncard : ℝ) ≤ κ/2 * (q * a.1 : ℕ) := by
  classical
  obtain ⟨T₁, hT₁, m1, -⟩ := types (hgt := hgt) hD hG₀ (show 0 < κ/8 by linarith)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = ∑ k ∈ T₁, (len k : ℝ) := ⟨_, rfl⟩
  have hΛ0 : 0 ≤ Λ := hΛ ▸ Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨T₁, hT₁, κ / (8 * (Λ + 1)), by positivity, ?_⟩
  have hεΛ : κ / (8 * (Λ + 1)) * Λ ≤ κ/8 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hU : IsOpen ((closure G₀)ᶜ ×ˢ (univ : Set Z)) := isClosed_closure.isOpen_compl.prod isOpen_univ
  have n1 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ (hits (w a.1 a.2) ((closure G₀)ᶜ ×ˢ (univ : Set Z)) : ℝ) / (q * a.1 : ℕ) <
      (strP lam len hgt ρ).real ((closure G₀)ᶜ ×ˢ univ) - κ/8 := by
    change Tendsto (fun L => P L {ω | ¬ ¬ (hits (w L ω) ((closure G₀)ᶜ ×ˢ (univ : Set Z)) : ℝ) / (q * L : ℕ) <
      (strP lam len hgt ρ).real ((closure G₀)ᶜ ×ˢ univ) - κ/8}) atTop (𝓝 0)
    simpa only [not_not] using hR.lower _ hU (κ/8) (by linarith)
  have n2 : ∀ᶠ a : Σ L, Ω L in likely P, ¬ κ/8 ≤ |(n a.1 a.2 : ℝ) / (q * a.1 : ℕ) - (strP lam len hgt ρ).real univ| := by
    change Tendsto (fun L => P L {ω | ¬ ¬ κ/8 ≤ |(n L ω : ℝ) / (q * L : ℕ) - (strP lam len hgt ρ).real univ|}) atTop (𝓝 0)
    simpa only [not_not] using hR.total (κ/8) (by linarith)
  filter_upwards [n1, n2, (likely_fst P (X := fun L => L) tendsto_id).eventually_ge_atTop 1] with a n1 n2 e0 S hFit
  have hNN : 0 < q * a.1 := Nat.mul_pos hq e0
  have hN0 : (0:ℝ) < ((q * a.1 : ℕ) : ℝ) := by exact_mod_cast hNN
  have g1 := foreign_le hNN hFit hT₁
  rw [not_lt, le_div_iff₀ hN0] at n1
  have g2 := (abs_lt.1 (not_le.1 n2)).2
  have g3 : (n a.1 a.2 : ℝ) / ((q * a.1 : ℕ) : ℝ) ≤ (strP lam len hgt ρ).real univ + κ/8 := by linarith
  rw [div_le_iff₀ hN0] at g3
  have g4 : ∑ k ∈ T₁, (len k : ℝ) * (((∫ x in G₀, ρ k x ∂lam) - κ / (8 * (Λ + 1))) * ((q * a.1 : ℕ) : ℝ)) =
      (∑ k ∈ T₁, (len k : ℝ) * ∫ x in G₀, ρ k x ∂lam) * ((q * a.1 : ℕ) : ℝ) -
        κ / (8 * (Λ + 1)) * Λ * ((q * a.1 : ℕ) : ℝ) := by
    rw [hΛ, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [g4] at g1
  have g5 := mul_le_mul_of_nonneg_right m1 hN0.le
  have g6 := mul_le_mul_of_nonneg_right hεΛ hN0.le
  rw [sub_mul, sub_mul] at g5
  linarith

/-- The smallness conditions of the two scales hold with probability tending to one (they concern L only). -/
theorem scales_likely {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L : ℕ => h L / L) atTop (𝓝 0))
    {b₀ M γ c ε₀ y : ℝ} (hγ : 0 < γ) (hc : 0 < c) {s : ℕ} (hs : 2 * s * c < γ/2) (hε₀ : 0 < ε₀) (hy : 0 < y) :
    ∀ᶠ a : Σ L, Ω L in likely P, M * (3 * Real.exp (-(γ/2 * a.1))) / b₀^2 < y ∧
      3 * Real.exp (-(γ/2 * a.1)) / b₀ ≤ Real.exp (-2 * bL (h a.1) a.1) ∧ (4 * s + 3 / b₀) * Real.exp (-(c/2 * a.1)) ≤ 1 ∧
      Real.exp (-((γ/2 - 2 * s * c) * a.1)) ≤ ε₀ ∧ 20 * Real.exp (-2 * bL (h a.1) a.1) < y ∧
      ((q * a.1 : ℕ) : ℝ) * (20 * Real.exp (-2 * bL (h a.1) a.1)) * M < 1/2 ∧ 1 ≤ bL (h a.1) a.1 ∧ (1:ℝ) ≤ a.1 := by
  have hL0 : Tendsto (fun a : Σ L, Ω L => a.1) (likely P) atTop := likely_fst P tendsto_id
  have hL : Tendsto (fun a : Σ L, Ω L => (a.1 : ℝ)) (likely P) atTop := likely_fst P tendsto_natCast_atTop_atTop
  have hha : Tendsto (fun a : Σ L, Ω L => h a.1) (likely P) atTop := likely_fst P hh
  have hha' : Tendsto (fun a : Σ L, Ω L => h a.1 / (a.1 : ℝ)) (likely P) (𝓝 0) := likely_fst P hh'
  have hbL := (bL_scales hL0 hha hha').1
  have hexp : ∀ x : ℝ, 0 < x → Tendsto (fun a : Σ L, Ω L => Real.exp (-(x * a.1))) (likely P) (𝓝 0) := fun x hx =>
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop hx)
  have b1 : Tendsto (fun a : Σ L, Ω L => M * (3 * Real.exp (-(γ/2 * a.1))) / b₀^2) (likely P) (𝓝 0) := by
    simpa using (((hexp (γ/2) (by linarith)).const_mul 3).const_mul M).div_const (b₀^2)
  have b2 : Tendsto (fun a : Σ L, Ω L => 3 / b₀ * (Real.exp (-(γ/2 * a.1)) / Real.exp (-2 * bL (h a.1) a.1))) (likely P)
      (𝓝 0) := by simpa using (exp_div_delta hL0 hha hha' (show 0 < γ/2 by linarith)).const_mul (3 / b₀)
  have b3 : Tendsto (fun a : Σ L, Ω L => (4 * s + 3 / b₀) * Real.exp (-(c/2 * a.1))) (likely P) (𝓝 0) := by
    simpa using (hexp (c/2) (by linarith)).const_mul (4 * (s:ℝ) + 3 / b₀)
  have b4 : Tendsto (fun a : Σ L, Ω L => 20 * Real.exp (-2 * bL (h a.1) a.1)) (likely P) (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (hbL.const_mul_atTop_of_neg (show (-2:ℝ) < 0 by norm_num))).const_mul 20
  have b5 : Tendsto (fun a : Σ L, Ω L => ((q * a.1 : ℕ) : ℝ) * (20 * Real.exp (-2 * bL (h a.1) a.1)) * M) (likely P) (𝓝 0) := by
    simpa using (likely_fst P (scale_small hh hh' q 20)).mul_const M
  filter_upwards [b1.eventually_lt_const hy, b2.eventually_le_const zero_lt_one, b3.eventually_le_const zero_lt_one,
    (hexp (γ/2 - 2 * s * c) (by linarith)).eventually_le_const hε₀, b4.eventually_lt_const hy,
    b5.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num), hbL.eventually_ge_atTop 1, hL.eventually_ge_atTop 1]
    with a e1 e2 e3 e4 e5 e6 e7 e8
  refine ⟨e1, ?_, e3, e4, e5, e6, e7, e8⟩
  rw [← mul_div_assoc, div_le_one (Real.exp_pos _)] at e2
  exact (le_of_eq (by ring)).trans e2

set_option maxHeartbeats 800000 in
/-- **Theorem 6.2 for one type on one interval of centres** (13c_distinct.tex:234-272).  The contours are those of Theorem 6.1
on a larger interval [a₁,a₂], for a finite set T of types with i ∈ T (`hc`, `hPh`, `hMod`, `hLoc`, `hp` as in
`piece_of_contours`), and their points are the translates of the roots and the zeros of the functions 1 + Ψ_k, k ∈ T (`hF`).  For
every other type k the number of the pairs of a position of row i and a position of row k at distance at most ε_L = o(1/N) is
o(N) in probability (`hcl`).  Then there is c > 0 such that for every κ > 0 there is ε > 0 with the following property: with
probability tending to one, for every family of strings that satisfies Theorem A up to the error ε, has the deviations
e^{-10b_L} and has different available positions as centres of the strings of one type, at most κN strings of type i with centre
over [x₁,x₂] have a deviation larger than e^{-cL}. -/
theorem far_of_contours (hC : Coord φ ψ) (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x))
    (hq : 0 < q) (hR : RootsTo P (fun L => q * L) w (strP lam len hgt ρ)) (hD : Dn lam len ρ) {G₀ : Set X}
    (hG₀ : lam (frontier G₀) = 0) (hT : ∀ i ∈ T, 1 ≤ len i) {i : ι} (hi : i ∈ T)
    (hinj : ∀ k k', 1 ≤ k → k ≤ len i → 1 ≤ k' → k' ≤ len i → hgt i k = hgt i k' → k = k')
    (hE : ∀ k, 1 ≤ k → k ≤ len i → hgt i k ∉ E i) {a₁ a₂ x₁ x₂ : ℝ} (h1 : a₁ < x₁) (h12 : x₁ ≤ x₂) (h2 : x₂ < a₂)
    (hφ : InjOn φ (Ioo a₁ a₂)) (hG : φ '' Ioo a₁ a₂ ⊆ G₀) {h : ℕ → ℝ} (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L : ℕ => h L / L) atTop (𝓝 0)) {κ' : (Σ L, Ω L) → Type*} [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ}
    {τ γ : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) {𝒢 : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop}
    (hc : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect a₁ a₂ 0 τ) γ 𝒢)
    {Ψ : ι → (Σ L, Ω L) → ℂ → ℂ} {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {b₀ M : ℝ} (hb : 0 < b₀)
    (hPh : ∀ᶠ a in likely P, ∀ i ∈ T, PhaseOn (Rect a₁ a₂ 0 τ) (σ i) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ i a))
    (hMod : ∀ᶠ a in likely P, ∀ i ∈ T, ∀ x ∈ Ioo (a₁ - τ) (a₂ + τ), |Real.log ‖Ψ i a x‖| ≤ 3 * Real.exp (-(γ/2 * a.1)))
    {ε₀ η₀ : ℝ} (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀)
    (hLoc : ∀ᶠ a : Σ L, Ω L in likely P, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ D, IsCompact D → D ⊆ CRect a₁ a₂ 0 τ →
      (∀ z ∈ frontier D, 𝒢 a ε η₀ z) → ∃ m, Loc φ ψ len hgt T E (w a.1 a.2) (fun i => Ψ i a) D m)
    (hp : ∀ᶠ a : Σ L, Ω L in likely P, ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect a₁ a₂ 0 τ,
      w a.1 a.2 j = some (φ z.re, ψ z.im + θ) → ∃ k, p a k = z) {𝕍 : Type*} [Fintype 𝕍] {θ : 𝕍 → Z}
    (hF : ∀ᶠ a : Σ L, Ω L in likely P, ∃ F, Listed φ ψ (w a.1 a.2) θ T (fun i => Ψ i a) (CRect a₁ a₂ 0 τ) (p a) F)
    {Px : ∀ L, Ω L → ι → X → Prop}
    (hPx : ∀ᶠ a : Σ L, Ω L in likely P, ∀ k ξ, Px a.1 a.2 k ξ → ∀ y ∈ Ioo a₁ a₂, φ y = ξ → Pos (Ψ k a) y)
    (hcl : ∀ k, 1 ≤ len k → k ≠ i → ∀ ε : ℕ → ℝ, Tendsto (fun L : ℕ => ((q * L : ℕ) : ℝ) * ε L) atTop (𝓝 0) → ∀ δ : ℝ, 0 < δ →
      ∀ᶠ a : Σ L, Ω L in likely P,
        (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y} (ε a.1)).Finite ∧
        ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y} (ε a.1)).ncard : ℝ) ≤
          δ * (q * a.1 : ℕ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ κ : ℝ, 0 < κ → ∃ ε : ℝ, 0 < ε ∧ Tendsto (fun L => P L {ω | ¬ ∀ S : Strings len X (n L ω),
      Fits lam len hgt ρ G₀ (q * L) (w L ω) ε S → S.Near hgt G₀ (w L ω) (Real.exp (-(10 * bL (h L) L))) →
      (∀ s, Px L ω (S.t s) (S.c s)) → Sep S →
      ((far S hgt (w L ω) i (φ '' Icc x₁ x₂) (Real.exp (-c * L))).ncard : ℝ) ≤ κ * (q * L : ℕ)}) atTop (𝓝 0) := by
  classical
  have : Nonempty X := ⟨φ 0⟩
  obtain ⟨s₁, hs₁⟩ : ∃ s₁ : ℕ, s₁ = Fintype.card 𝕍 * len i + 1 := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂, hc₂'⟩ : ∃ c₂ : ℝ, 0 < c₂ ∧ (2 * (s₁:ℝ) + 1) * c₂ = γ/4 :=
    ⟨γ / (4 * (2 * s₁ + 1)), by positivity, by field_simp⟩
  have hc₃ : 0 ≤ (s₁:ℝ) * c₂ := mul_nonneg (Nat.cast_nonneg _) hc₂.le
  refine ⟨c₂/2, by positivity, fun κ hκ => ?_⟩
  obtain ⟨T₁, hT₁, ε, hε, hfor⟩ := foreign_likely hq hR hD hG₀ hκ
  refine ⟨ε, hε, ?_⟩
  obtain ⟨M', hM', hM1⟩ : ∃ M' : ℝ, M ≤ M' ∧ 1 ≤ M' := ⟨max M 1, le_max_left _ _, le_max_right _ _⟩
  have hM0 : 0 < M' := by linarith
  -- separation of the heights
  obtain ⟨y₂, hy₂, hsep⟩ := hC.sep (heights len hgt T E ∪ Finset.univ.image θ)
  obtain ⟨y₀, hy₀, -, hloc⟩ := hC.loc
  -- the contours
  obtain ⟨ε₁, hε₁, hε₁'⟩ : ∃ ε₁ : ℝ, 0 < ε₁ ∧ 2 * ε₁ * (1 + M') = κ/4 := ⟨κ / (8 * (1 + M')), by positivity, by field_simp; ring⟩
  obtain ⟨r₁, hr₁⟩ := (hc.2 (γ/2) (by linarith) (by linarith) ε₁ hε₁).exists
  -- the pairs
  have hpairs : ∀ᶠ a : Σ L, Ω L in likely P, ∀ k ∈ (T ∪ T₁).erase i,
      (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y}
        (2 * (10 * Real.exp (-2 * bL (h a.1) a.1)))).Finite ∧
      ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i a) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k a) y}
        (2 * (10 * Real.exp (-2 * bL (h a.1) a.1)))).ncard : ℝ) ≤ κ / (8 * (((T ∪ T₁).erase i).card + 1)) * (q * a.1 : ℕ) := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hk
    refine hcl k ((Finset.mem_union.1 g2).elim (hT k) (hT₁ k)) g1 (fun L => 2 * (10 * Real.exp (-2 * bL (h L) L))) ?_ _
      (by positivity)
    refine (scale_small hh hh' q 20).congr fun L => ?_
    ring
  have hsc := scales_likely (P := P) (q := q) (b₀ := b₀) (M := M') (γ := γ) (s := s₁) hh hh' hγ hc₂ (by linarith) hε₀
    (show 0 < min (min (min y₀ y₂) τ) (min (x₁ - a₁) (a₂ - x₂)) from
      lt_min (lt_min (lt_min hy₀ hy₂) hτ) (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))
  have key : ∀ᶠ a : Σ L, Ω L in likely P, ∀ S : Strings len X (n a.1 a.2),
      Fits lam len hgt ρ G₀ (q * a.1) (w a.1 a.2) ε S →
      S.Near hgt G₀ (w a.1 a.2) (Real.exp (-(10 * bL (h a.1) a.1))) → (∀ s, Px a.1 a.2 (S.t s) (S.c s)) → Sep S →
      ((far S hgt (w a.1 a.2) i (φ '' Icc x₁ x₂) (Real.exp (-(c₂/2) * a.1))).ncard : ℝ) ≤ κ * (q * a.1 : ℕ) := by
    filter_upwards [(hr₁ η₀ hη₀).1 0, (hr₁ η₀ hη₀).2 s₁ c₂ hc₂ (by linarith), hPh, hMod, hLoc, hp, hF, hPx, hpairs, hfor, hsc]
      with a ⟨S₀, _, _, u1, u2, _⟩ u3 hPh hMod hLoc hp ⟨F, hF⟩ hPx hpairs hfor ⟨e1, he, e3, e4, v, e5, e6, e7⟩
    intro S hFit hNear hpos hSep
    obtain ⟨⟨v1, v2⟩, v3, v4⟩ : (20 * Real.exp (-2 * bL (h a.1) a.1) < min y₀ y₂ ∧ 20 * Real.exp (-2 * bL (h a.1) a.1) < τ) ∧
        20 * Real.exp (-2 * bL (h a.1) a.1) < x₁ - a₁ ∧ 20 * Real.exp (-2 * bL (h a.1) a.1) < a₂ - x₂ :=
      ⟨lt_min_iff.1 (lt_min_iff.1 v).1, lt_min_iff.1 (lt_min_iff.1 v).2⟩
    have e1 := e1.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hδ : 0 < Real.exp (-2 * bL (h a.1) a.1) := Real.exp_pos _
    have hqL : (a.1 : ℝ) ≤ ((q * a.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hq
    have hN1 : 1 ≤ ((q * a.1 : ℕ) : ℝ) := e7.trans hqL
    have b5 : 1 ≤ 2 * π * ((q * a.1 : ℕ) : ℝ) := by nlinarith only [hN1, Real.pi_gt_three]
    have hσ₀ : 2 * (10 * Real.exp (-2 * bL (h a.1) a.1)) < 1 / (((q * a.1 : ℕ) : ℝ) * M') := by
      rw [lt_div_iff₀ (by positivity)]
      linarith only [e5]
    have hn := far_le (T₁ := T₁) (Θ := heights len hgt T E ∪ Finset.univ.image θ) (y₁ := min y₀ y₂) (Ψ := fun k => Ψ k a)
      (𝒢 := 𝒢 a (Real.exp (-((γ/2 - 2 * s₁ * c₂) * a.1))) η₀) (E₀ := 3 * Real.exp (-(γ/2 * a.1)))
      (N := ((q * a.1 : ℕ) : ℝ)) (M := M') hC hφ hG hlift
      (fun ζ hζ => hloc ζ (hζ.trans_le (min_le_left _ _)))
      (fun θ₁ h₁ θ₂ h₂ y y' h₃ h₄ => hsep θ₁ h₁ θ₂ h₂ y y' (h₃.trans (min_le_right _ _)) (h₄.trans (min_le_right _ _)))
      Finset.subset_union_left (fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v)))
      hi hE hinj h12 hδ (by linarith only [v3]) (by linarith only [v4]) (by linarith only [v1, hδ]) (eta_le e6)
      (by linarith only [v2, hδ]) hNear hSep
      (fun s y hy hys => hPx _ _ (hpos s) y hy hys) S₀ hF hp
      (fun z₀ g1 g2 => ?_) (fun D' g1 g2 g3 => hLoc _ (Real.exp_pos _).le e4 D' g1 g2 g3) hσ (by linarith only [hN1]) hb
      (fun k hk => (hPh k hk).mono subset_rfl le_rfl hM')
      (fun k hk x hx => (hMod k hk x hx).trans (le_mul_of_one_le_left (by positivity) b5)) he e1 hσ₀
      (fun k hk => (hpairs k hk).1) (second_le hb (by linarith only [e7]) (by linarith only [hc₂', hc₃, hγ]) e3)
    · refine hn.trans (loss_sum (by linarith only [hN1]) hM0 hqL hε₁.le u1 u2 ?_ hε₁' (hfor S hFit) ?_ hκ)
      · exact e5.le
      · refine (Finset.sum_le_sum fun k hk => (hpairs k hk).2).trans ?_
        rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith only [hN1])
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [hκ, Nat.cast_nonneg (α := ℝ) ((T ∪ T₁).erase i).card]
    · obtain ⟨ρ', w1, _, _, w4, w5, w6⟩ := u3 S₀ z₀ g1 (hs₁ ▸ g2)
      exact ⟨ρ', fun k => (Real.exp_pos _).trans_le (w1 k).1, w4, w5, w6⟩
  exact key

end Prob

#print axioms loss_sum
#print axioms far_of_contours
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
