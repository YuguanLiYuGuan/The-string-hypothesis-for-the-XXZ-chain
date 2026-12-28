import AnnalsGibbs.ClaudeTBAWitL
import AnnalsGibbs.ClaudeTBAOdd
import AnnalsGibbs.ClaudeTBAOrdE
import AnnalsGibbs.ClaudeTBAFrac

/-!
Examples for the hypotheses of Theorems 6.1 and 6.2 in the form used for Corollary 1.2 (`Asg.ExpAccurate`,
13b_precision.tex:5-14, 13c_distinct.tex:2-7), of the end of the proof of (5.24) (`Plane.odd_of_taylor`), and of (5.4)
(`Seg.Tri`).

If a family of roots is covered by strings in the sense of Theorem A(ii), then the members of the strings can be moved to their
ideal positions.  The strings, the number of the roots, the remaining roots and the roots over the exterior of G do not change,
and every deviation is zero with probability tending to one.  Together with the roots of `Lim.thmA_isotropic_inst` and
`Lim.thmA_easyAxis_inst` this gives families that satisfy all hypotheses of Corollary 1.2 for Δ ≥ 1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Asg
open Raw

/-! ### Strings at their ideal positions -/

section Snap
variable {X Z ι E : Type*} {len : ι → ℕ} {n : ℕ}

open Classical in
/-- The roots r with the members of the strings S moved to their ideal positions (c, θ_{t,k}); `sec q` is a root at the
position q. -/
def Strings.snap (S : Strings len X n) (hgt : ι → ℕ → Z) (sec : X × Z → E) (r : Fin n → E) (i : Fin n) : E :=
  if h : ∃ p : Σ s, Fin (len (S.t s)), S.a p.1 p.2 = i then
    sec (S.c h.choose.1, hgt (S.t h.choose.1) (h.choose.2 + 1)) else r i

theorem Strings.snap_mem (S : Strings len X n) (hgt : ι → ℕ → Z) (sec : X × Z → E) (r : Fin n → E) (s : Fin S.m)
    (k : Fin (len (S.t s))) : S.snap hgt sec r (S.a s k) = sec (S.c s, hgt (S.t s) (k+1)) := by
  have h : ∃ p : Σ s, Fin (len (S.t s)), S.a p.1 p.2 = S.a s k := ⟨⟨s, k⟩, rfl⟩
  have h1 : h.choose = ⟨s, k⟩ := S.inj h.choose_spec
  unfold Strings.snap
  rw [dite_eq_left h, h1]

theorem Strings.snap_rest (S : Strings len X n) (hgt : ι → ℕ → Z) (sec : X × Z → E) (r : Fin n → E) {i : Fin n}
    (h : ∀ s k, S.a s k ≠ i) : S.snap hgt sec r i = r i := by
  unfold Strings.snap
  exact dite_eq_right fun ⟨p, hp⟩ => h p.1 p.2 hp

section Metric
variable [PseudoMetricSpace X] [PseudoMetricSpace Z] {hgt : ι → ℕ → Z} {G : Set X} {sec : X × Z → E} {pos : E → Option (X × Z)}
  (hsec : ∀ q, pos (sec q) = some q) {r : Fin n → E} {S : Strings len X n}
include hsec

theorem Strings.snap_near (h : ∀ s, S.c s ∈ G) {δ : ℝ} (hδ : 0 ≤ δ) : S.Near hgt G (fun i => pos (S.snap hgt sec r i)) δ :=
  ⟨h, fun s k => ⟨(S.c s, hgt (S.t s) (k+1)), by beta_reduce; rw [S.snap_mem, hsec], h s, by rwa [dist_self]⟩⟩

theorem Strings.snap_rest_eq : S.rest G (fun i => pos (S.snap hgt sec r i)) = S.rest G fun i => pos (r i) := by
  ext i
  unfold Strings.rest
  refine and_congr_right fun h => ?_
  beta_reduce
  rw [S.snap_rest hgt sec r h]

theorem Strings.snap_hits {ε : ℝ} (h : S.Near hgt G (fun i => pos (r i)) ε) :
    hits (fun i => pos (S.snap hgt sec r i)) ((closure G)ᶜ ×ˢ univ) = hits (fun i => pos (r i)) ((closure G)ᶜ ×ˢ univ) := by
  unfold hits
  congr 1
  ext i
  by_cases hi : ∃ p : Σ s, Fin (len (S.t s)), S.a p.1 p.2 = i
  · obtain ⟨⟨s, k⟩, rfl⟩ := hi
    constructor
    · rintro ⟨q, hq, h1⟩
      beta_reduce at h1
      rw [S.snap_mem, hsec, Option.some_inj] at h1
      exact absurd (subset_closure (h.1 s)) (by rw [← h1] at hq; exact hq.1)
    · rintro ⟨q, hq, h1⟩
      obtain ⟨q', h2, h3, -⟩ := h.2 s k
      rw [h2, Option.some_inj] at h1
      exact absurd (subset_closure h3) (by rw [← h1] at hq; exact hq.1)
  · have h1 : ∀ s k, S.a s k ≠ i := fun s k h2 => hi ⟨⟨s, k⟩, h2⟩
    simp only [mem_ofPred_eq, S.snap_rest hgt sec r h1]

end Metric

variable [PseudoMetricSpace X] [MeasurableSpace X] [MetricSpace Z] {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)]
  {P : ∀ L, Measure (Ω L)} {nn : ∀ L, Ω L → ℕ} {rr : ℕ} {lam : Measure X} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X}

/-- **The members of the strings can be moved to their ideal positions.**  Let the roots u be covered by the strings S as in
Theorem A(ii).  Then there are roots u' with the same strings S, equal to u outside the strings and with the same number of roots
over the exterior of G, such that S covers u' and for every sequence δ_L ≥ 0 the largest deviation is at most δ_L with
probability tending to one. -/
theorem CoveredBy.snap {pos : E → Option (X × Z)} {sec : X × Z → E} (hsec : ∀ q, pos (sec q) = some q)
    {u : ∀ L ω, Fin (nn L ω) → E} {S : ∀ L ω, Strings len X (nn L ω)}
    (h : CoveredBy P rr lam len hgt ρ G (fun L ω i => pos (u L ω i)) S) :
    ∃ u' : ∀ L ω, Fin (nn L ω) → E, (∀ L ω i, (∀ s k, (S L ω).a s k ≠ i) → u' L ω i = u L ω i) ∧
      (∀ L ω, hits (fun i => pos (u' L ω i)) ((closure G)ᶜ ×ˢ univ) = hits (fun i => pos (u L ω i)) ((closure G)ᶜ ×ˢ univ)) ∧
      CoveredBy P rr lam len hgt ρ G (fun L ω i => pos (u' L ω i)) S ∧
      ∀ δ : ℕ → ℝ, (∀ L, 0 ≤ δ L) →
        Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (fun i => pos (u' L ω i)) (δ L)}) atTop (𝓝 0) := by
  classical
  let A : ∀ L, Ω L → Prop := fun L ω => (S L ω).Near hgt G (fun i => pos (u L ω i)) 1
  let u' : ∀ L ω, Fin (nn L ω) → E := fun L ω => if A L ω then (S L ω).snap hgt sec (u L ω) else u L ω
  have e1 : ∀ L ω, A L ω → u' L ω = (S L ω).snap hgt sec (u L ω) := fun L ω hA => ite_eq_left hA
  have e2 : ∀ L ω, ¬ A L ω → u' L ω = u L ω := fun L ω hA => ite_eq_right hA
  have hδ : ∀ δ : ℕ → ℝ, (∀ L, 0 ≤ δ L) →
      Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (fun i => pos (u' L ω i)) (δ L)}) atTop (𝓝 0) := fun δ h0 => by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.dev 1 one_pos) (fun L => zero_le)
      fun L => measure_mono fun ω hω hA => hω ?_
    rw [e1 L ω hA]
    exact Strings.snap_near hsec hA.1 (h0 L)
  have hrest : ∀ L ω, (S L ω).rest G (fun i => pos (u' L ω i)) = (S L ω).rest G fun i => pos (u L ω i) := fun L ω => by
    by_cases hA : A L ω
    · rw [e1 L ω hA]; exact Strings.snap_rest_eq hsec
    · rw [e2 L ω hA]
  refine ⟨u', fun L ω i hi => ?_, fun L ω => ?_, ⟨fun ε hε => hδ (fun _ => ε) fun _ => hε.le, fun ε hε => ?_, h.cen⟩, hδ⟩
  · by_cases hA : A L ω
    · rw [e1 L ω hA, (S L ω).snap_rest hgt sec _ hi]
    · rw [e2 L ω hA]
  · by_cases hA : A L ω
    · rw [e1 L ω hA]; exact Strings.snap_hits hsec hA
    · rw [e2 L ω hA]
  · simp only [hrest]
    exact h.rest ε hε

end Snap

/-! ### Theorems 6.1 and 6.2 for these roots -/

section Exact
variable {X Z ι : Type*} [MetricSpace X] [MeasurableSpace X] [MetricSpace Z] {len : ι → ℕ} {Ω : ℕ → Type*}
  [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {n : ∀ L, Ω L → ℕ} {r : ℕ} {lam : Measure X} {hgt : ι → ℕ → Z}
  {ρ : ι → X → ℝ} {G E₀ : Set X} {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {S : ∀ L ω, Strings len X (n L ω)}

/-- Strings with the largest deviation e^{-L} satisfy `ExpAccurate` with c = 1. -/
theorem ExpAccurate.of_near (h : CoveredBy P r lam len hgt ρ G w S)
    (h1 : Tendsto (fun L => P L {ω | ¬ (S L ω).Near hgt G (w L ω) (Real.exp (-1 * (L:ℝ)))}) atTop (𝓝 0)) :
    ExpAccurate P r lam len hgt ρ G E₀ w S :=
  ⟨h, fun i _ K _ _ _ => ⟨1, one_pos, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun L => zero_le)
    fun L => measure_mono fun _ hω h2 => hω (h2.nearOn i K)⟩⟩

end Exact

section Axial
open Lim Axis Seg

/-- **All hypotheses of `fixed_fraction_isotropic` hold together.**  For every b, every 0 < ν ≤ 1/2 and every kind of ends there
are functions, a field z ≤ 0, roots and strings, with one-point sample spaces, that satisfy the hypotheses of Corollary 1.2 at
Δ = 1.  The deviation of the strings also satisfies the bound of Theorem 6.1 for h_L = √L + (log 2)/2. -/
theorem fixed_fraction_isotropic_inst (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (e : Ends) :
    ∃ (l T : ℝ → ℝ → ℕ → ℝ → ℝ) (z : ℝ) (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → OnePoint ℂ) (S : ∀ L, Strings (fun j : ℕ => j) ℝ (n L)),
      (∀ z b, NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z (l z b)) ∧
      (∀ z b, LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l z b j x)) (T z b)) ∧ z ≤ 0 ∧
      HasDerivAt (fun z => pressureTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2)))
        (fun j x => j / (π * (x ^ 2 + (j:ℝ) ^ 2))) 1 b (l z b)) (ν - 1/2) z ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |(n L : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
      ExpAccurate (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) e.r volume (fun j : ℕ => j) (axisH 1)
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfR e) {0} (fun L _ i => posR (r L i)) (fun L _ => S L) ∧
      Tendsto (fun L : ℕ => (Measure.dirac () : Measure Unit)
        {_ω | ¬ (S L).Near (axisH 1) (halfR e) (fun i => posR (r L i)) (Real.exp (-√L) / √2)}) atTop (𝓝 0) := by
  obtain ⟨l, T, z, I, n, r, hl, hT, hz, hd, hI, -, hr, hν, h315⟩ := thmA_isotropic_inst b h0 h1 e
  obtain ⟨S, hS⟩ := (thmAii_isotropic hl hT hz hd hI e (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) (n := fun L _ => n L)
    (fun L _ => r L) (fun L _ => hr L) hν h315).strings
  obtain ⟨u, -, -, h2, h3⟩ := hS.snap (pos := posR) (sec := sphR) (u := fun L _ => r L) fun q => by simp [posR, sphR]
  exact ⟨l, T, z, n, fun L => u L (), fun L => S L (), hl, hT, hz, hd, hν,
    ExpAccurate.of_near h2 (h3 _ fun L => (Real.exp_pos _).le), h3 _ fun L => by positivity⟩

/-- **All hypotheses of `fixed_fraction_easyAxis` hold together**, for every b, every 0 < ν ≤ 1/2 and every kind of ends. -/
theorem fixed_fraction_easyAxis_inst {Δ : ℝ} (hΔ : 1 < Δ) (b : ℝ) {ν : ℝ} (h0 : 0 < ν) (h1 : ν ≤ 1/2) (e : Ends) :
    ∃ (l T : ℝ → ℝ → ℕ → Circ → ℝ) (z : ℝ) (n : ℕ → ℕ) (r : ∀ L, Fin (n L) → ℂ ⊕ Bool)
      (S : ∀ L, Strings (fun j : ℕ => j) Circ (n L)),
      (∀ z b, NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z (l z b)) ∧
      (∀ z b, LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l z b j x)) (T z b)) ∧ z ≤ 0 ∧
      HasDerivAt (fun z => pressureTBA volume (sCirc (Real.arcosh Δ)) (fun j => aCirc (j * Real.arcosh Δ))
        (Real.sinh (Real.arcosh Δ)) b (l z b)) (ν - 1/2) z ∧
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun L => (Measure.dirac () : Measure Unit) {_ω | ε ≤ |(n L : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0)) ∧
      ExpAccurate (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) e.r volume (fun j : ℕ => j) (axisH (Real.arcosh Δ))
        (fun j x => T z b j x - holes (l z b) (T z b) j x) (halfC e) {((0:ℝ) : Circ), ((π:ℝ) : Circ)}
        (fun L _ i => posC (r L i)) (fun L _ => S L) ∧
      Tendsto (fun L : ℕ => (Measure.dirac () : Measure Unit)
        {_ω | ¬ (S L).Near (axisH (Real.arcosh Δ)) (halfC e) (fun i => posC (r L i)) (Real.exp (-√L) / √2)}) atTop (𝓝 0) := by
  obtain ⟨l, T, z, I, n, r, hl, hT, hz, hd, hI, -, hr, hν, h315⟩ := thmA_easyAxis_inst hΔ b h0 h1 e
  obtain ⟨S, hS⟩ := (thmAii_easyAxis hΔ hl hT hz hd hI e (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) (n := fun L _ => n L)
    (fun L _ => r L) (fun L _ => hr L) hν h315).strings
  obtain ⟨u, -, -, h2, h3⟩ := hS.snap (pos := posC) (sec := fun q => Sum.inl ((secC q.1 : ℂ) + q.2 * Complex.I))
    (u := fun L _ => r L) fun q => by simp [posC, secC_coe]
  exact ⟨l, T, z, n, fun L => u L (), fun L => S L (), hl, hT, hz, hd, hν,
    ExpAccurate.of_near h2 (h3 _ fun L => (Real.exp_pos _).le), h3 _ fun L => by positivity⟩

end Axial

end XXZ.AnnalsGibbs.TBA.Asg

/-! ### The Taylor coefficients (5.25) -/

namespace XXZ.AnnalsGibbs.TBA.Plane
open BoundedContinuousFunction
variable {α : ℝ} {J : ℕ}

/-- **The hypotheses of `odd_of_taylor` hold together.**  The right side of (5.24) and the solutions of the terminal equation have
the regularity stated at the end of the proof of (5.24) and the Taylor coefficients (5.25). -/
theorem odd_of_taylor_inst (h : Complete α J) (z : ℝ) : ∃ (D : ℝ → ℂ → ℂ) (dl dh : ℝ → ℝ → ℕ → ℝ →ᵇ ℝ),
    (∀ b x₀ : ℝ, x₀ ≠ 0 → ∀ j, 1 ≤ j → j ≤ J → (∀ x, dl b x₀ j x = KP α J (fun i y => dh b x₀ i y) j x) ∧
      ∀ x, dh b x₀ j x = qP α z j (lE α b z j x) * dl b x₀ j x + if j = J then Bst α J b z x₀ x else 0) ∧
    (∀ x₀ : ℝ, x₀ ≠ 0 → AnalyticOnNhd ℝ (fun b => D b x₀) univ) ∧
    (∀ b, DifferentiableOn ℂ (D b) {w | w.re ≠ 0 ∧ |w.im| < π / per α J}) ∧
    ∀ x₀ : ℝ, x₀ ≠ 0 → ∀ n, iteratedDeriv n (fun b => D b x₀) 0 =
      iteratedDeriv n (fun b => ((conv (sP α) (dh b x₀ 1) 0 : ℝ) : ℂ)) 0 := by
  choose dl dh h1 _ _ _ using fun b x₀ => terminal_response h b z x₀
  refine ⟨fun b => oddP α J b z, dl, dh, fun b x₀ _ => h1 b x₀, fun x₀ _ => oddP_analytic h z ?_, fun b => ?_, fun x₀ _ n => ?_⟩
  · rw [Complex.ofReal_im, abs_zero]
    exact div_pos Real.pi_pos (per_pos α J)
  · exact (oddP_holo h.isLen b z).mono fun w hw => hw.2
  · congr 1
    funext b
    exact oddP_response h b z x₀ (h1 b x₀)

end XXZ.AnnalsGibbs.TBA.Plane

/-! ### (5.4) at one split -/

namespace XXZ.AnnalsGibbs.TBA.Seg

/-- The hypotheses `Tri` of (5.4) can be satisfied at the interior maximum of a strict segment whose two parts have length two,
with nonzero limits I on both parts. -/
theorem tri_example : ∃ (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (h Q : ℕ → ℕ → ℂ), StrictSeg H 0 4 ∧ MaxAt H 0 2 4 ∧
    I 0 2 ≠ 0 ∧ I 2 4 ≠ 0 ∧ Tri (fun L => (L:ℝ)) h Q 0 2 4 (H 0) (H 2) (H 4) (I 0 4) (I 0 2) (I 2 4) := by
  obtain ⟨H, I, h, Q, d, hs, hk⟩ := path_example (Θ := Unit) (S := univ) dense_univ ()
  have h1 := hs.2 2 (by omega) (by omega)
  have hc : cD 2 ≠ 0 := by unfold cD; norm_num
  have e1 : I 0 2 = _ := d.start 0 2 le_rfl (by omega) (hs.left hk)
  have e2 : I 2 4 = _ := d.start 2 4 (by omega) le_rfl (hs.right hk)
  refine ⟨H, I, h, Q, hs, hk, ?_, ?_, (d.seq () (mem_univ _)).tri le_rfl le_rfl hs hk⟩
  · rw [e1]; exact mul_ne_zero hc (sub_neg.2 h1.1).ne
  · rw [e2]; exact mul_ne_zero hc (sub_pos.2 h1.2).ne'

#print axioms Asg.CoveredBy.snap
#print axioms Asg.fixed_fraction_isotropic_inst
#print axioms Asg.fixed_fraction_easyAxis_inst
#print axioms Plane.odd_of_taylor_inst
#print axioms tri_example
end XXZ.AnnalsGibbs.TBA.Seg
end
