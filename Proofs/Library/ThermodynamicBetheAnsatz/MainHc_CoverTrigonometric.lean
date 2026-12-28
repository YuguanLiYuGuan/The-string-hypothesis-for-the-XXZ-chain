import AnnalsGibbs.ClaudeTBAMainHb

/-!
The passage between the statements of `ClaudeTBAMainH` and those of the library: the choice of strings, Theorem A(ii).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal NNReal BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA.Main
namespace Regime
variable {R : Regime} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)} {e : Bdry} {m : ∀ n, Ω n → ℕ}
  {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ R.E}

/-- The strings of the library, with the real centres `lift c` and the ideal positions in ℂ/pℤ. -/
theorem stringsCover_of {X Z ι : Type*} [MetricSpace X] [MetricSpace Z] [MeasurableSpace X] {lam : Measure X}
    {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {θ : ι → ℕ → ℝ} {ρ' : ι → ℝ → ℝ} {G : Set X}
    {pos : ℂ ⊕ R.E → Option (X × Z)} {a : ℂ → X × Z} (h1 : ∀ x, pos (.inl x) = some (a x)) (h2 : ∀ b, pos (.inr b) = none)
    {lift : X → ℝ} (hd : ∀ x c i k ε, dist (a x) (c, hgt i k) ≤ ε →
      ∃ l : ℤ, ‖x - (lift c + (θ i k : ℂ) * Complex.I) - l * R.p‖ ≤ 2 * ε)
    (hG : ∀ c ∈ G, lift c ∈ R.centres e) (hP : ∀ x, (a x).1 ∈ G → R.Phys e x)
    (hP' : ∀ x, ¬ (e.r = 2 ∧ R.Phys e (-x)) → (a x).1 ∈ closure G)
    (hg : ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) → (∀ x, g (x + R.p.re) = g x) → ∃ f : X →ᵇ ℝ,
      (∀ c, f c = g (lift c)) ∧ ∀ i, 1 ≤ len i → ∫ x in G, f x * ρ i x ∂lam = ∫ x in R.centres e, g x * ρ' i x)
    {S : ∀ L (ω : Ω (L-2)), Asg.Strings len X (m (L-2) ω)}
    (hS : Asg.CoveredBy (fun L => P (L-2)) e.r lam len hgt ρ G (fun L ω i => pos (w (L-2) ω i)) S) :
    ∃ S' : ∀ n ω, Choice len (m n ω), R.StringsCover P e w len θ ρ' S' := by
  classical
  have hsome : ∀ {i q}, pos i = some q → ∃ x, i = .inl x ∧ a x = q := by
    intro i q h
    rcases i with x | b
    · exact ⟨x, rfl, Option.some.inj ((h1 x).symm.trans h)⟩
    · rw [h2] at h; cases h
  refine ⟨fun n ω => ⟨(S (n+2) ω).m, (S (n+2) ω).t, fun s => lift ((S (n+2) ω).c s), (S (n+2) ω).a, (S (n+2) ω).pos,
    (S (n+2) ω).inj⟩, fun ε hε => ?_, fun ε hε => ?_, fun j hj g hg1 hg2 hg3 ε hε => ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 2).2 (hS.dev (ε/2) (by positivity))) (fun _ => zero_le)
      fun n => measure_mono fun ω hω h3 => hω ?_
    intro s
    refine ⟨hG _ (h3.1 s), fun k => ?_⟩
    obtain ⟨q, h4, h5, h6⟩ := h3.2 s k
    obtain ⟨x, h7, rfl⟩ := hsome h4
    obtain ⟨l, hl⟩ := hd x _ _ _ _ h6
    exact ⟨x, h7, hP x h5, l, by rwa [mul_div_cancel₀ _ two_ne_zero] at hl⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_add_atTop_iff_nat 2).2 (hS.rest ε hε)) (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
    rw [mem_ofPred_eq] at hω
    refine hω.trans (div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard ?_ (toFinite _))) (Nat.cast_nonneg _))
    rintro i ⟨h3, h4⟩
    refine ⟨h3, fun q hq => ?_⟩
    obtain ⟨x, h5, rfl⟩ := hsome hq
    exact hP' x fun h6 => h4 ⟨x, h5, h6⟩
  · obtain ⟨f, f1, f2⟩ := hg g hg1 hg2 hg3
    refine ((tendsto_add_atTop_iff_nat 2).2 (hS.cen j hj f ε hε)).congr fun n => ?_
    congr 1
    ext ω
    change ε ≤ |(S (n+2) ω).sum j f / _ - _| ↔ ε ≤ |_ / _ - _|
    rw [f2 j hj]
    unfold Asg.Strings.sum
    rw [Finset.sum_filter]
    simp only [f1]

/-! ### The three regimes -/

section Coordinates
variable {q : ℝ × ℝ}

theorem norm_two {x : ℂ} {ε : ℝ} (h1 : |x.re| ≤ ε) (h2 : |x.im| ≤ ε) : ‖x‖ ≤ 2 * ε :=
  (Complex.norm_le_abs_re_add_abs_im x).trans (by linarith)

/-- A point of ℝ/2πℤ at a distance ≤ ε from another one. -/
theorem circ_dist {x y ε : ℝ} (h : dist (x : Circ) (y : Circ) ≤ ε) : ∃ l : ℤ, |x - y - l * (2 * π)| ≤ ε := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq] at h
  exact ⟨_, h⟩

/-- The representative 0 < x ≤ 2π of a point of ℝ/2πℤ. -/
def rep (c : Circ) : ℝ := (AddCircle.equivIoc (2 * π) 0 c : ℝ)

theorem rep_mem (c : Circ) : rep c ∈ Ioc 0 (2 * π) := by
  have h := (AddCircle.equivIoc (2 * π) 0 c).2
  exact ⟨h.1, h.2.trans (zero_add _).le⟩

theorem rep_coe (c : Circ) : ((rep c : ℝ) : Circ) = c := (AddCircle.equivIoc (2 * π) 0).symm_apply_apply c

theorem rep_eq {x : ℝ} (hx : x ∈ Ioc 0 (2 * π)) : rep (x : Circ) = x :=
  (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := 2 * π) (a := 0) (by rw [zero_add]; exact rep_mem _)
    (by rwa [zero_add])).1 (rep_coe _)

theorem coe_eq {x y : ℝ} (h : (x : Circ) = (y : Circ)) : ∃ k : ℤ, x + k * (2 * π) = y := by
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_iff_sub_mem.1 h.symm)
  refine ⟨k, ?_⟩
  have h1 : (k : ℝ) * (2 * π) = y - x := by rw [← zsmul_eq_mul]; exact hk
  linarith

end Coordinates

section Regimes
open Lim
variable {ι : Type*} {len : ι → ℕ}

/-- The roots at Δ = 1 as points of the sphere. -/
def toSph : ℂ ⊕ Unit → OnePoint ℂ := Sum.elim (fun x => (x : OnePoint ℂ)) fun _ => OnePoint.infty

/-- Theorem A(ii) at Δ = 1 in the coordinates of the library. -/
theorem cover_rational {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {S : ∀ L (ω : Ω (L-2)), Asg.Strings len ℝ (m (L-2) ω)}
    (hS : Asg.CoveredBy (fun L => P (L-2)) (e.toEnds 0).r volume len θ ρ (Asg.halfR (e.toEnds 0))
      (fun L ω i => Asg.posR (toSph (w (L-2) ω i))) S) :
    ∃ S' : ∀ n ω, Choice len (m n ω), rational.StringsCover P e w len θ ρ S' := by
  have hc : Asg.halfR (e.toEnds 0) = rational.centres e := by cases e <;> rfl
  rw [e.toEnds_r] at hS
  refine stringsCover_of (R := rational) (pos := fun i => Asg.posR (toSph i)) (a := fun x => (x.re, x.im)) (fun _ => rfl)
    (fun _ => rfl) (lift := id) (fun x c i k ε h => ⟨0, ?_⟩) (fun c h => hc ▸ h) (fun x h => ⟨0, ?_⟩) (fun x h => ?_)
    (fun g h1 ⟨C, h2⟩ _ => ⟨BoundedContinuousFunction.ofNormedAddCommGroup g h1 C h2, fun _ => rfl,
      fun i _ => by rw [hc]; rfl⟩) hS
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
    refine norm_two ?_ ?_
    · simpa using h.1
    · simpa using h.2
  · change x.re + ((0:ℤ):ℝ) * (0:ℂ).re ∈ _
    rw [Complex.zero_re, mul_zero, add_zero]
    exact hc ▸ h
  · rw [hc]
    cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      change x.re ∈ closure (Ioi 0)
      rw [closure_Ioi, mem_Ici]
      by_contra h1
      refine h ⟨rfl, 0, ?_⟩
      change (-x).re + ((0:ℤ):ℝ) * (0:ℂ).re ∈ Ioi 0
      rw [Complex.zero_re, mul_zero, add_zero, Complex.neg_re, mem_Ioi]
      linarith [not_le.1 h1]

/-- Theorem A(ii) for 0 ≤ Δ < 1 in the coordinates of the library. -/
theorem cover_hyperbolic {α : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {θ : ι → ℕ → ℝ} {ρ : ι → ℝ → ℝ}
    {S : ∀ L (ω : Ω (L-2)), Asg.Strings len ℝ (m (L-2) ω)}
    (hS : Asg.CoveredBy (fun L => P (L-2)) (e.toEnds 0).r volume len (fun i k => ((θ i k : ℝ) : Circ)) ρ (Asg.halfR (e.toEnds 0))
      (fun L ω i => Asg.posP (w (L-2) ω i)) S) :
    ∃ S' : ∀ n ω, Choice len (m n ω), (hyperbolic α).StringsCover P e w len θ ρ S' := by
  have hc : Asg.halfR (e.toEnds 0) = (hyperbolic α).centres e := by cases e <;> rfl
  have hp : (hyperbolic α).p.re = 0 := by change (((2 * π : ℝ) : ℂ) * Complex.I).re = 0; simp
  have hp2 : (hyperbolic α).p.im = 2 * π := by change (((2 * π : ℝ) : ℂ) * Complex.I).im = 2 * π; simp
  rw [e.toEnds_r] at hS
  refine stringsCover_of (R := hyperbolic α) (pos := Asg.posP) (a := fun x => (x.re, ((x.im : ℝ) : Circ))) (fun _ => rfl)
    (fun _ => rfl) (lift := id) (fun x c i k ε h => ?_) (fun c h => hc ▸ h) (fun x h => ⟨0, ?_⟩) (fun x h => ?_)
    (fun g h1 ⟨C, h2⟩ _ => ⟨BoundedContinuousFunction.ofNormedAddCommGroup g h1 C h2, fun _ => rfl,
      fun i _ => by rw [hc]; rfl⟩) hS
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
    obtain ⟨l, hl⟩ := circ_dist h.2
    refine ⟨l, norm_two ?_ ?_⟩
    · simpa [hp] using h.1
    · simpa [hp2] using hl
  · rw [hp, mul_zero, add_zero]
    exact hc ▸ h
  · rw [hc]
    cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      change x.re ∈ closure (Ioi 0)
      rw [closure_Ioi, mem_Ici]
      by_contra h1
      refine h ⟨rfl, 0, ?_⟩
      rw [hp, mul_zero, add_zero, Complex.neg_re]
      change 0 < -x.re
      linarith [not_le.1 h1]

/-- Theorem A(ii) for Δ > 1 in the coordinates of the library. -/
theorem cover_trigonometric {Δ : ℝ} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} {θ : ι → ℕ → ℝ} {ρ : ι → Circ → ℝ}
    {S : ∀ L (ω : Ω (L-2)), Asg.Strings len Circ (m (L-2) ω)}
    (hS : Asg.CoveredBy (fun L => P (L-2)) (e.toEnds 0).r volume len θ ρ (Asg.halfC (e.toEnds 0))
      (fun L ω i => Asg.posC (w (L-2) ω i)) S) :
    ∃ S' : ∀ n ω, Choice len (m n ω), (trigonometric Δ).StringsCover P e w len θ (fun i x => ρ i (x : Circ)) S' := by
  have hpi := Real.pi_pos
  have hp : (trigonometric Δ).p.re = 2 * π := Complex.ofReal_re _
  have hp2 : (trigonometric Δ).p.im = 0 := Complex.ofReal_im _
  rw [e.toEnds_r] at hS
  refine stringsCover_of (R := trigonometric Δ) (pos := Asg.posC) (a := fun x => (((x.re : ℝ) : Circ), x.im)) (fun _ => rfl)
    (fun _ => rfl) (lift := rep) (fun x c i k ε h => ?_) (fun c h => ?_) (fun x h => ?_) (fun x h => ?_)
    (fun g h1 ⟨C, h2⟩ h3 => ?_) hS
  · rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
    have h4 := h.1
    rw [← rep_coe c] at h4
    obtain ⟨l, hl⟩ := circ_dist h4
    refine ⟨l, norm_two ?_ ?_⟩
    · simpa [hp] using hl
    · simpa [hp2] using h.2
  · cases e with
    | periodic φ => exact rep_mem c
    | opened gm gp rev =>
      obtain ⟨y, hy, rfl⟩ := h
      change rep (y : Circ) ∈ Ioo 0 π
      rw [rep_eq ⟨hy.1, by linarith [hy.2]⟩]; exact hy
  · unfold Phys
    rw [hp]
    cases e with
    | periodic φ =>
      obtain ⟨k, hk⟩ := coe_eq (rep_coe ((x.re : ℝ) : Circ)).symm
      exact ⟨k, hk ▸ rep_mem _⟩
    | opened gm gp rev =>
      obtain ⟨y, hy, h4⟩ := h
      obtain ⟨k, hk⟩ := coe_eq h4.symm
      exact ⟨k, hk ▸ hy⟩
  · cases e with
    | periodic φ => exact subset_closure (mem_univ _)
    | opened gm gp rev =>
      -- the representative in (-π, π]
      obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2 * π by positivity) x.re (-π)
      rw [zsmul_eq_mul] at hk
      have h4 : 0 ≤ x.re + k * (2 * π) := by
        by_contra h5
        refine h ⟨rfl, -k, ?_⟩
        rw [hp, Complex.neg_re, Int.cast_neg]
        constructor <;> linarith [not_le.1 h5, hk.1]
      have h5 : ((x.re : ℝ) : Circ) = ((x.re + k * (2 * π) : ℝ) : Circ) := by
        rw [← zsmul_eq_mul, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, zsmul_zero, add_zero]
      change ((x.re : ℝ) : Circ) ∈ closure ((fun x : ℝ => (x : Circ)) '' Ioo 0 π)
      rw [h5]
      refine image_closure_subset_closure_image (AddCircle.continuous_mk' (2 * π)) ⟨_, ?_, rfl⟩
      rw [closure_Ioo hpi.ne]
      exact ⟨h4, by linarith [hk.2]⟩
  · have h4 : Function.Periodic g (2 * π) := fun x => by have := h3 x; rwa [hp] at this
    let f : Circ → ℝ := h4.lift
    have h5 : ∀ x : ℝ, f (x : Circ) = g x := h4.lift_coe
    have h6 : Continuous f := continuous_coinduced_dom.2 (h1.congr fun x => (h5 x).symm)
    have h7 : ∀ c, f c = g (rep c) := fun c => by rw [← h5, rep_coe]
    refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup f h6 C fun c => by rw [h7]; exact h2 _, h7, fun i _ => ?_⟩
    change ∫ x in _, f x * ρ i x = _
    cases e with
    | periodic φ =>
      change ∫ x in univ, f x * ρ i x = ∫ x in Ioc 0 (2 * π), g x * ρ i (x : Circ)
      rw [setIntegral_univ, ← AddCircle.integral_preimage (2 * π) 0, zero_add]
      simp only [h5]
    | opened gm gp rev =>
      change ∫ x in Asg.halfC (.op gm gp), f x * ρ i x = ∫ x in Ioo 0 π, g x * ρ i (x : Circ)
      rw [Asg.halfC_integral gm gp fun x => f x * ρ i x]
      simp only [h5]

end Regimes

#print axioms stringsCover_of
#print axioms cover_rational
#print axioms cover_hyperbolic
#print axioms cover_trigonometric
end Regime
end XXZ.AnnalsGibbs.TBA.Main
end
