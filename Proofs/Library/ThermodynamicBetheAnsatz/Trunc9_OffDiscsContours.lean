import AnnalsGibbs.ClaudeTBATrunc7
import AnnalsGibbs.ClaudeTBATrunc8

/-!
The common contours of 13b_precision.tex:205-250, 312-325 and 335-350 with their points and discs.

The points are the zeros of all required translates of Q, with multiplicity, and further points p', for instance the zeros of the
functions 1+Ψ_U; together they are at most C₀L.  For Δ ≥ 1 the arcs are those of the rows 1, …, N at the equilibrium, and the
margin is positive by `Axis.tie_isotropic` and `Axis.tie_easyAxis`.  For Δ < 1 the finite list of arcs is arbitrary, and the
margin of the exponents is a hypothesis.  For every small r₀ and all large L there are then discs with generic radii for which
all estimates of the paper hold at once.

The limit is taken along an arbitrary filter.  For the filter `Raw.likely`, on the pairs of a length and a configuration, a
property holds eventually if its probability tends to one.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis
open scoped LogQuad

variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {K U : Set ℂ} {ι : Λ → Type*} [∀ a, Fintype (ι a)] {ι' : Λ → Type*}
  [∀ a, Fintype (ι' a)] {p : ∀ a, ι a → ℂ} {h : Λ → ℝ} {γ : ℝ} {P : Λ → ℝ → ℂ → Prop}

/-! ### The discs -/

/-- **The common contours.**  Let the estimate P(L,ε,w) hold in the sense of `OffDiscs` for points p_i, at most C₀L in number,
with b_L = h_L + log²(L+1), h_L → ∞, h_L = o(L).  Let 0 < c < γ, ε > 0, and let r₀ be small.

First part (13b_precision.tex:227-250 and 312-325): for all large L there are discs with generic radii such that P(L,e^{-cL},w)
holds at every w in K outside the interior of their union E, in particular on the boundary of every component of E.  There are at
most εL marked components, of total diameter at most ε; every interval of length ε contains the real part of a vertical line and
the height of a horizontal line that avoid E; the diameter of each other component plus Ce^{-cL} is at most e^{-h_L}.

Second part (13b_precision.tex:335-350): for all s and c₂ > 0 and all large L, in every component without dilations and with at
most s of the points there are discs about these points, with generic radii in [e^{-c₂L}, 2e^{-c₂L}), such that
P(L,e^{-(c-2sc₂)L},w) holds at every w in K that lies in the old component outside the interior of the new discs.  The new
components have diameters at most 4s e^{-c₂L}. -/
theorem OffDiscs.contours (H : OffDiscs F n (fun a => bL (h a) (n a)) p K γ P) (hn : Tendsto n F atTop) (hh : Tendsto h F atTop)
    (hh' : Tendsto (fun a => h a / n a) F (𝓝 0)) {C₀ : ℝ} (hN : ∀ᶠ a in F, (Fintype.card (ι a) : ℝ) ≤ C₀ * n a) {c : ℝ}
    (hc : 0 < c) (hcγ : c < γ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r₀ in 𝓝[>] (0:ℝ),
    (∀ C : ℝ, ∀ᶠ a in F, ∃ S : Discs (p a) (n a) (√(n a / bL (h a) (n a))) (Real.exp (-2 * bL (h a) (n a))) r₀, S.Generic ∧
      (∀ w ∈ K, w ∉ interior S.E → P a (Real.exp (-(c * n a))) w) ∧
      (S.marked.card : ℝ) ≤ ε * n a ∧ ∑ D ∈ S.marked, diam D ≤ ε ∧
      (∀ x₀, (∃ x ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.re ≠ x) ∧ ∃ y ∈ Ioo x₀ (x₀ + ε), ∀ z ∈ S.E, z.im ≠ y) ∧
      ∀ z, Disjoint (connectedComponentIn S.E z) S.dil →
        diam (connectedComponentIn S.E z) + C * Real.exp (-(c * n a)) ≤ Real.exp (-h a)) ∧
    ∀ (s : ℕ) (c₂ : ℝ), 0 < c₂ → ∀ᶠ a in F,
      ∀ (S : Discs (p a) (n a) (√(n a / bL (h a) (n a))) (Real.exp (-2 * bL (h a) (n a))) r₀) (z₀ : ℂ),
        Disjoint (connectedComponentIn S.E z₀) S.dil → (S.inC z₀).card ≤ s →
        ∃ ρ' : ι a → ℝ, (∀ i, ρ' i ∈ Ico (Real.exp (-(c₂ * n a))) (2 * Real.exp (-(c₂ * n a)))) ∧
          (∀ i j, p a i = p a j → ρ' i = ρ' j) ∧ Gen (S.inC z₀) (p a) ρ' ∧ S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ ∧
          (∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ 4 * s * Real.exp (-(c₂ * n a))) ∧
          ∀ w ∈ K, w ∈ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') →
            P a (Real.exp (-((c - 2 * s * c₂) * n a))) w := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have hr1 : Tendsto (fun r₀ : ℝ => 16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun r₀ : ℝ => r₀ * Real.log (1 / r₀) ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp tendsto_inv_nhdsGT_zero
      refine h2.congr fun r₀ => ?_
      simp only [Function.comp, id, one_div, div_inv_eq_mul]
      rw [mul_comm]
    simpa using h1.const_mul (16 * C₀)
  filter_upwards [H c hcγ, hr1.eventually_le_const (half_pos hε), Ioo_mem_nhdsGT (Real.exp_pos (-2))] with r₀ ⟨g1, g2⟩ g3 g4
  constructor
  · intro C
    filter_upwards [g1, discs_asymp hn hh hh' hN g4.1 g4.2 (half_pos hε) hc C, hn'.eventually_gt_atTop 0] with a a1 a2 a3
    obtain ⟨S, hS⟩ := Discs.exists_generic a3 (Real.sqrt_nonneg _) (Real.exp_pos (-2 * bL (h a) (n a))) (p a) r₀
    obtain ⟨_, b2, b3, b4, b5⟩ := a2 S
    have b6 : 16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε / 2 ≤ ε := by linarith
    refine ⟨S, hS, a1 S, b2.trans (by gcongr; linarith), b3.trans b6, fun x₀ => ⟨?_, ?_⟩, b5⟩
    · obtain ⟨x, hx, hx'⟩ := (b4 x₀).1
      exact ⟨x, ⟨hx.1, hx.2.trans_le (by linarith)⟩, hx'⟩
    · obtain ⟨x, hx, hx'⟩ := (b4 x₀).2
      exact ⟨x, ⟨hx.1, hx.2.trans_le (by linarith)⟩, hx'⟩
  · intro s c₂ hc₂
    filter_upwards [g2 s c₂ hc₂, second_asymp hn hh hh' (p := p) s hc₂ r₀] with a a1 a2 S z₀ hz hs
    obtain ⟨ρ', b1, b2, b3⟩ := generic_pts (p a) (Real.exp_pos (-(c₂ * n a)))
    obtain ⟨b4, _, b5⟩ := a2 S z₀ hz hs ρ' b1
    exact ⟨ρ', b1, b2, b3 _, b4, b5, a1 S z₀ hz hs ρ' b1⟩

/-! ### The points -/

/-- The points for a family of functions Q, joined with further points p'. -/
theorem exists_family {Q : Λ → ℂ → ℂ} {M : Λ → ℕ} {V : Finset ℂ} {W : Set ℂ}
    (H : ∀ a, ∃ (k : ℕ) (p : Fin k → ℂ), k ≤ V.card * M a ∧ (∀ i, ∃ σ ∈ V, Q a (p i + σ) = 0) ∧
      ∀ u ∈ W, (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Q a (z + σ)) u)
    {C₁ C₂ : ℝ} (hM : ∀ᶠ a in F, (M a : ℝ) ≤ C₁ * n a) (p' : ∀ a, ι' a → ℂ)
    (hp' : ∀ᶠ a in F, (Fintype.card (ι' a) : ℝ) ≤ C₂ * n a) :
    ∃ (k : Λ → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ), (∀ a i, ∃ σ ∈ V, Q a (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ W, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Q a (z + σ)) u) ∧
      (∀ᶠ a in F, (Fintype.card (Fin (k a) ⊕ ι' a) : ℝ) ≤ (V.card * C₁ + C₂) * n a) ∧
      ∀ a, ∀ σ ∈ V, ∀ u ∈ W, analyticOrderAt (fun z => Q a (z + σ)) u ≤ mul (Sum.elim (p₀ a) (p' a)) u := by
  choose k p₀ h1 h2 h3 using H
  refine ⟨k, p₀, h2, h3, ?_, fun a σ hσ u hu => (order_le (h3 a u hu) hσ).trans ?_⟩
  · filter_upwards [hM, hp'] with a a1 a2
    rw [Fintype.card_sum, Fintype.card_fin]
    push_cast
    have a3 : (k a : ℝ) ≤ V.card * M a := by exact_mod_cast h1 a
    have a4 : (V.card : ℝ) * M a ≤ V.card * (C₁ * n a) := by gcongr
    linarith
  · rw [mul_elim]
    exact_mod_cast Nat.le_add_right _ _

open Classical in
/-- The shifts of the vertices 0, …, j+3 of the rows j = 1, …, N. -/
def shifts (t : ℝ) (N : ℕ) : Finset ℂ :=
  (Finset.Icc 1 N).biUnion fun j => (Finset.range (j+4)).image fun v => rowSh t j + sh t v

theorem mem_shifts {t : ℝ} {N j v : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ N) (hv : v ≤ j + 3) : rowSh t j + sh t v ∈ shifts t N := by
  classical
  exact Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h1, h2⟩, Finset.mem_image.2 ⟨v, Finset.mem_range.2 (by omega), rfl⟩⟩

open Classical in
/-- The comparisons (τ,i,l) and (τ,k,l), i < l < k, for a list of arcs (τ,i,k) with the end edges i and k. -/
def arcList (B : Finset (ℂ × ℕ × ℕ)) : Finset (ℂ × ℕ × ℕ) :=
  B.biUnion fun q => (({q.2.1, q.2.2} : Finset ℕ) ×ˢ Finset.Ioo q.2.1 q.2.2).image fun x => (q.1, x.1, x.2)

theorem mem_arcList {B : Finset (ℂ × ℕ × ℕ)} {q : ℂ × ℕ × ℕ} : q ∈ arcList B ↔
    ∃ i k l, (q.1, i, k) ∈ B ∧ i < l ∧ l < k ∧ (q = (q.1, i, l) ∨ q = (q.1, k, l)) := by
  classical
  simp only [arcList, Finset.mem_biUnion, Finset.mem_image, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_Ioo]
  constructor
  · rintro ⟨⟨τ, i, k⟩, hq, ⟨m, l⟩, ⟨hm, h1, h2⟩, rfl⟩
    refine ⟨i, k, l, hq, h1, h2, ?_⟩
    rcases hm with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro ⟨i, k, l, hq, h1, h2, h3⟩
    refine ⟨(q.1, i, k), hq, (q.2.1, l), ⟨?_, h1, h2⟩, ?_⟩
    · rcases h3 with h3 | h3 <;> rw [h3]
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases h3 with h3 | h3 <;> rw [h3]

open Classical in
/-- The shifts of all vertices of the edges of a list of arcs (τ,i,k). -/
def arcShifts (t : ℝ) (B : Finset (ℂ × ℕ × ℕ)) : Finset ℂ :=
  B.biUnion fun q => (Finset.Icc q.2.1 (q.2.2 + 1)).image fun v => q.1 + sh t v

theorem mem_arcShifts {t : ℝ} {B : Finset (ℂ × ℕ × ℕ)} {q : ℂ × ℕ × ℕ} (hq : q ∈ arcList B) {v : ℕ} (hv : v ∈ verts q) :
    q.1 + sh t v ∈ arcShifts t B := by
  classical
  obtain ⟨i, k, l, h1, h2, h3, h4⟩ := mem_arcList.1 hq
  refine Finset.mem_biUnion.2 ⟨(q.1, i, k), h1, Finset.mem_image.2 ⟨v, Finset.mem_Icc.2 ?_, rfl⟩⟩
  simp only [verts, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases h4 with h4 | h4 <;> rw [h4] at hv <;> simp only at hv ⊢ <;> omega

/-! ### The theorems -/

variable (hn : Tendsto n F atTop) (hh : Tendsto h F atTop) (hh' : Tendsto (fun a => h a / n a) F (𝓝 0))
include hn hh hh'

/-- **Common contours at Δ = 1** (13b_precision.tex:205-250 and 312-350).  Let l, T be the solution of (4.2)-(4.4), let the
measures of the roots converge weakly to the measure (1.6), and let there be at most C₁L roots.  Let K be a compact set in
Re w ≠ 0, |Im w| < 1, let N rows be given, and let p' be further points, at most C₂L.  Let p₀ be the zeros of all translates of Q
in these rows, with multiplicity.  Then the points p₀ and p' together are at most C₀L, and for some γ > 0 the sums over the arcs
[0,j] and [-1,j+1] of every row j ≤ N have the form `ArcSums` with relative size e^{-cL}, c < γ, outside the discs. -/
theorem common_isotropic {b₀ z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b₀ z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) (e : Ends)
    {M : Λ → ℕ} (r : ∀ a, Fin (M a) → OnePoint ℂ) {C₁ : ℝ} (hM : ∀ᶠ a in F, (M a : ℝ) ≤ C₁ * n a)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f y ∂(rootM (e.r * n a) (r a))) F (𝓝 (∫ y, f y
      ∂(target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < 1) (N : ℕ) (p' : ∀ a, ι' a → ℂ) {C₂ : ℝ}
    (hp' : ∀ᶠ a in F, (Fintype.card (ι' a) : ℝ) ≤ C₂ * n a) :
    ∃ (k : Λ → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ γ : ℝ), 0 < γ ∧ (∀ a i, ∃ σ ∈ shifts 1 N, Qline (r a) (p₀ a i + σ) = 0) ∧
      (∀ a u, (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts 1 N, analyticOrderAt (fun z => Qline (r a) (z + σ)) u) ∧
      (∀ᶠ a in F, (Fintype.card (Fin (k a) ⊕ ι' a) : ℝ) ≤ C₀ * n a) ∧
      OffDiscs F n (fun a => bL (h a) (n a)) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w =>
        ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
          ArcSums (e.h id (fun _ => 1) Complex.I (n a)) (Qline (r a)) 1 ε (w + rowSh 1 j) i k := by
  obtain ⟨k, p₀, h1, h2, h3, h4⟩ := exists_family (Q := fun a => Qline (r a)) (V := shifts 1 N) (W := univ) (fun a => by
    obtain ⟨k, p, g1, g2, g3⟩ := points_line (r a) (shifts 1 N)
    exact ⟨k, p, g1, g2, fun u _ => g3 u⟩) hM p' hp'
  obtain ⟨g1, g2⟩ := bL_scales hn hh hh'
  obtain ⟨γ, hγ, H⟩ := contours_isotropic (p := fun a => Sum.elim (p₀ a) (p' a)) hl hT e hn r hμ hK hK0 isOpen_univ
    (subset_univ K) N (.of_forall fun a j hj hj' v hv u _ => by
      have := h4 a _ (mem_shifts hj hj' hv) u (mem_univ u)
      simpa only [add_assoc] using this) g1 g2
  exact ⟨k, p₀, _, γ, hγ, h1, fun a u => h2 a u (mem_univ u), h3, H.rows⟩

/-- **Common contours for Δ > 1** (13b_precision.tex:205-250 and 312-350), t = arcosh Δ, as in `common_isotropic`.  The compact
set K lies in Re w ∉ πℤ, |Im w| < t, and in one period a₀ < Re w < a₀ + 2π; p₀ are the zeros in a₀ ≤ Re w < a₀ + 2π. -/
theorem common_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b₀ z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b₀ z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {t : ℝ} (ht : t = Real.arcosh Δ) (e : Ends)
    {M : Λ → ℕ} (r : ∀ a, Fin (M a) → ℂ ⊕ Bool) {C₁ : ℝ} (hM : ∀ᶠ a in F, (M a : ℝ) ≤ C₁ * n a)
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cyl ∘ r a))) F (𝓝 (∫ y, f (zeta y)
      ∂(target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl)))))
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, Real.sin w.re ≠ 0 ∧ |w.im| < t) {a₀ : ℝ} (hKa : ∀ w ∈ K, w.re ∈ Ioo a₀ (a₀ + 2*π)) (N : ℕ)
    (p' : ∀ a, ι' a → ℂ) {C₂ : ℝ} (hp' : ∀ᶠ a in F, (Fintype.card (ι' a) : ℝ) ≤ C₂ * n a) :
    ∃ (k : Λ → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ γ : ℝ), 0 < γ ∧ (∀ a i, ∃ σ ∈ shifts t N, Qcirc (r a) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.re ∈ Ico a₀ (a₀ + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ shifts t N, analyticOrderAt (fun z => Qcirc (r a) (z + σ)) u) ∧
      (∀ᶠ a in F, (Fintype.card (Fin (k a) ⊕ ι' a) : ℝ) ≤ C₀ * n a) ∧
      OffDiscs F n (fun a => bL (h a) (n a)) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε w =>
        ∀ j, 1 ≤ j → j ≤ N → ∀ i k, (i = 1 ∧ k = j+1) ∨ (i = 0 ∧ k = j+2) →
          ArcSums (e.h Complex.sin Complex.cos ((t:ℝ) * Complex.I) (n a)) (Qcirc (r a)) t ε (w + rowSh t j) i k := by
  obtain ⟨k, p₀, h1, h2, h3, h4⟩ := exists_family (Q := fun a => Qcirc (r a)) (V := shifts t N)
    (W := {u : ℂ | u.re ∈ Ico a₀ (a₀ + 2*π)}) (fun a => points_circ (r a) (shifts t N) a₀) hM p' hp'
  obtain ⟨g1, g2⟩ := bL_scales hn hh hh'
  have hU : IsOpen {u : ℂ | u.re ∈ Ioo a₀ (a₀ + 2*π)} := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨γ, hγ, H⟩ := contours_easyAxis (p := fun a => Sum.elim (p₀ a) (p' a)) hΔ hl hT ht e hn r hμ hK hK0 hU hKa
    N (.of_forall fun a j hj hj' v hv u hu => by
      have := h4 a _ (mem_shifts hj hj' hv) u (Ioo_subset_Ico_self hu)
      simpa only [add_assoc] using this) g1 g2
  exact ⟨k, p₀, _, γ, hγ, h1, h2, h3, H.rows⟩

/-- **Common contours for Δ < 1** (13b_precision.tex:205-250 and 312-350), φ(w) = sinh(w/2), t = πα.  Let B be a finite list of
arcs (τ,i,k), i < k.  For the potential of the weak limit μ₀ of the measures of the roots let 𝓛_β(x) - 𝓛_β'(x) ≥ γ, x = Re(w+τ),
β = Im(w+τ) + 2mt for both end edges m = i and m = k, β' = Im(w+τ) + 2lt for the edges l between them, for almost every w in a
neighbourhood U of the compact set K, x ≠ 0 on U.  Let p₀ be the zeros of the translates of Q at the vertices of the arcs, in one
period a₀ ≤ Im w < a₀ + 2π that contains K.  Then the sums over these arcs have the form `ArcSums` with relative size e^{-cL},
c < rγ, outside the discs. -/
theorem common_plane (e : Ends) (t : ℝ) {B : Finset (ℂ × ℕ × ℕ)} (hB : ∀ q ∈ B, q.2.1 < q.2.2) {M : Λ → ℕ}
    (r : ∀ a, Fin (M a) → ℂ ⊕ Bool) {C₁ : ℝ} (hM : ∀ᶠ a in F, (M a : ℝ) ≤ C₁ * n a) {μ₀ : Measure Cyl} [IsFiniteMeasure μ₀]
    (hμ : ∀ f : C(OnePoint ℂ, ℝ), Tendsto (fun a => ∫ y, f (zeta y) ∂(rootM (e.r * n a) (cylP ∘ r a))) F
      (𝓝 (∫ y, f (zeta y) ∂μ₀)))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) {a₀ : ℝ} (hKa : ∀ w ∈ K, w.im ∈ Ioo a₀ (a₀ + 2*π))
    (h0 : ∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0)
    (hD : ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 → ∀ᵐ w : ℂ, w ∈ U →
      γ ≤ min (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.1*t))
          (edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*q.2.2*t)) -
        edgePlane t (VC μ₀) (w + q.1).re ((w + q.1).im + 2*l*t))
    (p' : ∀ a, ι' a → ℂ) {C₂ : ℝ} (hp' : ∀ᶠ a in F, (Fintype.card (ι' a) : ℝ) ≤ C₂ * n a) :
    ∃ (k : Λ → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (C₀ : ℝ), (∀ a i, ∃ σ ∈ arcShifts t B, Qplane (r a) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico a₀ (a₀ + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ arcShifts t B, analyticOrderAt (fun z => Qplane (r a) (z + σ)) u) ∧
      (∀ᶠ a in F, (Fintype.card (Fin (k a) ⊕ ι' a) : ℝ) ≤ C₀ * n a) ∧
      OffDiscs F n (fun a => bL (h a) (n a)) (fun a => Sum.elim (p₀ a) (p' a)) K (e.r * γ) fun a ε w => ∀ q ∈ B,
        ArcSums (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) (n a)) (Qplane (r a)) t ε (w + q.1) q.2.1 q.2.2 := by
  obtain ⟨k, p₀, h1, h2, h3, h4⟩ := exists_family (Q := fun a => Qplane (r a)) (V := arcShifts t B)
    (W := {u : ℂ | u.im ∈ Ico a₀ (a₀ + 2*π)}) (fun a => points_plane (r a) (arcShifts t B) a₀) hM p' hp'
  obtain ⟨g1, g2⟩ := bL_scales hn hh hh'
  have hU' : IsOpen (U ∩ {u : ℂ | u.im ∈ Ioo a₀ (a₀ + 2*π)}) := hU.inter (isOpen_Ioo.preimage Complex.continuous_im)
  refine ⟨k, p₀, _, h1, h2, h3, ?_⟩
  have H := contours_plane (A := arcList B) (γ := γ) (p := fun a => Sum.elim (p₀ a) (p' a)) e t hn r hμ hK hU'
    (fun w hw => ⟨hKU hw, hKa w hw⟩) (fun q hq w hw => ?_) (fun q hq => ?_)
    (.of_forall fun a q hq v hv u hu => by
      have := h4 a _ (mem_arcShifts hq hv) u (Ioo_subset_Ico_self hu.2)
      simpa only [add_assoc] using this) g1 g2
  · refine H.mono fun a ε w hε h5 q hq => arc_sums (hB q hq) hε fun l hl hl' => ⟨?_, ?_⟩
    · exact h5 (q.1, q.2.1, l) (mem_arcList.2 ⟨q.2.1, q.2.2, l, hq, hl, hl', Or.inl rfl⟩)
    · exact h5 (q.1, q.2.2, l) (mem_arcList.2 ⟨q.2.1, q.2.2, l, hq, hl, hl', Or.inr rfl⟩)
  · obtain ⟨i, k, l, h5, -⟩ := mem_arcList.1 hq
    exact h0 _ h5 w hw.1
  · obtain ⟨i, k, l, h5, h6, h7, h8⟩ := mem_arcList.1 hq
    filter_upwards [hD _ h5 l h6 h7] with w hw hwU
    have h9 := hw hwU.1
    rcases h8 with h8 | h8 <;> rw [h8]
    · exact h9.trans (sub_le_sub_right (min_le_left _ _) _)
    · exact h9.trans (sub_le_sub_right (min_le_right _ _) _)

#print axioms OffDiscs.contours
#print axioms common_isotropic
#print axioms common_easyAxis
#print axioms common_plane

end XXZ.AnnalsGibbs.TBA.Trunc
end
