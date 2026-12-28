import Bridge.SixCells
import Bridge.SixCoord
import Bridge.SixMarked
import Bridge.SixOver

/-!
Strings over one interval of centres from the common contours, 13b_precision.tex:205-327, in a form that does not depend on the
regime.

The coordinates of the positions (`Coord`, `rootsOver`) and the conclusions of Lemma B.1 for one compact set (`Loc`) are those of
`SixCoord`.

* `cells_of_sets`: finitely many disjoint compact sets D for which `Loc` holds, whose diameters outside a subfamily 𝔐 are small,
  are cells in the sense of `Cells`; the centres of the strings over D are the available positions that belong to different zeros
  of 1 + Ψ_i in D;
* `piece_of_contours`: with the components of the common contours of the first scale, h_L → ∞, h_L = o(L), there are strings over
  the interval J with the deviation e^{-h_L} and the numbers N∫_J ρ_i + o(N), with probability tending to one.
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

/-! ### The cells at one sample -/

section Sets
variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z}
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)}

/-- **Cells from compact sets** at one sample (13b_precision.tex:216-219, 294-325).  The sets D ∈ 𝒟 are compact, disjoint and lie
over (x₁,x₂) near the real axis (`h1`, `h2`); every root over (a,b) near one of the heights lies over one of them (`h3`); `Loc`
holds for them (`h4`); the sets in 𝔐 have at most κ strings of each type (`h5`), and the others are small (`h6`).  The zeros of
1 + Ψ_i in these sets are simple (`h7`), and f_i maps them injectively to available positions at distance at most e (`h8`). -/
theorem cells_of_sets (hC : Coord φ ψ) {x₁ x₂ a b r r₀ y₁ η κ e : ℝ} (hφ : InjOn φ (Ioo x₁ x₂))
    (hr : ∀ ζ : Z, ‖ζ‖ < r → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ ∈ heights len hgt T E, ∀ θ' ∈ heights len hgt T E, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ →
      ψ y + θ = ψ y' + θ' → θ = θ' ∧ y = y')
    {Ψ : ι → ℂ → ℂ} {f : ι → ℂ → ℝ} {𝒟 𝔐 : Finset (Set ℂ)} {m : Set ℂ → ι → ℕ}
    (h1 : ∀ D ∈ 𝒟, IsCompact D ∧ ∀ u ∈ D, u.re ∈ Ioo x₁ x₂ ∧ |u.im| ≤ y₁ ∧ |u.im| ≤ r₀)
    (h2 : ∀ D ∈ 𝒟, ∀ D' ∈ 𝒟, D ≠ D' → Disjoint D D')
    (h3 : ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z : ℂ, z.re ∈ Ioo a b → |z.im| < r → w j = some (φ z.re, ψ z.im + θ) →
      ∃ D ∈ 𝒟, z ∈ D)
    (h4 : ∀ D ∈ 𝒟, Loc φ ψ len hgt T E w Ψ D (m D)) (h5 : ∀ i ∈ T, ∑ D ∈ 𝔐, (m D i : ℝ) ≤ κ)
    (h6 : ∀ D ∈ 𝒟, D ∉ 𝔐 → diam D + e ≤ η ∧ ∀ u ∈ D, x₁ + (diam D + e) < u.re ∧ u.re < x₂ - (diam D + e))
    (h7 : ∀ i ∈ T, ∀ D ∈ 𝒟, AnalyticOnNhd ℂ (fun z => 1 + Ψ i z) D ∧
      ∀ z ∈ D, 1 + Ψ i z = 0 → analyticOrderAt (fun z => 1 + Ψ i z) z = 1)
    (h8 : ∀ i ∈ T, (∀ D ∈ 𝒟, ∀ z ∈ D, 1 + Ψ i z = 0 → Pos (Ψ i) (f i z) ∧ dist z (f i z : ℂ) ≤ e) ∧
      InjOn (f i) {z | (∃ D ∈ 𝒟, z ∈ D) ∧ 1 + Ψ i z = 0})
    {Φ : ι → X → Prop} (hΦ : ∀ i ∈ T, ∀ x ∈ Ioo x₁ x₂, Pos (Ψ i) x → Φ i (φ x)) :
    Cells len hgt T E (φ '' Ioo a b) (φ '' Ioo x₁ x₂) w r r₀ η κ Φ 𝒟 𝔐 (rootsOver φ ψ w) m := by
  have hdZ : ∀ (y : ℝ) (θ : Z), dist (ψ y + θ) θ ≤ |y| := fun y θ => by
    rw [dist_eq_norm, add_sub_cancel_right]; exact hC.normZ y
  have hcen : ∀ (D : Set ℂ) (i : ι), ∃ c : ℕ → ℝ, D ∈ 𝒟 → i ∈ T →
      (∀ s < m D i, Pos (Ψ i) (c s) ∧ ∃ z ∈ D, 1 + Ψ i z = 0 ∧ c s = f i z) ∧
      (∀ s < m D i, ∀ s' < m D i, c s = c s' → s = s') ∧ ∀ s < m D i, ∀ z ∈ D, dist z (c s : ℂ) ≤ diam D + e := fun D i => by
    by_cases hD : D ∈ 𝒟
    · by_cases hi : i ∈ T
      · obtain ⟨c, hc⟩ := centres (h1 D hD).1 (h7 i hi D hD).1 (h7 i hi D hD).2 ((h8 i hi).1 D hD)
          ((h8 i hi).2.mono (show {z | z ∈ D ∧ 1 + Ψ i z = 0} ⊆ {z | (∃ D ∈ 𝒟, z ∈ D) ∧ 1 + Ψ i z = 0} from
            fun z hz => ⟨⟨D, hD, hz.1⟩, hz.2⟩)) ((h4 D hD).le i hi)
        exact ⟨c, fun _ _ => hc⟩
      · exact ⟨0, fun _ h => absurd h hi⟩
    · exact ⟨0, fun h => absurd h hD⟩
  choose c hc using hcen
  have hcJ : ∀ D ∈ 𝒟, D ∉ 𝔐 → ∀ i ∈ T, ∀ s < m D i, c D i s ∈ Ioo x₁ x₂ := fun D hD hD' i hi s hs => by
    obtain ⟨-, z, hz, -, -⟩ := (hc D i hD hi).1 s hs
    have a1 := (Complex.abs_re_le_norm (z - (c D i s : ℂ))).trans
      ((dist_eq_norm z (c D i s : ℂ)).ge.trans ((hc D i hD hi).2.2 s hs z hz))
    rw [Complex.sub_re, Complex.ofReal_re] at a1
    have a2 := abs_le.1 a1
    have a3 := (h6 D hD hD').2 z hz
    exact ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_, ?_, fun D hD => (h4 D hD).count, h5, fun D hD _ => (h4 D hD).alloc,
    ⟨fun D i s => φ (c D i s), fun D hD hD' i hi s hs => ⟨mem_image_of_mem φ (hcJ D hD hD' i hi s hs),
      hΦ i hi _ (hcJ D hD hD' i hi s hs) ((hc D i hD hi).1 s hs).1, ?_⟩, ?_⟩⟩
  · rintro θ hθ j ⟨⟨x, ζ⟩, ⟨⟨x, hx, rfl⟩, hζ⟩, hj⟩
    rw [mem_ball, dist_eq_norm] at hζ
    obtain ⟨y, hy, e⟩ := hr _ hζ
    have hj' : w j = some (φ (⟨x, y⟩ : ℂ).re, ψ (⟨x, y⟩ : ℂ).im + θ) := by
      change w j = some (φ x, ψ y + θ)
      rw [e, sub_add_cancel]; exact hj
    obtain ⟨D, hD, hz⟩ := h3 θ hθ j ⟨x, y⟩ hx (hy.trans_lt hζ) hj'
    exact ⟨D, hD, _, hz, hj'⟩
  · rintro θ - D hD j ⟨u, hu, hj⟩
    obtain ⟨a1, -, a3⟩ := (h1 D hD).2 u hu
    exact ⟨_, ⟨mem_image_of_mem φ a1, (hdZ _ _).trans a3⟩, hj⟩
  · intro D hD D' hD' hne θ hθ θ' hθ'
    refine disjoint_left.2 ?_
    rintro j ⟨u, hu, hj⟩ ⟨u', hu', hj'⟩
    have a1 := Option.some_injective _ (hj.symm.trans hj')
    rw [Prod.mk.injEq] at a1
    obtain ⟨b1, b2, -⟩ := (h1 D hD).2 u hu
    obtain ⟨b1', b2', -⟩ := (h1 D' hD').2 u' hu'
    have a2 := hφ b1 b1' a1.1
    have a3 := (hsep θ hθ θ' hθ' _ _ b2 b2' a1.2).2
    exact disjoint_left.1 (h2 D hD D' hD' hne) hu (Complex.ext a2 a3 ▸ hu')
  · rintro k - - j ⟨u, hu, hj⟩
    have a1 := (hc D i hD hi).2.2 s hs u hu
    have a2 := (Complex.abs_re_le_norm (u - (c D i s : ℂ))).trans ((dist_eq_norm u (c D i s : ℂ)).ge.trans a1)
    have a3 := (Complex.abs_im_le_norm (u - (c D i s : ℂ))).trans ((dist_eq_norm u (c D i s : ℂ)).ge.trans a1)
    rw [Complex.sub_re, Complex.ofReal_re] at a2
    rw [Complex.sub_im, Complex.ofReal_im, sub_zero] at a3
    refine ⟨_, hj, mem_image_of_mem φ ((h1 D hD).2 u hu).1, ?_⟩
    rw [Prod.dist_eq]
    exact (max_le ((hC.distX _ _).trans a2) ((hdZ _ _).trans a3)).trans (h6 D hD hD').1
  · intro i hi D hD hDM D' hD' hDM' s hs s' hs' e'
    have a1 := hφ (hcJ D hD hDM i hi s hs) (hcJ D' hD' hDM' i hi s' hs') e'
    obtain ⟨-, z, hz, hz0, a2⟩ := (hc D i hD hi).1 s hs
    obtain ⟨-, z', hz', hz0', a2'⟩ := (hc D' i hD' hi).1 s' hs'
    have a3 : z = z' := (h8 i hi).2 ⟨⟨D, hD, hz⟩, hz0⟩ ⟨⟨D', hD', hz'⟩, hz0'⟩ (by rw [← a2, ← a2', a1])
    have a4 : D = D' := by
      by_contra hne
      exact disjoint_left.1 (h2 D hD D' hD' hne) hz (a3 ▸ hz')
    subst a4
    exact ⟨rfl, (hc D i hD hi).2.1 s hs s' hs' a1⟩

/-- **Cells from the discs of the common contours** at one sample (13b_precision.tex:240-250, 312-325).  S are the discs of
`Trunc.Contours`; the cells are the components of their union that contain one of the points p and meet the rectangle
x₁+s < Re z < x₂-s, |Im z| < y₂.  By `c1` the conclusions `Loc` hold for a compact set whose frontier avoids the interior of the
discs; there are at most εL marked components of total diameter at most ε (`c2`, `c3`), and all others have a diameter at most
η - e (`c4`).  Every root over the rectangle at one of the heights is one of the points p (`c5`). -/
theorem cells_of_discs (hC : Coord φ ψ) {x₁ x₂ s y₁ y₂ r₀ τ ε e η : ℝ} (h12 : x₁ ≤ x₂) (hφ : InjOn φ (Ioo x₁ x₂))
    (hr : ∀ ζ : Z, ‖ζ‖ < y₂ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ ∈ heights len hgt T E, ∀ θ' ∈ heights len hgt T E, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ →
      ψ y + θ = ψ y' + θ' → θ = θ' ∧ y = y')
    (hε : 0 < ε) (he : 0 ≤ e) (hεs : 4 * ε ≤ s) (hηs : 4 * η ≤ s) (hηε : η ≤ ε) (hεy : ε ≤ y₂)
    (hy₁ : 2 * y₂ ≤ y₁) (hyr : 2 * y₂ ≤ r₀) (hyτ : 4 * y₂ ≤ τ) (hετ : 8 * ε ≤ τ)
    {Ψ : ι → ℂ → ℂ} {κ' : Type*} [Fintype κ'] {p : κ' → ℂ} {L m₀ δ₀ r₁ : ℝ} (S : Discs p L m₀ δ₀ r₁) (hδ₀ : 0 < δ₀)
    (c1 : ∀ D, IsCompact D → D ⊆ CRect x₁ x₂ 0 τ → (∀ z ∈ frontier D, z ∉ interior S.E) →
      ∃ m, Loc φ ψ len hgt T E w Ψ D m)
    (c2 : (S.marked.card : ℝ) ≤ ε * L) (c3 : ∑ D ∈ S.marked, diam D ≤ ε)
    (c4 : ∀ z, Disjoint (connectedComponentIn S.E z) S.dil → diam (connectedComponentIn S.E z) + e ≤ η)
    (c5 : ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect x₁ x₂ 0 τ, w j = some (φ z.re, ψ z.im + θ) → ∃ k, p k = z)
    {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {N b₀ M E₀ : ℝ} (hN : 0 < N) (hb : 0 < b₀) (hM : 0 ≤ M)
    (hPh : ∀ i ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ i) N b₀ M (Ψ i))
    (hMod : ∀ i ∈ T, ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ i x‖| ≤ 2 * π * N * E₀) (hE : E₀ / b₀ ≤ e)
    (hE1 : E₀ / b₀ < τ) (hE2 : M * E₀ / b₀^2 < τ)
    {Φ : ι → X → Prop} (hΦ : ∀ i ∈ T, ∀ x ∈ Ioo x₁ x₂, Pos (Ψ i) x → Φ i (φ x)) :
    ∃ (𝒟 𝔐 : Finset (Set ℂ)) (m : Set ℂ → ι → ℕ), Cells len hgt T E (φ '' Ioo (x₁ + s) (x₂ - s)) (φ '' Ioo x₁ x₂) w y₂ r₀ η
      (8 * N * M * ε + ε * L) Φ 𝒟 𝔐 (rootsOver φ ψ w) m := by
  classical
  have hτ : 0 < τ := by linarith
  set 𝒟 : Finset (Set ℂ) := (Finset.univ.image fun k => connectedComponentIn S.E (p k)).filter fun D =>
    ∃ z ∈ D, z.re ∈ Ioo (x₁ + s) (x₂ - s) ∧ |z.im| < y₂ with h𝒟
  have hD : ∀ D ∈ 𝒟, (∃ k, connectedComponentIn S.E (p k) = D) ∧ ∃ z ∈ D, z.re ∈ Ioo (x₁ + s) (x₂ - s) ∧ |z.im| < y₂ :=
    fun D hD => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hD
      obtain ⟨k, -, h3⟩ := Finset.mem_image.1 h1
      exact ⟨⟨k, h3⟩, h2⟩
  have hDc : ∀ D ∈ 𝒟, IsCompact D := fun D h => by
    obtain ⟨⟨k, rfl⟩, -⟩ := hD D h
    exact comp_compact S.isClosed_E S.isBounded_E _
  have hdiam : ∀ D ∈ 𝒟, diam D ≤ ε := fun D h => by
    obtain ⟨⟨k, rfl⟩, -⟩ := hD D h
    by_cases h1 : connectedComponentIn S.E (p k) ∈ S.marked
    · exact (Finset.single_le_sum (f := fun D : Set ℂ => diam D) (fun _ _ => diam_nonneg) h1).trans c3
    · rw [S.mem_marked hδ₀, not_not] at h1
      linarith [c4 _ h1]
  have hbox : ∀ D ∈ 𝒟, ∀ u ∈ D, x₁ + s - ε < u.re ∧ u.re < x₂ - s + ε ∧ |u.im| < y₂ + ε := fun D h u hu => by
    obtain ⟨-, z, hz, h1, h2⟩ := hD D h
    have a1 := (dist_le_diam_of_mem (hDc D h).isBounded hu hz).trans (hdiam D h)
    have a2 := abs_le.1 ((Complex.abs_re_le_norm (u - z)).trans ((dist_eq_norm u z).ge.trans a1))
    have a3 := abs_le.1 ((Complex.abs_im_le_norm (u - z)).trans ((dist_eq_norm u z).ge.trans a1))
    rw [Complex.sub_re] at a2
    rw [Complex.sub_im] at a3
    have a4 := abs_lt.1 h2
    exact ⟨by linarith [h1.1], by linarith [h1.2], abs_lt.2 ⟨by linarith, by linarith⟩⟩
  have hsub : ∀ D ∈ 𝒟, D ⊆ Rect x₁ x₂ 0 τ := fun D h u hu => by
    obtain ⟨a1, a2, a3⟩ := hbox D h u hu
    exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero]; linarith⟩
  have hloc : ∀ D, ∃ m, D ∈ 𝒟 → Loc φ ψ len hgt T E w Ψ D m := fun D => by
    by_cases h : D ∈ 𝒟
    · obtain ⟨m, hm⟩ := c1 D (hDc D h) ((hsub D h).trans (Inv.Rect_sub _ _ _ _)) fun z hz => by
        obtain ⟨⟨k, rfl⟩, -⟩ := hD D h
        exact comp_off S.isClosed_E hz
      exact ⟨m, fun _ => hm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose m hm using hloc
  have hf : ∀ i, ∃ f : ℂ → ℝ, i ∈ T → (∀ z ∈ Rect x₁ x₂ 0 τ, z.re ∈ Icc x₁ x₂ → 1 + Ψ i z = 0 →
      f z ∈ Ioo (x₁ - τ) (x₂ + τ) ∧ Pos (Ψ i) (f z) ∧ dist z (f z : ℂ) ≤ E₀ / b₀) ∧
      InjOn f {z | z ∈ Rect x₁ x₂ 0 τ ∧ z.re ∈ Icc x₁ x₂ ∧ 1 + Ψ i z = 0} := fun i => by
    by_cases hi : i ∈ T
    · obtain ⟨-, -, f, hf⟩ := zeros_positions h12 hτ (hσ i) hN hb (hPh i hi) (hMod i hi) hE1 hE2
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose f hf using hf
  have hre : ∀ D ∈ 𝒟, ∀ u ∈ D, u.re ∈ Icc x₁ x₂ := fun D h u hu => by
    obtain ⟨a1, a2, -⟩ := hbox D h u hu
    exact ⟨by linarith, by linarith⟩
  refine ⟨𝒟, 𝒟.filter fun D => D ∈ S.marked, m, cells_of_sets hC hφ hr hsep (f := f) (e := e)
    (fun D h => ⟨hDc D h, fun u hu => ?_⟩) (fun D h D' h' hne => ?_) (fun θ hθ j z h1 h2 hj => ?_) hm (fun i hi => ?_)
    (fun D h h' => ?_)
    (fun i hi D h => phase_simple (Rect_open _ _ _ _) hb (hPh i hi) (hsub D h))
    (fun i hi => ⟨fun D h z hz h0 => ?_, (hf i hi).2.mono ?_⟩) hΦ⟩
  · obtain ⟨a1, a2, a3⟩ := hbox D h u hu
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · obtain ⟨⟨k, rfl⟩, -⟩ := hD D h
    obtain ⟨⟨k', rfl⟩, -⟩ := hD D' h'
    by_contra h1
    obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h1
    exact hne ((connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm)
  · have h3 := abs_lt.1 h2
    obtain ⟨k, rfl⟩ := c5 θ hθ j z (Inv.Rect_sub _ _ _ _ ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, by
      rw [add_zero, abs_lt]; constructor <;> linarith⟩) hj
    have hk : p k ∈ connectedComponentIn S.E (p k) := mem_connectedComponentIn
      (.inr (mem_iUnion.2 ⟨k, mem_closedBall_self (hδ₀.le.trans (S.ρ_mem k).1)⟩))
    exact ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (Finset.mem_univ k), p k, hk, h1, h2⟩, hk⟩
  · have hs𝔐 : (𝒟.filter fun D => D ∈ S.marked) ⊆ S.marked := fun D h => (Finset.mem_filter.1 h).2
    have a1 := marked_loss (Rect_open x₁ x₂ 0 τ) (hσ i) hN hb hM (hPh i hi) hε (𝒟.filter fun D => D ∈ S.marked)
      ((Finset.sum_le_sum_of_subset_of_nonneg hs𝔐 fun _ _ _ => diam_nonneg).trans c3) (fun D h => by
        have h' := (Finset.mem_filter.1 h).1
        refine ⟨hDc D h', fun z hz u hu => ?_⟩
        obtain ⟨b1, b2, b3⟩ := hbox D h' z hz
        rw [mem_ball, dist_eq_norm] at hu
        have b4 := abs_lt.1 ((Complex.abs_re_le_norm (u - z)).trans_lt hu)
        have b5 := abs_lt.1 ((Complex.abs_im_le_norm (u - z)).trans_lt hu)
        have b6 := abs_lt.1 b3
        rw [Complex.sub_re] at b4
        rw [Complex.sub_im] at b5
        exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero, abs_lt]; constructor <;> linarith⟩)
      (m := fun D => m D i) fun D h => (hm D (Finset.mem_filter.1 h).1).le i hi
    have a2 : ((𝒟.filter fun D => D ∈ S.marked).card : ℝ) ≤ S.marked.card := by exact_mod_cast Finset.card_le_card hs𝔐
    exact a1.trans (by linarith)
  · obtain ⟨⟨k, rfl⟩, -⟩ := hD D h
    have h1 : connectedComponentIn S.E (p k) ∉ S.marked := fun h1 => h' (Finset.mem_filter.2 ⟨h, h1⟩)
    rw [S.mem_marked hδ₀, not_not] at h1
    have h2 := c4 _ h1
    refine ⟨h2, fun u hu => ?_⟩
    obtain ⟨a1, a2, -⟩ := hbox _ h u hu
    exact ⟨by linarith, by linarith⟩
  · obtain ⟨-, a1, a2⟩ := (hf i hi).1 z (hsub D h hz) (hre D h z hz) h0
    exact ⟨a1, a2.trans hE⟩
  · rintro z ⟨⟨D, h, hz⟩, h0⟩
    exact ⟨hsub D h hz, hre D h z hz, h0⟩

end Sets

/-! ### The strings over one interval -/

section Piece
variable {X Z ι : Type*} [PseudoMetricSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Z] [MeasurableSpace Z] [BorelSpace Z] [Countable ι] {lam : Measure X} [SFinite lam]
  {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {T : Finset ι} {E : ι → Finset Z}
  {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {n : ∀ L, Ω L → ℕ} {P : ∀ L, Measure (Ω L)}
  {w : ∀ L ω, Fin (n L ω) → Option (X × Z)} {q : ℕ}

/-- **Strings over one interval of centres from the common contours** (13b_precision.tex:205-327), first scale: h_L → ∞ and the
contours of `Trunc.Contours` for h.  Let N_L = qL, let the roots satisfy the weak convergence of Theorem A(i) with the string
densities ρ_i, and let the number of the strings of type i ∈ T be the number of the roots at the height of the last member minus
the numbers at the heights in E i, for the limiting measure (`hE`) and over every compact set whose frontier carries the estimates
G (`hLoc`).  On the rectangle about [x₁,x₂] the functions Ψ_i have the bounds `PhaseOn` (`hPh`) and nearly the modulus 1 on the
real axis (`hMod`), and every root there at one of the heights is one of the points p (`hp`).  Then for every δ > 0, with
probability tending to one, there are strings with types in T and centres in J = φ((x₁,x₂)), with the deviation e^{-h_L} and the
numbers N_L∫_J ρ_i + O(δN_L); their centres are available positions of Ψ_i and are different for strings of one type. -/
theorem piece_of_contours (hC : Coord φ ψ) (hq : 0 < q) (hR : RootsTo P (fun L => q * L) w (strP lam len hgt ρ))
    (hD : Dn lam len ρ) (hT : ∀ i ∈ T, 1 ≤ len i)
    (hE : ∀ i ∈ T, ∀ i', (mult len hgt i' {hgt i (len i)} : ℤ) - ∑ θ ∈ E i, (mult len hgt i' {θ} : ℤ) =
      open Classical in if i' = i then 1 else 0)
    {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂) (hφ : InjOn φ (Ioo x₁ x₂)) (hJ0 : lam (frontier (φ '' Ioo x₁ x₂)) = 0)
    {h : ℕ → ℝ} (hh : Tendsto h atTop atTop) {κ' : (Σ L, Ω L) → Type*} [∀ a, Fintype (κ' a)] {p : ∀ a, κ' a → ℂ} {τ γ : ℝ}
    (hτ : 0 < τ) (hγ : 0 < γ) {G : (Σ L, Ω L) → ℝ → ℝ → ℂ → Prop}
    (hc : Contours (likely P) (fun a => a.1) (fun a => h a.1) p (CRect x₁ x₂ 0 τ) γ G)
    {Ψ : ι → (Σ L, Ω L) → ℂ → ℂ} {σ : ι → ℝ} (hσ : ∀ i, σ i * σ i = 1) {b₀ M : ℝ} (hb : 0 < b₀)
    (hPh : ∀ᶠ a in likely P, ∀ i ∈ T, PhaseOn (Rect x₁ x₂ 0 τ) (σ i) ((q * a.1 : ℕ) : ℝ) b₀ M (Ψ i a))
    (hMod : ∀ᶠ a in likely P, ∀ i ∈ T, ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), |Real.log ‖Ψ i a x‖| ≤ 3 * Real.exp (-(γ/2 * a.1)))
    {ε₀ η₀ : ℝ} (hε₀ : 0 < ε₀) (hη₀ : 0 < η₀)
    (hLoc : ∀ᶠ a : Σ L, Ω L in likely P, ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ D, IsCompact D → D ⊆ CRect x₁ x₂ 0 τ →
      (∀ z ∈ frontier D, G a ε η₀ z) → ∃ m, Loc φ ψ len hgt T E (w a.1 a.2) (fun i => Ψ i a) D m)
    (hp : ∀ᶠ a : Σ L, Ω L in likely P, ∀ θ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect x₁ x₂ 0 τ,
      w a.1 a.2 j = some (φ z.re, ψ z.im + θ) → ∃ k, p a k = z)
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L => P L {ω | ¬ ∃ S : Strings len X (n L ω),
      OnPiece lam len hgt ρ T (φ '' Ioo x₁ x₂) (q * L) (w L ω) (Real.exp (-h L)) δ S ∧
        (∀ s, ∃ x ∈ Ioo x₁ x₂, S.c s = φ x ∧ Pos (Ψ (S.t s) ⟨L, ω⟩) x) ∧ Sep S}) atTop (𝓝 0) := by
  have hs : ∀ k : ℕ, 0 < 1 / ((k:ℝ) + 1) := fun k => Nat.one_div_pos_of_nat
  have hN : Tendsto (fun L : ℕ => q * L) atTop atTop := tendsto_id.const_mul_atTop' hq
  refine piece_of_cells (𝔻 := Set ℂ) (E := E) hN hR hD hT hE hJ0
    (U := fun k : ℕ => φ '' Ioo (x₁ + 1 / ((k:ℝ) + 1)) (x₂ - 1 / ((k:ℝ) + 1))) (fun k => hC.opn _ _)
    (fun k k' hk => image_mono fun x hx => ?_) ?_ (Φ := fun L ω i c => ∃ x ∈ Ioo x₁ x₂, c = φ x ∧ Pos (Ψ i ⟨L, ω⟩) x)
    (fun k r₀ hr₀ => ?_) hδ
  · have h1 := Nat.one_div_le_one_div (α := ℝ) hk
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    have h1 := hk.trans_le (min_le_left _ _)
    have h2 := hk.trans_le (min_le_right _ _)
    exact mem_iUnion.2 ⟨k, mem_image_of_mem φ ⟨by linarith, by linarith⟩⟩
  obtain ⟨y₁, hy₁, hsep⟩ := hC.sep (heights len hgt T E)
  obtain ⟨y₀, hy₀, -, hloc⟩ := hC.loc
  obtain ⟨y₂, hy₂, g1, g2, g3, g4⟩ : ∃ y₂ : ℝ, 0 < y₂ ∧ 2 * y₂ ≤ y₁ ∧ 2 * y₂ ≤ r₀ ∧ 4 * y₂ ≤ τ ∧ y₂ ≤ y₀ := by
    refine ⟨min (min (y₁/2) (r₀/2)) (min (τ/4) y₀), by positivity, ?_, ?_, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    · linarith [(min_le_left (min (y₁/2) (r₀/2)) (min (τ/4) y₀)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min (y₁/2) (r₀/2)) (min (τ/4) y₀)).trans (min_le_right _ _)]
    · linarith [(min_le_right (min (y₁/2) (r₀/2)) (min (τ/4) y₀)).trans (min_le_left _ _)]
  refine ⟨y₂, hy₂, fun κ hκ => ?_⟩
  set M' := max M 0 with hM'
  have hM0 : 0 ≤ M' := le_max_right _ _
  set s := 1 / ((k:ℝ) + 1) with hs'
  obtain ⟨ε, hε, g5, g6, g7, g8⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * ε ≤ s ∧ ε ≤ y₂ ∧ 8 * ε ≤ τ ∧ (8 * M' + 1) * ε ≤ κ := by
    have a0 : 0 < 8 * M' + 1 := by linarith
    refine ⟨min (min (s/4) y₂) (min (τ/8) (κ / (8 * M' + 1))), lt_min (lt_min (by linarith [hs k]) hy₂)
      (lt_min (by linarith) (div_pos hκ a0)), ?_, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
    · linarith [(min_le_left (min (s/4) y₂) (min (τ/8) (κ / (8 * M' + 1)))).trans (min_le_left _ _)]
    · linarith [(min_le_right (min (s/4) y₂) (min (τ/8) (κ / (8 * M' + 1)))).trans (min_le_left _ _)]
    · have a1 := (min_le_right (min (s/4) y₂) (min (τ/8) (κ / (8 * M' + 1)))).trans (min_le_right _ _)
      calc _ ≤ (8 * M' + 1) * (κ / (8 * M' + 1)) := mul_le_mul_of_nonneg_left a1 a0.le
        _ = κ := mul_div_cancel₀ _ a0.ne'
  obtain ⟨r₁, hr₁⟩ := (hc.2 (γ/2) (by linarith) (by linarith) ε hε).exists
  have hL : Tendsto (fun a : Σ L, Ω L => (a.1 : ℝ)) (likely P) atTop :=
    likely_fst P tendsto_natCast_atTop_atTop
  have hexp : Tendsto (fun a : Σ L, Ω L => Real.exp (-(γ/2 * a.1))) (likely P) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (hL.const_mul_atTop (by linarith))
  have hη : Tendsto (fun a : Σ L, Ω L => Real.exp (-h a.1)) (likely P) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (likely_fst P hh)
  have e1 : ∀ᶠ a : Σ L, Ω L in likely P, 3 * Real.exp (-(γ/2 * a.1)) / b₀ < τ := by
    have := (hexp.const_mul 3).div_const b₀
    rw [mul_zero, zero_div] at this
    exact this.eventually_lt_const hτ
  have e2 : ∀ᶠ a : Σ L, Ω L in likely P, M' * (3 * Real.exp (-(γ/2 * a.1))) / b₀^2 < τ := by
    have := ((hexp.const_mul 3).const_mul M').div_const (b₀^2)
    rw [mul_zero, mul_zero, zero_div] at this
    exact this.eventually_lt_const hτ
  filter_upwards [(hr₁ η₀ hη₀).1 (3/b₀), hPh, hMod, hLoc, hp, e1, e2, hexp.eventually_le_const hε₀, hη.eventually_le_const hε,
    hη.eventually_le_const (show 0 < s/4 by linarith [hs k]), hL.eventually_ge_atTop 1]
    with a ⟨S, _, b1, b2, b3, _, b4⟩ hPh hMod hLoc hp e1 e2 e3 e4 e5 e6
  have hqL : (a.1 : ℝ) ≤ ((q * a.1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left _ hq
  have hN1 : (1:ℝ) ≤ ((q * a.1 : ℕ) : ℝ) := e6.trans hqL
  have b5 : 1 ≤ 2 * π * ((q * a.1 : ℕ) : ℝ) := by nlinarith [Real.pi_gt_three]
  obtain ⟨𝒟, 𝔐, m, C⟩ := cells_of_discs hC h12 hφ (y₂ := y₂) (fun ζ hζ => hloc ζ (hζ.trans_le g4)) hsep hε
    (e := 3 / b₀ * Real.exp (-(γ/2 * a.1))) (by positivity) g5 (by linarith) e4 g6 g1 g2 g3 g7 S (Real.exp_pos _)
    (fun D hDc hDs hDf => hLoc _ (Real.exp_pos _).le e3 D hDc hDs fun z hz =>
      b1 z (hDs (hDc.isClosed.frontier_subset hz)) (hDf z hz)) b2 b3 b4 hp hσ (by linarith) hb hM0
    (fun i hi => (hPh i hi).mono subset_rfl le_rfl (le_max_left _ _))
    (E₀ := 3 * Real.exp (-(γ/2 * a.1))) (fun i hi x hx => (hMod i hi x hx).trans (le_mul_of_one_le_left (by positivity) b5))
    (le_of_eq (by ring)) e1 e2
    (Φ := fun i c => ∃ x ∈ Ioo x₁ x₂, c = φ x ∧ Pos (Ψ i a) x) fun i _ x hx hP => ⟨x, hx, rfl, hP⟩
  refine ⟨𝒟, 𝔐, _, m, { C with loss := fun i hi => (C.loss i hi).trans ?_ }⟩
  calc _ ≤ 8 * ((q * a.1 : ℕ) : ℝ) * M' * ε + ε * ((q * a.1 : ℕ) : ℝ) := by gcongr
    _ = (8 * M' + 1) * ε * ((q * a.1 : ℕ) : ℝ) := by ring
    _ ≤ κ * ((q * a.1 : ℕ) : ℝ) := by gcongr
end Piece

#print axioms cells_of_sets
#print axioms cells_of_discs
#print axioms piece_of_contours

end XXZ.AnnalsGibbs.TBA.Bridge.Six
