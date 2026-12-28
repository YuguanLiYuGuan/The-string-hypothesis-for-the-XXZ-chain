import Bridge.SixLoss

/-!
Theorem 6.2: the strings of a fixed type on the second scale, 13c_distinct.tex:234-272.

* `foreign_le`: the number of the roots that belong to no string with a type in T₁, from the counts of Theorem A;
* `Alone.scale`: the deviation of one string that is alone, from the contours of the second scale at one sample;
* `far_le`: the number of the strings of type i with a deviation larger than the one of the second scale, at one sample.

The statement in probability is `far_of_contours` in `SixProb`.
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

/-! ### The roots outside the strings of finitely many types -/

section Count
variable {X Z ι : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Z] [MeasurableSpace X] {lam : Measure X} {len : ι → ℕ}
  {hgt : ι → ℕ → Z} {ρ : ι → X → ℝ} {G : Set X} {N n : ℕ} {w : Fin n → Option (X × Z)} {ε : ℝ} {S : Strings len X n}
  {T₁ : Finset ι}

/-- The roots over G that belong to no string with a type in T₁ are at most the roots that are not over the exterior of G minus
the members of the strings with types in T₁. -/
theorem foreign_le (hN : 0 < N) (hF : Fits lam len hgt ρ G N w ε S) (h1 : ∀ i ∈ T₁, 1 ≤ len i) :
    ((foreign S w G T₁).ncard : ℝ) ≤ n - (hits w ((closure G)ᶜ ×ˢ univ) : ℝ) -
      ∑ i ∈ T₁, (len i : ℝ) * (((∫ x in G, ρ i x ∂lam) - ε) * N) := by
  classical
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h2 := Strings.count hF.near
  have h3 : foreign S w G T₁ ⊆ S.rest G w ∪ ⋃ s ∈ Finset.univ.filter (fun s => S.t s ∉ T₁), range (S.a s) := by
    rintro j ⟨⟨q, hq, hqG⟩, hj⟩
    by_cases h : ∃ s k, S.a s k = j
    · obtain ⟨s, k, rfl⟩ := h
      exact Or.inr (mem_iUnion₂.2 ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj s k rfl⟩, k, rfl⟩)
    · refine Or.inl ⟨fun s k h' => h ⟨s, k, h'⟩, fun q' hq' => ?_⟩
      obtain rfl : q = q' := Option.some_injective _ (hq.symm.trans hq')
      exact subset_closure hqG
  have h4 : (foreign S w G T₁).ncard ≤ (S.rest G w).ncard + ∑ s with S.t s ∉ T₁, len (S.t s) := by
    refine (ncard_le_ncard h3 (toFinite _)).trans ((ncard_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    refine (Finset.set_ncard_biUnion_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [← image_univ]
    refine (ncard_image_le (toFinite _)).trans ?_
    rw [ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have h5 : ∑ s with S.t s ∈ T₁, len (S.t s) + ∑ s with S.t s ∉ T₁, len (S.t s) = ∑ s, len (S.t s) :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have h6 : ((∑ s with S.t s ∈ T₁, len (S.t s) : ℕ) : ℝ) = ∑ i ∈ T₁, (len i : ℝ) * S.sum i fun _ => 1 := by
    have e1 : ∀ i ∈ T₁, (len i : ℝ) * S.sum i (fun _ => 1) = ∑ s, if S.t s = i then (len (S.t s) : ℝ) else 0 := fun i _ => by
      unfold Strings.sum
      rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.sum_filter, mul_comm, ← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr (by congr) fun s hs => ?_
      rw [(Finset.mem_filter.1 hs).2]
    rw [Finset.sum_congr rfl e1, Finset.sum_comm, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_ite_eq]
  have h7 : ∑ i ∈ T₁, (len i : ℝ) * (((∫ x in G, ρ i x ∂lam) - ε) * N) ≤ ∑ i ∈ T₁, (len i : ℝ) * S.sum i fun _ => 1 :=
    Finset.sum_le_sum fun i hi => by
      have e1 := abs_le.1 (hF.cen i (h1 i hi) (fun _ => 1) (LipschitzWith.const' 1) fun x => by simp)
      simp only [one_mul] at e1
      have e2 : (∫ x in G, ρ i x ∂lam) - ε ≤ S.sum i (fun _ => 1) / N := by linarith
      rw [le_div_iff₀ hN'] at e2
      exact mul_le_mul_of_nonneg_left e2 (Nat.cast_nonneg _)
  have h8 : ((foreign S w G T₁).ncard : ℝ) ≤ (S.rest G w).ncard + (∑ s with S.t s ∉ T₁, len (S.t s) : ℕ) := by exact_mod_cast h4
  have h9 : ((S.rest G w).ncard : ℝ) + ((∑ s with S.t s ∈ T₁, len (S.t s) : ℕ) + (∑ s with S.t s ∉ T₁, len (S.t s) : ℕ)) +
      hits w ((closure G)ᶜ ×ˢ univ) = n := by
    rw [← h5] at h2
    exact_mod_cast h2
  linarith

end Count

/-! ### One string on the second scale -/

section Scale
variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)} {Ψ : ι → ℂ → ℂ} {𝕍 κ' : Type*} [Fintype 𝕍]
  [Fintype κ'] {θ : 𝕍 → Z} {Θ : Finset Z} {S : Strings len X n} {s : Fin S.m} {a₁ a₂ x y₁ δ η e τ d : ℝ} {G : Set X}

/-- **One string that is alone** (13c_distinct.tex:234-268).  Let D be the discs of the first scale at one sample, and let the
second scale give, in every component without dilations and with at most |V| len i + 1 of the points, a union of new discs with
components of diameter at most d, on whose boundaries the estimates 𝒢 hold (`hsc`); let these estimates give the conclusions of
Lemma B.1 (`hLoc`).  Then the deviation of the string is at most d + e. -/
theorem Alone.scale (hC : Coord φ ψ) (hφ : InjOn φ (Ioo a₁ a₂))
    (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x))
    (hr : ∀ ζ : Z, ‖ζ‖ < y₁ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ → ψ y + θ₁ = ψ y' + θ₂ → θ₁ = θ₂ ∧ y = y')
    (hΘ : heights len hgt T E ⊆ Θ) (hΘ' : ∀ v, θ v ∈ Θ) (hi : S.t s ∈ T)
    (hE : ∀ k, 1 ≤ k → k ≤ len (S.t s) → hgt (S.t s) k ∉ E (S.t s))
    (hinj : ∀ k k', 1 ≤ k → k ≤ len (S.t s) → 1 ≤ k' → k' ≤ len (S.t s) → hgt (S.t s) k = hgt (S.t s) k' → k = k')
    (hδ : 0 < δ) (h1 : a₁ + 10*δ < x) (h2 : x + 10*δ < a₂) (hy : 10*δ ≤ y₁) (hηδ : 2*η ≤ δ) (he : e ≤ δ) (hτ : 10*δ < τ)
    (hS : S.Near hgt G w η) (hx : φ x = S.c s) {p : κ' → ℂ} {F : κ' → (𝕍 × Fin n) ⊕ ι} {L m₀ r₁ : ℝ} (D : Discs p L m₀ δ r₁)
    (hF : Listed φ ψ w θ T Ψ (CRect a₁ a₂ 0 τ) p F) (hA : Alone φ w T Ψ D.dil S s x (10*δ) e)
    (hp : ∀ θ₁ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect a₁ a₂ 0 τ, w j = some (φ z.re, ψ z.im + θ₁) → ∃ k, p k = z)
    {𝒢 : ℂ → Prop} (hsc : ∀ z₀, Disjoint (connectedComponentIn D.E z₀) D.dil →
      (D.inC z₀).card ≤ Fintype.card 𝕍 * len (S.t s) + 1 →
      ∃ ρ' : κ' → ℝ, (∀ i, 0 < ρ' i) ∧ D.small z₀ ρ' ⊆ connectedComponentIn D.E z₀ ∧
        (∀ z, diam (connectedComponentIn (D.small z₀ ρ') z) ≤ d) ∧
        ∀ u ∈ CRect a₁ a₂ 0 τ, u ∈ connectedComponentIn D.E z₀ \ interior (D.small z₀ ρ') → 𝒢 u)
    (hLoc : ∀ D', IsCompact D' → D' ⊆ CRect a₁ a₂ 0 τ → (∀ z ∈ frontier D', 𝒢 z) → ∃ m, Loc φ ψ len hgt T E w Ψ D' m)
    {σ N b₀ M : ℝ} (hb : 0 < b₀) (hPh : PhaseOn (Rect a₁ a₂ 0 τ) σ N b₀ M (Ψ (S.t s))) (k : Fin (len (S.t s))) :
    ∃ q, w (S.a s k) = some q ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ d + e := by
  classical
  have hz := members hlift hr (show η < y₁ by linarith) hS hx
  have hlen := S.pos s
  have hΘ₁ : ∀ k, 1 ≤ k → k ≤ len (S.t s) → hgt (S.t s) k ∈ Θ := fun k hk hk' => hΘ (mem_heights hi hk hk')
  obtain ⟨z₀, g1, g2, g3⟩ := hz ⟨len (S.t s) - 1, by omega⟩
  have g4 : ((⟨len (S.t s) - 1, by omega⟩ : Fin (len (S.t s))) : ℕ) + 1 = len (S.t s) := by
    change len (S.t s) - 1 + 1 = _
    omega
  rw [g4] at g1
  have g5 : dist z₀ (x:ℂ) ≤ δ := by linarith [le_re_im z₀ x]
  have hK : closedBall (x:ℂ) (10*δ) ⊆ Rect a₁ a₂ 0 τ := fun u hu => by
    have b1 := abs_le.1 ((re_le u x).trans (mem_closedBall.1 hu))
    exact ⟨⟨by linarith, by linarith⟩, by rw [add_zero]; exact ((im_le u x).trans (mem_closedBall.1 hu)).trans_lt hτ⟩
  have hball : ball (x:ℂ) (4*δ) ⊆ Rect a₁ a₂ 0 τ := fun u hu => hK (mem_closedBall.2 ((mem_ball.1 hu).le.trans (by linarith)))
  have hsubC : Rect a₁ a₂ 0 τ ⊆ CRect a₁ a₂ 0 τ := Inv.Rect_sub _ _ _ _
  obtain ⟨k₀, hk₀⟩ := hp _ (mem_heights hi hlen le_rfl) _ z₀ (hsubC (hball (mem_ball.2 (by linarith)))) g1
  have hE₀ : z₀ ∈ D.E := Or.inr (mem_iUnion.2 ⟨k₀, by rw [hk₀]; exact mem_closedBall_self (hδ.le.trans (D.ρ_mem k₀).1)⟩)
  obtain ⟨c1, c2, c3⟩ := Alone.component hC hφ hsep hΘ₁ hδ h1 h2 hy hηδ he hz D hΘ' (hK.trans hsubC) hF hA g5 hE₀
  obtain ⟨ρ', d1, d2, d3, d4⟩ := hsc z₀ c2 c3
  have hsm : IsClosed (D.small z₀ ρ') := isClosed_biUnion_finset fun _ _ => isClosed_closedBall
  have hsb : Bornology.IsBounded (D.small z₀ ρ') :=
    (Bornology.isBounded_biUnion_finset _).2 fun _ _ => isBounded_closedBall
  have hz₀ : z₀ ∈ D.small z₀ ρ' := mem_iUnion₂.2 ⟨k₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by
    rw [hk₀]; exact mem_connectedComponentIn hE₀⟩, by rw [hk₀]; exact mem_closedBall_self (d1 k₀).le⟩
  have e1 : IsCompact (connectedComponentIn (D.small z₀ ρ') z₀) := comp_compact hsm hsb z₀
  have e2 : connectedComponentIn (D.small z₀ ρ') z₀ ⊆ connectedComponentIn D.E z₀ := (connectedComponentIn_subset _ _).trans d2
  have e3 : connectedComponentIn (D.small z₀ ρ') z₀ ⊆ ball (x:ℂ) (4*δ) := e2.trans c1
  obtain ⟨m, hm⟩ := hLoc _ e1 (e3.trans (hball.trans hsubC)) fun z hz' => by
    have b1 := e1.isClosed.frontier_subset hz'
    exact d4 z (hsubC (hball (e3 b1))) ⟨e2 b1, comp_off hsm hz'⟩
  obtain ⟨q, f1, f2⟩ := Alone.deviation hC hsep hΘ₁ hδ hy hηδ hA hz e1 e3 hm hi (mem_connectedComponentIn hz₀) g1
    (fun θ₁ hθ => ⟨hΘ (Finset.mem_biUnion.2 ⟨_, hi, Finset.mem_union_right _ hθ⟩), fun k hk hk' h => hE k hk hk' (h ▸ hθ)⟩) hinj
    (phase_simple (Rect_open _ _ _ _) hb hPh (e3.trans hball)) hx k
  exact ⟨q, f1, f2.trans (by linarith [d3 z₀])⟩

/-- **The strings of type i with a large deviation** (13c_distinct.tex:234-272) at one sample: at most as many as the strings that
are not alone. -/
theorem far_le [DecidableEq ι] {i : ι} {T₁ : Finset ι} (hC : Coord φ ψ) (hφ : InjOn φ (Ioo a₁ a₂)) (hG : φ '' Ioo a₁ a₂ ⊆ G)
    (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x))
    (hr : ∀ ζ : Z, ‖ζ‖ < y₁ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ → ψ y + θ₁ = ψ y' + θ₂ → θ₁ = θ₂ ∧ y = y')
    (hΘ : heights len hgt T E ⊆ Θ) (hΘ' : ∀ v, θ v ∈ Θ) (hi : i ∈ T) (hE : ∀ k, 1 ≤ k → k ≤ len i → hgt i k ∉ E i)
    (hinj : ∀ k k', 1 ≤ k → k ≤ len i → 1 ≤ k' → k' ≤ len i → hgt i k = hgt i k' → k = k') {x₁ x₂ : ℝ} (h12 : x₁ ≤ x₂)
    (hδ : 0 < δ) (h1 : a₁ + 20*δ < x₁) (h2 : x₂ + 20*δ < a₂) (hy : 10*δ ≤ y₁) (hηδ : 2*η ≤ δ) (hτ : 10*δ < τ)
    (hS : S.Near hgt G w η) (hSep : Sep S) (hpos : ∀ s, ∀ y ∈ Ioo a₁ a₂, φ y = S.c s → Pos (Ψ (S.t s)) y)
    {p : κ' → ℂ} {F : κ' → (𝕍 × Fin n) ⊕ ι} {L m₀ r₁ : ℝ} (D : Discs p L m₀ δ r₁) (hF : Listed φ ψ w θ T Ψ (CRect a₁ a₂ 0 τ) p F)
    (hp : ∀ θ₁ ∈ heights len hgt T E, ∀ j, ∀ z ∈ CRect a₁ a₂ 0 τ, w j = some (φ z.re, ψ z.im + θ₁) → ∃ k, p k = z)
    {𝒢 : ℂ → Prop} (hsc : ∀ z₀, Disjoint (connectedComponentIn D.E z₀) D.dil → (D.inC z₀).card ≤ Fintype.card 𝕍 * len i + 1 →
      ∃ ρ' : κ' → ℝ, (∀ i, 0 < ρ' i) ∧ D.small z₀ ρ' ⊆ connectedComponentIn D.E z₀ ∧
        (∀ z, diam (connectedComponentIn (D.small z₀ ρ') z) ≤ d) ∧
        ∀ u ∈ CRect a₁ a₂ 0 τ, u ∈ connectedComponentIn D.E z₀ \ interior (D.small z₀ ρ') → 𝒢 u)
    (hLoc : ∀ D', IsCompact D' → D' ⊆ CRect a₁ a₂ 0 τ → (∀ z ∈ frontier D', 𝒢 z) → ∃ m, Loc φ ψ len hgt T E w Ψ D' m)
    {σ : ι → ℝ} {N b₀ M E₀ : ℝ} (hσ : ∀ i, σ i * σ i = 1) (hN : 0 < N) (hb : 0 < b₀)
    (hPh : ∀ k ∈ T, PhaseOn (Rect a₁ a₂ 0 τ) (σ k) N b₀ M (Ψ k))
    (hMod : ∀ k ∈ T, ∀ x ∈ Ioo (a₁ - τ) (a₂ + τ), |Real.log ‖Ψ k x‖| ≤ 2 * π * N * E₀) (he : E₀ / b₀ ≤ δ)
    (he' : M * E₀ / b₀^2 < τ) (hσ₀ : 2 * (10 * δ) < 1 / (N * M))
    (hfin : ∀ k ∈ (T ∪ T₁).erase i,
      (Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k) y} (2*(10*δ))).Finite) {r : ℝ}
    (hd : d + E₀ / b₀ ≤ r) :
    ((far S hgt w i (φ '' Icc x₁ x₂) r).ncard : ℝ) ≤
      ∑ D₁ ∈ D.marked, (1 + 2 * (diam D₁ + 2*(10*δ)) / (1 / (N * M))) + (foreign S w G T₁).ncard +
        ∑ k ∈ (T ∪ T₁).erase i,
          ((Pairs.Close {y ∈ Icc a₁ a₂ | Pos (Ψ i) y} {y ∈ Icc a₁ a₂ | Pos (Ψ k) y} (2*(10*δ))).ncard : ℝ) := by
  have hZ := fun k (hk : k ∈ T) => zeros_positions (by linarith : a₁ ≤ a₂) (by linarith) (hσ k) hN hb (hPh k hk) (hMod k hk)
    (by linarith) he'
  have hf : ∀ k, ∃ f : ℂ → ℝ, k ∈ T → (∀ z ∈ Rect a₁ a₂ 0 τ, z.re ∈ Icc a₁ a₂ → 1 + Ψ k z = 0 →
      f z ∈ Ioo (a₁ - τ) (a₂ + τ) ∧ Pos (Ψ k) (f z) ∧ dist z (f z : ℂ) ≤ E₀ / b₀) ∧
      InjOn f {z | z ∈ Rect a₁ a₂ 0 τ ∧ z.re ∈ Icc a₁ a₂ ∧ 1 + Ψ k z = 0} := fun k => by
    by_cases hk : k ∈ T
    · obtain ⟨-, -, f, hf⟩ := hZ k hk
      exact ⟨f, fun _ => hf⟩
    · exact ⟨0, fun h => absurd h hk⟩
  choose f hf using hf
  have hrect : ∀ z : ℂ, z.re ∈ Ioo a₁ a₂ → |z.im| ≤ 10 * δ → z ∈ Rect a₁ a₂ 0 τ := fun z hz hz' =>
    ⟨⟨by linarith [hz.1], by linarith [hz.2]⟩, by rw [add_zero]; linarith⟩
  have hfar : far S hgt w i (φ '' Icc x₁ x₂) r ⊆
      {s | S.t s = i ∧ ∃ x ∈ Icc x₁ x₂, φ x = S.c s ∧ ¬ Alone φ w T Ψ D.dil S s x (10 * δ) (E₀ / b₀)} := by
    rintro s ⟨hs, ⟨x, hx, hxs⟩, hs'⟩
    subst hs
    refine ⟨rfl, x, hx, hxs, fun hA => hs' fun k => ?_⟩
    obtain ⟨q', f1, f2⟩ := Alone.scale hC hφ hlift hr hsep hΘ hΘ' hi hE hinj hδ (by linarith [hx.1]) (by linarith [hx.2]) hy hηδ
      he hτ hS hxs D hF hA hp hsc hLoc hb (hPh _ hi) k
    exact ⟨q', f1, f2.trans hd⟩
  have hn := not_alone_le (T₁ := T₁) (f := f) (R := 10 * δ) (e := E₀ / b₀) (σ₀ := 1 / (N * M)) (A := D.dil) (Ψ := Ψ)
    hlift hG hS hSep hpos (by linarith) (by linarith) hσ₀
    (fun y hy y' hy' g1 g2 g3 => (hZ i hi).1 y (Ioo_subset_Icc_self hy) y' (Ioo_subset_Icc_self hy') g1 g2 g3)
    (fun k hk z hz hz' h0 => by
      obtain ⟨-, g1, g2⟩ := (hf k hk).1 z (hrect z hz hz') (Ioo_subset_Icc_self hz) h0
      exact ⟨g1, g2⟩)
    (fun k hk => by
      refine (hf k hk).2.mono ?_
      rintro z ⟨g1, g2, g3⟩
      exact ⟨hrect z g1 g2, Ioo_subset_Icc_self g1, g3⟩) hi hφ (by linarith)
    (x₁ := x₁) (x₂ := x₂) (by linarith) (by linarith) D.marked (fun z hz => ?_) (fun D₁ hD₁ => ?_) hfin
  · refine le_trans ?_ hn
    exact_mod_cast ncard_le_ncard hfar (toFinite _)
  · obtain ⟨b, hb', hz⟩ := mem_iUnion₂.1 hz
    have g1 : z ∈ D.E := Or.inl (mem_iUnion₂.2 ⟨b, hb', closedBall_subset_closedBall (by linarith [(D.R_mem b hb').1]) hz⟩)
    exact ⟨_, (D.mem_marked hδ).2 (not_disjoint_iff.2 ⟨z, mem_connectedComponentIn g1, mem_iUnion₂.2 ⟨b, hb', hz⟩⟩),
      mem_connectedComponentIn g1⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hD₁
    exact D.isBounded_E.subset (connectedComponentIn_subset _ _)

end Scale

#print axioms foreign_le
#print axioms Alone.scale
#print axioms far_le
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
