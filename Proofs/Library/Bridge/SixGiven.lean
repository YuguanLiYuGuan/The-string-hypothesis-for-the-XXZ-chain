import Bridge.SixPiece
import Bridge.SixFixed

/-!
Theorem 6.2 at one sample (13c_distinct.tex:234-266).

A string s of type i with the centre x is alone (`Alone`) if in the disc of radius R about x there are no point of the dilated
discs, no root of another string and no root outside the strings, and no zero of a function 1 + Ψ_k except the one that belongs
to x.  The points of the contours are the translates of the roots and the zeros of the functions 1 + Ψ_k (`Listed`).

* `Alone.component`: with R = 10δ the component of the contours at a member of the string lies within 4δ of x, meets no dilation,
  and contains at most |V| len i + 1 points, V the set of the translates; the bound depends on the type i only;
* `Alone.deviation`: in a component of the second scale that contains the last member, Lemma B.1 gives all members and the zero
  of 1 + Ψ_i; so the deviation of the string is at most the diameter of the component plus the distance of the zero from x.

The number of the strings that are not alone is bounded in `SixLoss`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter Metric Function
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Raw Trunc
open Har (Rect)
open XXZ.Step70.Angles

variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z} {len : ι → ℕ} {hgt : ι → ℕ → Z}
  {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)} {Ψ : ι → ℂ → ℂ} {𝕍 κ' : Type*} {θ : 𝕍 → Z} {Θ : Finset Z}
  {S : Strings len X n} {s : Fin S.m} {a₁ a₂ x y₁ δ η e R : ℝ} {G : Set X}

/-- The points p of the contours in a set K: F k is the pair of a translate v and a root j with the position p_k relative to the
height θ_v, or a type i ∈ T with 1 + Ψ_i(p_k) = 0; points at one place have different labels F k. -/
structure Listed (φ : ℝ → X) (ψ : ℝ → Z) (w : Fin n → Option (X × Z)) (θ : 𝕍 → Z) (T : Finset ι) (Ψ : ι → ℂ → ℂ) (K : Set ℂ)
    (p : κ' → ℂ) (F : κ' → (𝕍 × Fin n) ⊕ ι) : Prop where
  root : ∀ k, p k ∈ K → ∀ v j, F k = .inl (v, j) → w j = some (φ (p k).re, ψ (p k).im + θ v)
  zero : ∀ k, p k ∈ K → ∀ i, F k = .inr i → i ∈ T ∧ 1 + Ψ i (p k) = 0
  inj : ∀ k k', p k ∈ K → F k = F k' → p k = p k' → k = k'

/-- Nothing but the string s and its phase zero occurs within R of its centre x (13c_distinct.tex:245-259): no point of the set A
of the dilated discs (`off`), only members of s (`free`), and only one zero of the functions 1 + Ψ_i, i ∈ T, which belongs to the
type of s and lies within e of x (`zero`, `one`). -/
structure Alone (φ : ℝ → X) (w : Fin n → Option (X × Z)) (T : Finset ι) (Ψ : ι → ℂ → ℂ) (A : Set ℂ) (S : Strings len X n)
    (s : Fin S.m) (x R e : ℝ) : Prop where
  off : ∀ z ∈ A, R < dist z (x:ℂ)
  free : ∀ j q, w j = some q → dist q.1 (φ x) ≤ R → ∃ k, S.a s k = j
  zero : ∀ i ∈ T, ∀ z, dist z (x:ℂ) ≤ R → 1 + Ψ i z = 0 → i = S.t s ∧ dist z (x:ℂ) ≤ e
  one : ∀ z z', dist z (x:ℂ) ≤ R → dist z' (x:ℂ) ≤ R → 1 + Ψ (S.t s) z = 0 → 1 + Ψ (S.t s) z' = 0 → z = z'

theorem re_le (z : ℂ) (x : ℝ) : |z.re - x| ≤ dist z (x:ℂ) := by
  rw [Complex.dist_eq]
  simpa using Complex.abs_re_le_norm (z - x)

theorem im_le (z : ℂ) (x : ℝ) : |z.im| ≤ dist z (x:ℂ) := by
  rw [Complex.dist_eq]
  simpa using Complex.abs_im_le_norm (z - x)

theorem le_re_im (z : ℂ) (x : ℝ) : dist z (x:ℂ) ≤ |z.re - x| + |z.im| := by
  rw [Complex.dist_eq]
  simpa using Complex.norm_le_abs_re_add_abs_im (z - x)

/-- The members of a string in the coordinates of its centre x: φ is onto with lifts at the same distance. -/
theorem members (hlift : ∀ (x : ℝ) (ξ : X), ∃ y, φ y = ξ ∧ |y - x| ≤ dist ξ (φ x))
    (hr : ∀ ζ : Z, ‖ζ‖ < y₁ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ) (hη : η < y₁) (hS : S.Near hgt G w η) (hx : φ x = S.c s)
    (k : Fin (len (S.t s))) :
    ∃ z : ℂ, w (S.a s k) = some (φ z.re, ψ z.im + hgt (S.t s) (k+1)) ∧ |z.re - x| ≤ η ∧ |z.im| ≤ η := by
  obtain ⟨q, h1, -, h2⟩ := hS.2 s k
  rw [Prod.dist_eq] at h2
  have h3 := (le_max_left _ _).trans h2
  have h4 := (le_max_right _ _).trans h2
  rw [dist_eq_norm] at h4
  obtain ⟨y, hy, hy'⟩ := hlift x q.1
  obtain ⟨v, hv, hv'⟩ := hr _ (h4.trans_lt hη)
  refine ⟨⟨y, v⟩, ?_, hy'.trans (hx ▸ h3), hv.trans h4⟩
  change _ = some (φ y, ψ v + hgt (S.t s) (k+1))
  rw [h1, hy, hv', sub_add_cancel]

section String
variable (hC : Coord φ ψ) (hφ : InjOn φ (Ioo a₁ a₂))
  (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ → ψ y + θ₁ = ψ y' + θ₂ → θ₁ = θ₂ ∧ y = y')
  (hΘ : ∀ k, 1 ≤ k → k ≤ len (S.t s) → hgt (S.t s) k ∈ Θ) (hδ : 0 < δ) (h1 : a₁ + 10*δ < x) (h2 : x + 10*δ < a₂)
  (hy : 10*δ ≤ y₁) (hηδ : 2*η ≤ δ) (he : e ≤ δ) {A : Set ℂ} (hA : Alone φ w T Ψ A S s x (10*δ) e)
  (hz : ∀ k : Fin (len (S.t s)), ∃ z : ℂ, w (S.a s k) = some (φ z.re, ψ z.im + hgt (S.t s) (k+1)) ∧ |z.re - x| ≤ η ∧ |z.im| ≤ η)

include hC hsep hΘ hδ hy hηδ hA hz in
/-- A root over a point at distance at most 10δ from x, relative to one of the heights in Θ, is a member of the string at its own
height. -/
theorem Alone.own {θ₁ : Z} (hθ : θ₁ ∈ Θ) {u : ℂ} (hu : dist u (x:ℂ) ≤ 10*δ) {j : Fin n}
    (hj : w j = some (φ u.re, ψ u.im + θ₁)) : ∃ k : Fin (len (S.t s)), S.a s k = j ∧ θ₁ = hgt (S.t s) (k+1) := by
  obtain ⟨k, rfl⟩ := hA.free j _ hj ((hC.distX _ _).trans ((re_le u x).trans hu))
  obtain ⟨z, g1, -, g3⟩ := hz k
  have g4 := Option.some_injective _ (hj.symm.trans g1)
  rw [Prod.mk.injEq] at g4
  exact ⟨k, rfl, (hsep _ hθ _ (hΘ _ (Nat.le_add_left _ _) k.2) _ _ (((im_le u x).trans hu).trans hy)
    (g3.trans (by linarith)) g4.2).1⟩

variable [Fintype κ'] {p : κ' → ℂ} {F : κ' → (𝕍 × Fin n) ⊕ ι} {L m₀ r₁ : ℝ} (D : Discs p L m₀ δ r₁)

include hC hφ hsep hΘ hδ h1 h2 hy hηδ he hz in
/-- **The component of a string that is alone** (13c_distinct.tex:236-243, 260-266): the component of the contours at a point z₀
near x lies within 4δ of x, meets no dilation, and contains at most |V| len i + 1 of the points p. -/
theorem Alone.component [Fintype 𝕍] (hΘ' : ∀ v, θ v ∈ Θ) {K : Set ℂ} (hK : closedBall (x:ℂ) (10*δ) ⊆ K)
    (hF : Listed φ ψ w θ T Ψ K p F)
    (hA : Alone φ w T Ψ D.dil S s x (10*δ) e) {z₀ : ℂ} (hz₀ : dist z₀ (x:ℂ) ≤ δ) (hE : z₀ ∈ D.E) :
    connectedComponentIn D.E z₀ ⊆ ball (x:ℂ) (4*δ) ∧ Disjoint (connectedComponentIn D.E z₀) D.dil ∧
      (D.inC z₀).card ≤ Fintype.card 𝕍 * len (S.t s) + 1 := by
  classical
  choose z g1 g2 g3 using hz
  -- the points within 10δ of x are the members of the string and its zero
  have hloc : ∀ k, dist (p k) (x:ℂ) ≤ 10*δ → dist (p k) (x:ℂ) ≤ δ ∧
      ((∃ v m, F k = .inl (v, S.a s m) ∧ p k = z m) ∨ F k = .inr (S.t s)) := by
    intro k hk
    rcases h : F k with ⟨v, j⟩ | i
    · have a1 := hF.root k (hK (mem_closedBall.2 hk)) v j h
      have a2 := (re_le (p k) x).trans hk
      obtain ⟨m, rfl⟩ := hA.free j _ a1 ((hC.distX _ _).trans a2)
      have a3 := Option.some_injective _ (a1.symm.trans (g1 m))
      rw [Prod.mk.injEq] at a3
      have a4 := abs_le.1 a2
      have a5 := abs_le.1 (g2 m)
      have a6 : p k = z m := Complex.ext (hφ ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ a3.1)
        (hsep _ (hΘ' v) _ (hΘ _ (Nat.le_add_left _ _) m.2) _ _ (((im_le (p k) x).trans hk).trans hy)
          ((g3 m).trans (by linarith)) a3.2).2
      refine ⟨?_, Or.inl ⟨v, m, rfl, a6⟩⟩
      rw [a6]
      linarith [le_re_im (z m) x, g2 m, g3 m]
    · obtain ⟨a1, a2⟩ := hF.zero k (hK (mem_closedBall.2 hk)) i h
      obtain ⟨rfl, a3⟩ := hA.zero i a1 _ hk a2
      exact ⟨a3.trans he, Or.inr rfl⟩
  have hcard : (Finset.univ.filter fun k => dist (p k) (x:ℂ) ≤ 10*δ).card ≤ Fintype.card 𝕍 * len (S.t s) + 1 := by
    set B : Finset ((𝕍 × Fin n) ⊕ ι) := ((Finset.univ : Finset 𝕍) ×ˢ Finset.univ.image (S.a s)).disjSum {S.t s} with hB
    have b1 : B.card ≤ Fintype.card 𝕍 * len (S.t s) + 1 := by
      rw [hB, Finset.card_disjSum, Finset.card_product, Finset.card_singleton, Finset.card_univ]
      have := Finset.card_image_le (s := (Finset.univ : Finset (Fin (len (S.t s))))) (f := S.a s)
      rw [Finset.card_univ, Fintype.card_fin] at this
      gcongr
    refine le_trans (Finset.card_le_card_of_injOn F (fun k hk => ?_) fun k hk k' hk' e' => ?_) b1
    · rcases (hloc k (Finset.mem_filter.1 hk).2).2 with ⟨v, m, h, -⟩ | h
      · rw [h]
        exact Finset.mem_coe.2 (Finset.inl_mem_disjSum.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
          Finset.mem_image_of_mem _ (Finset.mem_univ m)⟩))
      · rw [h]
        exact Finset.mem_coe.2 (Finset.inr_mem_disjSum.2 (Finset.mem_singleton_self _))
    · have c1 := (Finset.mem_filter.1 hk).2
      have c2 := (Finset.mem_filter.1 hk').2
      refine hF.inj k k' (hK (mem_closedBall.2 c1)) e' ?_
      rcases (hloc k c1).2 with ⟨v, m, h, h3⟩ | h <;> rcases (hloc k' c2).2 with ⟨v', m', h', h3'⟩ | h'
      · rw [h, h', Sum.inl.injEq, Prod.mk.injEq] at e'
        have c3 : (⟨s, m⟩ : Σ s, Fin (len (S.t s))) = ⟨s, m'⟩ := S.inj e'.2
        have c4 : m = m' := by simpa using c3
        rw [h3, h3', c4]
      · rw [h, h'] at e'; exact absurd e' (by simp)
      · rw [h, h'] at e'; exact absurd e' (by simp)
      · exact hA.one _ _ c1 c2 (hF.zero k (hK (mem_closedBall.2 c1)) _ h).2 (hF.zero k' (hK (mem_closedBall.2 c2)) _ h').2
  -- the discs near x lie within 3δ of x, all others are farther than 7δ
  have hE' : D.E ⊆ ball (x:ℂ) (4*δ) ∪ {z | 4*δ < dist z (x:ℂ)} := by
    rintro u (hu | hu)
    · right
      obtain ⟨b, hb, hu⟩ := mem_iUnion₂.1 hu
      change 4*δ < dist u (x:ℂ)
      by_contra h
      have b1 := (D.R_mem b hb).2
      have b2 : dist b.1 (x:ℂ) ≤ 7*δ + 5*b.2 := by
        have := dist_triangle b.1 u (x:ℂ)
        rw [dist_comm b.1 u] at this
        linarith [mem_closedBall.1 hu]
      have b3 : 0 < b.2 := hδ.trans_le (D.sel_heavy b hb).1
      obtain ⟨y, c1, c2⟩ := exists_dist_le_le (by positivity) (by positivity) b2
      have c3 := hA.off y (mem_iUnion₂.2 ⟨b, hb, mem_closedBall.2 (by rwa [dist_comm])⟩)
      linarith
    · obtain ⟨k, hu⟩ := mem_iUnion.1 hu
      have b1 := (D.ρ_mem k).2
      have b2 := mem_closedBall.1 hu
      by_cases h : dist (p k) (x:ℂ) ≤ 10*δ
      · left
        have := dist_triangle u (p k) (x:ℂ)
        exact mem_ball.2 (by linarith [(hloc k h).1])
      · right
        have := dist_triangle (p k) u (x:ℂ)
        rw [dist_comm (p k) u] at this
        change 4*δ < dist u (x:ℂ)
        linarith [not_le.1 h]
  have hsub : connectedComponentIn D.E z₀ ⊆ ball (x:ℂ) (4*δ) := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union isOpen_ball
      (isOpen_lt continuous_const (continuous_id.dist continuous_const)) (disjoint_left.2 fun u hu hu' => ?_)
      ((connectedComponentIn_subset _ _).trans hE') ⟨z₀, mem_connectedComponentIn hE, mem_ball.2 (by linarith)⟩
    exact lt_asymm (mem_ball.1 hu) hu'
  refine ⟨hsub, disjoint_left.2 fun u hu hu' => ?_, le_trans (Finset.card_le_card fun k hk => ?_) hcard⟩
  · linarith [hA.off u hu', mem_ball.1 (hsub hu)]
  · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by linarith [mem_ball.1 (hsub (Finset.mem_filter.1 hk).2)]⟩

include hC hsep hΘ hδ hy hηδ hA hz in
/-- **The deviation on the second scale** (13c_distinct.tex:260-268): let D' be a compact set within 4δ of x that contains the
point z₀ of the last member, let the conclusions `Loc` of Lemma B.1 hold for D', and let the zeros of 1 + Ψ_i in D' be simple.
Then all members of the string and its zero lie in D', and the distance of the members from their ideal positions is at most
diam D' + e. -/
theorem Alone.deviation {D' : Set ℂ} (hD : IsCompact D') (hsub : D' ⊆ ball (x:ℂ) (4*δ)) {m : ι → ℕ}
    (hL : Loc φ ψ len hgt T E w Ψ D' m) (hi : S.t s ∈ T) {z₀ : ℂ} (hz₀ : z₀ ∈ D') {j₀ : Fin n}
    (hj₀ : w j₀ = some (φ z₀.re, ψ z₀.im + hgt (S.t s) (len (S.t s))))
    (hE : ∀ θ₁ ∈ E (S.t s), θ₁ ∈ Θ ∧ ∀ k, 1 ≤ k → k ≤ len (S.t s) → θ₁ ≠ hgt (S.t s) k)
    (hinj : ∀ k k', 1 ≤ k → k ≤ len (S.t s) → 1 ≤ k' → k' ≤ len (S.t s) → hgt (S.t s) k = hgt (S.t s) k' → k = k')
    (hP : AnalyticOnNhd ℂ (fun z => 1 + Ψ (S.t s) z) D' ∧
      ∀ z ∈ D', 1 + Ψ (S.t s) z = 0 → analyticOrderAt (fun z => 1 + Ψ (S.t s) z) z = 1)
    (hx : φ x = S.c s) (k : Fin (len (S.t s))) :
    ∃ q, w (S.a s k) = some q ∧ dist q (S.c s, hgt (S.t s) (k+1)) ≤ diam D' + e := by
  have hu10 : ∀ u ∈ D', dist u (x:ℂ) ≤ 10*δ := fun u hu => by linarith [mem_ball.1 (hsub hu)]
  have own := fun {θ₁ : Z} (hθ : θ₁ ∈ Θ) {j : Fin n} (h : j ∈ rootsOver φ ψ w D' θ₁) =>
    let ⟨u, hu, hj⟩ := h
    Alone.own hC hsep hΘ hδ hy hηδ hA hz hθ (hu10 u hu) hj
  have a1 := hL.count _ hi
  have a2 : ∑ θ₁ ∈ E (S.t s), (rootsOver φ ψ w D' θ₁).ncard = 0 := Finset.sum_eq_zero fun θ₁ hθ => by
    rw [ncard_eq_zero]
    refine eq_empty_of_forall_notMem fun j hj => ?_
    obtain ⟨k', -, h⟩ := own (hE θ₁ hθ).1 hj
    exact (hE θ₁ hθ).2 _ (Nat.le_add_left _ _) k'.2 h
  have a3 : 0 < (rootsOver φ ψ w D' (hgt (S.t s) (len (S.t s)))).ncard := (ncard_pos).2 ⟨j₀, z₀, hz₀, hj₀⟩
  have a4 : 0 < m (S.t s) := by omega
  -- the zero of 1 + Ψ_i in D'
  obtain ⟨z', hz', hz0⟩ : ∃ z' ∈ D', 1 + Ψ (S.t s) z' = 0 := by
    have b1 := hL.le _ hi
    rw [(count_simple hD hP.1 hP.2).2] at b1
    have b2 : m (S.t s) ≤ {z ∈ D' | 1 + Ψ (S.t s) z = 0}.ncard := by exact_mod_cast b1
    obtain ⟨z', h⟩ := nonempty_of_ncard_ne_zero (a4.trans_le b2).ne'
    exact ⟨z', h.1, h.2⟩
  have a5 := (hA.zero _ hi z' (hu10 z' hz') hz0).2
  obtain ⟨g, -, hg⟩ := hL.alloc
  have a6 := hg ⟨⟨S.t s, hi⟩, ⟨0, a4⟩, k⟩
  obtain ⟨k', b1, b2⟩ := own (hΘ _ (Nat.le_add_left _ _) k.2) a6
  have b3 := hinj _ _ (Nat.le_add_left _ _) k.2 (Nat.le_add_left _ _) k'.2 b2
  have b4 : k = k' := Fin.ext (by omega)
  obtain ⟨u, hu, hj⟩ := a6
  refine ⟨_, by rw [b4, b1]; exact hj, ?_⟩
  have b5 : dist u (x:ℂ) ≤ diam D' + e :=
    (dist_triangle _ z' _).trans (add_le_add (dist_le_diam_of_mem hD.isBounded hu hz') a5)
  rw [← hx, Prod.dist_eq]
  refine max_le ((hC.distX _ _).trans ((re_le u x).trans b5)) ?_
  change dist (ψ u.im + hgt (S.t s) (k+1)) (hgt (S.t s) (k+1)) ≤ _
  rw [dist_eq_norm, add_sub_cancel_right]
  exact (hC.normZ _).trans ((im_le u x).trans b5)

end String

#print axioms Alone.component
#print axioms Alone.deviation
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
