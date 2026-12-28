import AnnalsGibbs.ClaudeTBATrunc2
import AnnalsGibbs.ClaudeTBATrunc3
import AnnalsGibbs.ClaudeTBAPlC
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
The choice of the points and of the radii for the common contours (13b_precision.tex:205-250, 312-325 and 335-350).

The points are all zeros of all required translates of Q, with multiplicity; there are at most (number of translates)·M of them, M
the number of the roots.  The radii of the discs are chosen in their intervals such that no two circles with different centres are
tangent and no three of them have a common point.  With b_L = h_L + log²(L+1), δ_L = e^{-2b_L}, m_L = √(L/b_L) and O(L) points the
number of the marked components is o(L), their total diameter is O(r₀ log²(1/r₀)) + o(1), and the diameters of the other
components, together with errors O(e^{-cL}), are at most e^{-h_L}.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim

/-! ### The boundary of a component -/

/-- The boundary of a component of a closed set in the plane lies in the boundary of the set. -/
theorem frontier_comp {E : Set ℂ} (hE : IsClosed E) (z : ℂ) : frontier (connectedComponentIn E z) ⊆ frontier E := fun w hw => by
  by_cases hz : z ∈ E
  · have hC : IsClosed (connectedComponentIn E z) := by
      refine isClosed_of_closure_subset ?_
      exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
        (subset_closure (mem_connectedComponentIn hz)) (closure_minimal (connectedComponentIn_subset _ _) hE)
    rw [hC.frontier_eq] at hw
    rw [hE.frontier_eq]
    refine ⟨connectedComponentIn_subset _ _ hw.1, fun h => hw.2 ?_⟩
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isOpen_interior w h
    refine mem_interior.2 ⟨ball w r, ?_, isOpen_ball, mem_ball_self hr⟩
    rw [connectedComponentIn_eq hw.1]
    exact (convex_ball w r).isPreconnected.subset_connectedComponentIn (mem_ball_self hr) (hb.trans interior_subset)
  · rw [connectedComponentIn_eq_empty hz, frontier_empty] at hw
    exact absurd hw (notMem_empty w)

/-! ### Generic radii -/

section Generic
variable {κ κ' : Type*} {c : κ → ℂ} {R : κ → ℝ} {T : Finset κ}

/-- No two circles with different centres are tangent, and no three circles with different centres have a common point. -/
def Gen (T : Finset κ) (c : κ → ℂ) (R : κ → ℝ) : Prop :=
  (∀ k ∈ T, ∀ l ∈ T, c k ≠ c l → dist (c k) (c l) ≠ R k + R l ∧ dist (c k) (c l) ≠ |R k - R l|) ∧
  ∀ k ∈ T, ∀ l ∈ T, ∀ m ∈ T, c k ≠ c l → c k ≠ c m → c l ≠ c m → ∀ x, dist x (c k) = R k → dist x (c l) = R l → dist x (c m) ≠ R m

theorem Gen.comap (h : Gen T c R) {f : κ' → κ} {T' : Finset κ'} (hf : ∀ k ∈ T', f k ∈ T) : Gen T' (c ∘ f) (R ∘ f) :=
  ⟨fun k hk l hl => h.1 _ (hf k hk) _ (hf l hl), fun k hk l hl m hm => h.2 _ (hf k hk) _ (hf l hl) _ (hf m hm)⟩

/-- Two circles with different centres have at most two common points. -/
theorem circles_finite {c₁ c₂ : ℂ} (h : c₁ ≠ c₂) (r₁ r₂ : ℝ) : {x : ℂ | dist x c₁ = r₁ ∧ dist x c₂ = r₂}.Finite := by
  by_cases h1 : {x : ℂ | dist x c₁ = r₁ ∧ dist x c₂ = r₂}.Subsingleton
  · exact h1.finite
  · obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Set.not_subsingleton_iff.1 h1
    refine (Set.toFinite {p₁, p₂}).subset fun x hx => ?_
    exact EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two Complex.finrank_real_complex h hne hp₁.1 hp₂.1 hx.1 hp₁.2
      hp₂.2 hx.2

/-- **Generic radii.**  Radii without tangencies and triple intersections can be chosen in any given infinite sets. -/
theorem generic_radii (c : κ → ℂ) {I : κ → Set ℝ} (hI : ∀ k, (I k).Infinite) (T : Finset κ) :
    ∃ R : κ → ℝ, (∀ k, R k ∈ I k) ∧ Gen T c R := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    choose R hR using fun k => (hI k).nonempty
    exact ⟨R, hR, by simp [Gen]⟩
  | insert a T ha ih =>
    obtain ⟨R, hR, h1, h2⟩ := ih
    -- the finitely many values that are excluded
    let B₁ : Set ℝ := ⋃ l ∈ T, {dist (c a) (c l) - R l, R l - dist (c a) (c l), R l + dist (c a) (c l)}
    let B₂ : Set ℝ := ⋃ l ∈ T, ⋃ m ∈ T, ⋃ _ : c l ≠ c m,
      (fun x => dist x (c a)) '' {x : ℂ | dist x (c l) = R l ∧ dist x (c m) = R m}
    have f1 : B₁.Finite := T.finite_toSet.biUnion fun l _ => Set.toFinite _
    have f2 : B₂.Finite := T.finite_toSet.biUnion fun l _ => T.finite_toSet.biUnion fun m _ =>
      Set.finite_iUnion fun h => (circles_finite h _ _).image _
    obtain ⟨ρ, hρ, hρB⟩ := ((hI a).sdiff (f1.union f2)).nonempty
    rw [mem_union, not_or] at hρB
    have g1 : ∀ l ∈ T, ρ ≠ dist (c a) (c l) - R l ∧ ρ ≠ R l - dist (c a) (c l) ∧ ρ ≠ R l + dist (c a) (c l) := fun l hl => by
      refine ⟨fun h => hρB.1 ?_, fun h => hρB.1 ?_, fun h => hρB.1 ?_⟩ <;> refine mem_iUnion₂.2 ⟨l, hl, ?_⟩ <;> simp [h]
    have g2 : ∀ l ∈ T, ∀ m ∈ T, c l ≠ c m → ∀ x, dist x (c l) = R l → dist x (c m) = R m → dist x (c a) ≠ ρ :=
      fun l hl m hm hne x hx hx' h =>
        hρB.2 (mem_iUnion₂.2 ⟨l, hl, mem_iUnion₂.2 ⟨m, hm, mem_iUnion.2 ⟨hne, x, ⟨hx, hx'⟩, h⟩⟩⟩)
    have ea : Function.update R a ρ a = ρ := Function.update_self ..
    have eT : ∀ k ∈ T, Function.update R a ρ k = R k := fun k hk =>
      Function.update_of_ne (by rintro rfl; exact ha hk) ..
    refine ⟨Function.update R a ρ, fun k => ?_, fun k hk l hl hne => ?_, fun k hk l hl m hm h3 h4 h5 x hx hx' hx'' => ?_⟩
    · by_cases h : k = a
      · subst h; rw [ea]; exact hρ
      · rw [Function.update_of_ne h]; exact hR k
    · rcases Finset.mem_insert.1 hk with hk' | hk' <;> rcases Finset.mem_insert.1 hl with hl' | hl'
      · exact absurd (by rw [hk', hl']) hne
      · obtain ⟨g3, g4, g5⟩ := g1 l hl'
        rw [hk', ea, eT l hl']
        refine ⟨fun h => g3 (by linarith), fun h => ?_⟩
        rcases abs_cases (ρ - R l) with ⟨h6, _⟩ | ⟨h6, _⟩
        · exact g5 (by linarith)
        · exact g4 (by linarith)
      · obtain ⟨g3, g4, g5⟩ := g1 k hk'
        rw [hl', ea, eT k hk', dist_comm]
        refine ⟨fun h => g3 (by linarith), fun h => ?_⟩
        rcases abs_cases (R k - ρ) with ⟨h6, _⟩ | ⟨h6, _⟩
        · exact g4 (by linarith)
        · exact g5 (by linarith)
      · rw [eT k hk', eT l hl']; exact h1 k hk' l hl' hne
    · rcases Finset.mem_insert.1 hk with hk' | hk' <;> rcases Finset.mem_insert.1 hl with hl' | hl' <;>
        rcases Finset.mem_insert.1 hm with hm' | hm'
      · exact h3 (by rw [hk', hl'])
      · exact h3 (by rw [hk', hl'])
      · exact h4 (by rw [hk', hm'])
      · rw [hk', ea] at hx; rw [eT l hl'] at hx'; rw [eT m hm'] at hx''
        exact g2 l hl' m hm' h5 x hx' hx'' hx
      · exact h5 (by rw [hl', hm'])
      · rw [hl', ea] at hx'; rw [eT k hk'] at hx; rw [eT m hm'] at hx''
        exact g2 k hk' m hm' h4 x hx hx'' hx'
      · rw [hm', ea] at hx''; rw [eT k hk'] at hx; rw [eT l hl'] at hx'
        exact g2 k hk' l hl' h3 x hx hx' hx''
      · rw [eT k hk'] at hx; rw [eT l hl'] at hx'; rw [eT m hm'] at hx''
        exact h2 k hk' l hl' m hm' h3 h4 h5 x hx hx' hx''

/-- Generic radii in [ε, 2ε) for the discs about finitely many points, equal for coincident points. -/
theorem generic_pts {ι : Type*} [Fintype ι] (p : ι → ℂ) {ε : ℝ} (hε : 0 < ε) : ∃ ρ : ι → ℝ, (∀ i, ρ i ∈ Ico ε (2 * ε)) ∧
    (∀ i j, p i = p j → ρ i = ρ j) ∧ ∀ T : Finset ι, Gen T p ρ := by
  classical
  obtain ⟨R, h1, h2⟩ := generic_radii (fun z : ℂ => z) (I := fun _ => Ico ε (2 * ε))
    (fun _ => Ico_infinite (by linarith)) (Finset.univ.image p)
  refine ⟨fun i => R (p i), fun i => h1 _, fun i j h => congrArg R h, fun T => ?_⟩
  exact h2.comap (f := p) fun i _ => Finset.mem_image_of_mem p (Finset.mem_univ i)

end Generic

namespace Discs
variable {ι : Type*} [Fintype ι] {p : ι → ℂ} {L m δ r₀ : ℝ}

/-- The radii of 13b_precision.tex:236-239: coincident points have discs with the same radius, no two of the circles with
different centres are tangent, and no three of them have a common point. -/
structure Generic (S : Discs p L m δ r₀) : Prop where
  merge : ∀ i j, p i = p j → S.ρ i = S.ρ j
  gen : Gen S.idx (cen p) S.rad

/-- **Discs with generic radii exist.** -/
theorem exists_generic (hL : 0 < L) (hm : 0 ≤ m) (hδ : 0 < δ) (p : ι → ℂ) (r₀ : ℝ) : ∃ S : Discs p L m δ r₀, S.Generic := by
  classical
  obtain ⟨S₀⟩ := Discs.nonempty hL hm hδ p r₀
  let c : (ℂ × ℝ) ⊕ ℂ → ℂ := Sum.elim Prod.fst fun z => z
  let I : (ℂ × ℝ) ⊕ ℂ → Set ℝ := Sum.elim (fun b => Ico (5 * b.2 + 2 * δ) (5 * b.2 + 3 * δ)) fun _ => Ico δ (2 * δ)
  have hI : ∀ k, (I k).Infinite := by
    rintro (b | z)
    · exact Ico_infinite (by linarith)
    · exact Ico_infinite (by linarith)
  obtain ⟨R, h1, h2⟩ := generic_radii c hI (S₀.sel.disjSum (Finset.univ.image p))
  let S : Discs p L m δ r₀ :=
    { S₀ with
      R := fun b => R (.inl b)
      R_mem := fun b _ => h1 (.inl b)
      ρ := fun i => R (.inr (p i))
      ρ_mem := fun i => h1 (.inr (p i)) }
  refine ⟨S, fun i j h => by change R (.inr (p i)) = R (.inr (p j)); rw [h], ?_⟩
  have h3 := h2.comap (f := Sum.map (fun b : ℂ × ℝ => b) p) (T' := S.idx) fun k hk => by
    rcases Finset.mem_disjSum.1 hk with ⟨b, hb, rfl⟩ | ⟨i, _, rfl⟩
    · exact Finset.inl_mem_disjSum.2 hb
    · exact Finset.inr_mem_disjSum.2 (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have e1 : c ∘ Sum.map (fun b : ℂ × ℝ => b) p = cen p := by funext k; rcases k with b | i <;> rfl
  have e2 : R ∘ Sum.map (fun b : ℂ × ℝ => b) p = S.rad := by funext k; rcases k with b | i <;> rfl
  rwa [e1, e2] at h3

/-- The boundary of each component of E lies in the boundary of E, where `on_frontier` holds. -/
theorem frontier_comp (S : Discs p L m δ r₀) (z : ℂ) : frontier (connectedComponentIn S.E z) ⊆ frontier S.E :=
  Trunc.frontier_comp S.isClosed_E z

end Discs

/-! ### The points -/

section Points
variable {ι ι' : Type*} [Fintype ι] [Fintype ι']

theorem mul_elim (p : ι → ℂ) (p' : ι' → ℂ) (u : ℂ) : mul (Sum.elim p p') u = mul p u + mul p' u := by
  classical
  unfold mul
  rw [← Finset.card_disjSum]
  congr 1
  ext k
  rcases k with i | i <;> simp

theorem mul_equiv (e : ι' ≃ ι) (p : ι → ℂ) (u : ℂ) : mul (p ∘ e) u = mul p u := by
  classical
  unfold mul
  refine Finset.card_bij (fun i _ => e i) (fun i hi => ?_) (fun i _ j _ h => e.injective h) fun k hk => ?_
  · simpa using hi
  · exact ⟨e.symm k, by simpa using hk, by simp⟩

/-- The order of a finite product of entire functions. -/
theorem order_prod {f : ι → ℂ → ℂ} (hf : ∀ i, Differentiable ℂ (f i)) (u : ℂ) (T : Finset ι) :
    analyticOrderAt (fun z => ∏ i ∈ T, f i z) u = ∑ i ∈ T, analyticOrderAt (f i) u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    have e : (fun z => ∏ i ∈ insert a T, f i z) = f a * fun z => ∏ i ∈ T, f i z := by
      funext z; rw [Finset.prod_insert ha]; rfl
    rw [e, analyticOrderAt_mul ((hf a).analyticAt u)
      ((Differentiable.fun_finsetProd fun i _ => hf i).analyticAt u), ih, Finset.sum_insert ha]

/-- An entire function with nonzero derivative at its zeros has order one or zero. -/
theorem order_simple {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ u, f u = 0 → deriv f u ≠ 0) (u : ℂ) [Decidable (f u = 0)] :
    analyticOrderAt f u = if f u = 0 then 1 else 0 := by
  split_ifs with h1
  · exact (hf.analyticAt u).analyticOrderAt_eq_one_of_zero_deriv_ne_zero h1 (h u h1)
  · exact (hf.analyticAt u).analyticOrderAt_eq_zero.2 h1

open Classical in
/-- **The points.**  Let Q be a product of M entire factors with simple zeros, each with at most one zero in every translate
W + σ, given by `loc`.  Then there are at most (number of translates)·M points, all of them zeros of translates of Q, whose
multiplicity at every u in W is the sum of the orders of the translates Q(·+σ) at u. -/
theorem exists_points {X : Type*} {m : ℕ} (r : Fin m → X) {φ : X → ℂ → ℂ} (V : Finset ℂ) (loc : X → ℂ → Option ℂ) {W : Set ℂ}
    (h1 : ∀ x, Differentiable ℂ (φ x)) (h2 : ∀ x u, φ x u = 0 → deriv (φ x) u ≠ 0)
    (h3 : ∀ x σ, ∀ u ∈ W, φ x (u + σ) = 0 → loc x σ = some u) (h4 : ∀ x σ u, loc x σ = some u → φ x (u + σ) = 0) :
    ∃ (k : ℕ) (p : Fin k → ℂ), k ≤ V.card * m ∧ (∀ i, ∃ σ ∈ V, ∏ j, φ (r j) (p i + σ) = 0) ∧
      ∀ u ∈ W, (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => ∏ j, φ (r j) (z + σ)) u := by
  let ι := {q : V × Fin m // (loc (r q.2) q.1).isSome}
  let p : ι → ℂ := fun q => (loc (r q.1.2) q.1.1).get q.2
  have hp : ∀ q : ι, loc (r q.1.2) q.1.1 = some (p q) := fun q => (Option.some_get q.2).symm
  have h5 : ∀ (x : X) (σ : ℂ), ∀ u ∈ W, analyticOrderAt (fun z => φ x (z + σ)) u = if loc x σ = some u then 1 else 0 :=
      fun x σ u hu => by
    have g1 : Differentiable ℂ fun z => φ x (z + σ) := (h1 x).comp (by fun_prop)
    rw [order_simple g1 (fun u hu => ?_) u]
    · by_cases h : φ x (u + σ) = 0
      · rw [ite_eq_left h, ite_eq_left (h3 x σ u hu h)]
      · rw [ite_eq_right h, ite_eq_right fun h' => h (h4 x σ u h')]
    · rw [deriv_comp_add_const]
      exact h2 x _ hu
  refine ⟨Fintype.card ι, p ∘ (Fintype.equivFin ι).symm, ?_, fun i => ?_, fun u hu => ?_⟩
  · refine (Fintype.card_subtype_le _).trans (le_of_eq ?_)
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  · set q := (Fintype.equivFin ι).symm i
    exact ⟨q.1.1, q.1.1.2, Finset.prod_eq_zero (Finset.mem_univ q.1.2) (h4 _ _ _ (hp q))⟩
  · rw [mul_equiv]
    have g1 : mul p u = (Finset.univ.filter fun q : V × Fin m => loc (r q.2) q.1 = some u).card := by
      unfold mul
      refine Finset.card_bij (fun q _ => q.1) (fun q hq => ?_) (fun q _ q' _ h => Subtype.ext h) fun q hq => ?_
      · rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, by rw [hp q, hq.2]⟩
      · rw [Finset.mem_filter] at hq
        have g2 : (loc (r q.2) q.1).isSome := by rw [hq.2]; rfl
        refine ⟨⟨q, g2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact Option.some_injective _ (by rw [← hp, hq.2])
    have g3 : ∀ σ : V, analyticOrderAt (fun z => ∏ j, φ (r j) (z + σ)) u =
        ∑ j, if loc (r j) σ = some u then (1 : ℕ∞) else 0 := fun σ => by
      rw [order_prod (f := fun j z => φ (r j) (z + σ)) (fun j => (h1 _).comp (by fun_prop)) u Finset.univ]
      exact Finset.sum_congr rfl fun j _ => h5 _ _ u hu
    rw [g1, Finset.card_filter, Fintype.sum_prod_type, ← Finset.sum_coe_sort V]
    push_cast
    exact Finset.sum_congr rfl fun σ _ => (g3 σ).symm

/-- The multiplicity of the points bounds the order of each translate. -/
theorem order_le {k : ℕ} {p : Fin k → ℂ} {V : Finset ℂ} {Q : ℂ → ℂ} {u : ℂ}
    (h : (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Q (z + σ)) u) {σ : ℂ} (hσ : σ ∈ V) :
    analyticOrderAt (fun z => Q (z + σ)) u ≤ mul p u := by
  rw [h]
  exact Finset.single_le_sum (f := fun σ => analyticOrderAt (fun z => Q (z + σ)) u) (fun _ _ => zero_le) hσ

/-- **The points at Δ = 1**: the zeros of the translates Q(·+σ), σ ∈ V, at most |V|·M of them for M roots. -/
theorem points_line {m : ℕ} (r : Fin m → OnePoint ℂ) (V : Finset ℂ) : ∃ (k : ℕ) (p : Fin k → ℂ), k ≤ V.card * m ∧
    (∀ i, ∃ σ ∈ V, Qline r (p i + σ) = 0) ∧ ∀ u, (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qline r (z + σ)) u := by
  let φ : OnePoint ℂ → ℂ → ℂ := fun q w => q.elim 1 fun w' => (w - w') / 2
  let loc : OnePoint ℂ → ℂ → Option ℂ := fun q σ => q.elim none fun w' => some (w' - σ)
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => (w - w') / 2) (1/2) w := fun w' w => ((hasDerivAt_id w).sub_const w').div_const 2
  have g1 : ∀ x, Differentiable ℂ (φ x) := fun x => by
    induction x using OnePoint.rec with
    | infty => exact differentiable_const _
    | coe w' => exact fun w => (hd w' w).differentiableAt
  have g2 : ∀ x u, φ x u = 0 → deriv (φ x) u ≠ 0 := fun x u hu => by
    induction x using OnePoint.rec with
    | infty => exact absurd hu one_ne_zero
    | coe w' =>
      change deriv (fun w => (w - w') / 2) u ≠ 0
      rw [(hd w' u).deriv]; norm_num
  have g3 : ∀ x σ, ∀ u ∈ (univ : Set ℂ), φ x (u + σ) = 0 → loc x σ = some u := fun x σ u _ hu => by
    induction x using OnePoint.rec with
    | infty => exact absurd hu one_ne_zero
    | coe w' =>
      have hu' : (u + σ - w') / 2 = 0 := hu
      have h1 : u + σ - w' = 0 := by simpa using hu'
      change some (w' - σ) = some u
      rw [show w' - σ = u by linear_combination -h1]
  have g4 : ∀ x σ u, loc x σ = some u → φ x (u + σ) = 0 := fun x σ u hu => by
    induction x using OnePoint.rec with
    | infty => exact absurd hu (by simp [loc])
    | coe w' =>
      have h1 : w' - σ = u := Option.some_injective _ hu
      change (u + σ - w') / 2 = 0
      rw [← h1]
      simp
  obtain ⟨k, p, h1, h2, h3⟩ := exists_points r V loc g1 g2 g3 g4
  exact ⟨k, p, h1, h2, fun u => h3 u (mem_univ u)⟩

/-- The representative of y modulo 2π in [a, a+2π) is y itself if y lies there. -/
theorem mod_eq {a y y' : ℝ} (hy : y ∈ Ico a (a + 2*π)) (h : ∃ n : ℤ, y' = y + n * (2*π)) : toIcoMod Real.two_pi_pos a y' = y := by
  obtain ⟨n, rfl⟩ := h
  rw [← zsmul_eq_mul, toIcoMod_add_zsmul]
  exact (toIcoMod_eq_self Real.two_pi_pos).2 hy

/-- **The points for Δ > 1**, φ(w) = sin(w/2): the zeros of the translates Q(·+σ), σ ∈ V, in a period window a ≤ Re u < a + 2π. -/
theorem points_circ {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (V : Finset ℂ) (a : ℝ) : ∃ (k : ℕ) (p : Fin k → ℂ), k ≤ V.card * m ∧
    (∀ i, ∃ σ ∈ V, Qcirc r (p i + σ) = 0) ∧ ∀ u : ℂ, u.re ∈ Ico a (a + 2*π) →
      (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qcirc r (z + σ)) u := by
  let loc : ℂ ⊕ Bool → ℂ → Option ℂ := fun q σ => q.elim
    (fun w' => some ((toIcoMod Real.two_pi_pos a (w' - σ).re : ℝ) + (w' - σ).im * Complex.I)) fun _ => none
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => Complex.sin ((w - w') / 2)) (Complex.cos ((w - w') / 2) * (1/2)) w := fun w' w =>
    (((hasDerivAt_id w).sub_const w').div_const 2).csin
  have g1 : ∀ x : ℂ ⊕ Bool, Differentiable ℂ fun w => facC w x := fun x => by
    rcases x with w' | b
    · exact fun w => (hd w' w).differentiableAt
    · change Differentiable ℂ fun w => Complex.exp (cond b 1 (-1) * (Complex.I * w / 2)); fun_prop
  have g2 : ∀ (x : ℂ ⊕ Bool) u, facC u x = 0 → deriv (fun w => facC w x) u ≠ 0 := fun x u hu => by
    rcases x with w' | b
    · change deriv (fun w => Complex.sin ((w - w') / 2)) u ≠ 0
      have h1 : Complex.sin ((u - w') / 2) = 0 := hu
      rw [(hd w' u).deriv]
      refine mul_ne_zero (fun h2 => ?_) (by norm_num)
      have h3 := Complex.sin_sq_add_cos_sq ((u - w') / 2)
      rw [h1, h2] at h3
      norm_num at h3
    · exact absurd hu (Complex.exp_ne_zero _)
  have g3 : ∀ (x : ℂ ⊕ Bool) σ, ∀ u ∈ {u : ℂ | u.re ∈ Ico a (a + 2*π)}, facC (u + σ) x = 0 → loc x σ = some u :=
      fun x σ u hu hu' => by
    rcases x with w' | b
    · have h1 : Complex.sin ((u + σ - w') / 2) = 0 := hu'
      obtain ⟨n, hn⟩ := Complex.sin_eq_zero_iff.1 h1
      have h2 : w' - σ = u + ((-n : ℤ) : ℝ) * (2 * π : ℝ) := by push_cast; linear_combination -2 * hn
      have h3 : (w' - σ).re = u.re + ((-n : ℤ) : ℝ) * (2 * π) := by
        rw [h2, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
      have h4 : (w' - σ).im = u.im := by
        rw [h2, ← Complex.ofReal_mul, Complex.add_im, Complex.ofReal_im, add_zero]
      change some _ = some u
      rw [mod_eq hu ⟨-n, h3⟩, h4, Complex.re_add_im]
    · exact absurd hu' (Complex.exp_ne_zero _)
  have g4 : ∀ (x : ℂ ⊕ Bool) σ u, loc x σ = some u → facC (u + σ) x = 0 := fun x σ u hu => by
    rcases x with w' | b
    · have h1 := (Option.some_injective _ hu).symm
      change Complex.sin ((u + σ - w') / 2) = 0
      refine Complex.sin_eq_zero_iff.2 ⟨-toIcoDiv Real.two_pi_pos a (w' - σ).re, ?_⟩
      have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a (w' - σ).re
      rw [zsmul_eq_mul] at h2
      have h3 : ((w' - σ).re : ℂ) = (toIcoMod Real.two_pi_pos a (w' - σ).re : ℝ) +
          (toIcoDiv Real.two_pi_pos a (w' - σ).re : ℂ) * (2 * π) := by
        rw [← h2]; push_cast; rw [h2]
      have h4 := Complex.re_add_im (w' - σ)
      rw [h1]
      push_cast
      linear_combination (1/2 : ℂ) * h4 - (1/2 : ℂ) * h3
    · exact absurd hu (by simp [loc])
  exact exists_points (φ := fun x w => facC w x) r V loc g1 g2 g3 g4

/-- **The points for Δ < 1**, φ(w) = sinh(w/2): the zeros of the translates Q(·+σ), σ ∈ V, in a period window
a ≤ Im u < a + 2π. -/
theorem points_plane {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (V : Finset ℂ) (a : ℝ) : ∃ (k : ℕ) (p : Fin k → ℂ), k ≤ V.card * m ∧
    (∀ i, ∃ σ ∈ V, Qplane r (p i + σ) = 0) ∧ ∀ u : ℂ, u.im ∈ Ico a (a + 2*π) →
      (mul p u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qplane r (z + σ)) u := by
  let loc : ℂ ⊕ Bool → ℂ → Option ℂ := fun q σ => q.elim
    (fun w' => some ((w' - σ).re + (toIcoMod Real.two_pi_pos a (w' - σ).im : ℝ) * Complex.I)) fun _ => none
  have hd : ∀ w' w : ℂ, HasDerivAt (fun w => Complex.sinh ((w - w') / 2)) (Complex.cosh ((w - w') / 2) * (1/2)) w := fun w' w =>
    (((hasDerivAt_id w).sub_const w').div_const 2).csinh
  have h0 : ∀ z : ℂ, Complex.sinh (z / 2) = 0 ↔ ∃ n : ℤ, z = n * (2 * π) * Complex.I := fun z => by
    have e : Complex.sinh (z / 2) = 0 ↔ Complex.sin (z / 2 * Complex.I) = 0 := by
      rw [Complex.sin_mul_I, _root_.mul_eq_zero, or_iff_left Complex.I_ne_zero]
    rw [e, Complex.sin_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨-n, ?_⟩
      push_cast
      linear_combination (-2 * Complex.I) * hn + z * Complex.I_sq
    · rintro ⟨n, rfl⟩
      refine ⟨-n, ?_⟩
      push_cast
      linear_combination (n * π : ℂ) * Complex.I_sq
  have g1 : ∀ x : ℂ ⊕ Bool, Differentiable ℂ fun w => facP w x := fun x => by
    rcases x with w' | b
    · exact fun w => (hd w' w).differentiableAt
    · change Differentiable ℂ fun w => Complex.exp (cond b (-1) 1 * (w / 2)); fun_prop
  have g2 : ∀ (x : ℂ ⊕ Bool) u, facP u x = 0 → deriv (fun w => facP w x) u ≠ 0 := fun x u hu => by
    rcases x with w' | b
    · change deriv (fun w => Complex.sinh ((w - w') / 2)) u ≠ 0
      have h1 : Complex.sinh ((u - w') / 2) = 0 := hu
      rw [(hd w' u).deriv]
      refine mul_ne_zero (fun h2 => ?_) (by norm_num)
      have h3 := Complex.cosh_sq_sub_sinh_sq ((u - w') / 2)
      rw [h1, h2] at h3
      norm_num at h3
    · exact absurd hu (Complex.exp_ne_zero _)
  have g3 : ∀ (x : ℂ ⊕ Bool) σ, ∀ u ∈ {u : ℂ | u.im ∈ Ico a (a + 2*π)}, facP (u + σ) x = 0 → loc x σ = some u :=
      fun x σ u hu hu' => by
    rcases x with w' | b
    · obtain ⟨n, hn⟩ := (h0 (u + σ - w')).1 hu'
      have h2 : w' - σ = u + (((-n : ℤ) : ℝ) * (2 * π) : ℝ) * Complex.I := by push_cast; linear_combination -hn
      have h3 : (w' - σ).im = u.im + ((-n : ℤ) : ℝ) * (2 * π) := by
        rw [h2, Complex.add_im, Complex.im_ofReal_mul, Complex.I_im, mul_one]
      have h4 : (w' - σ).re = u.re := by
        rw [h2, Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
      change some _ = some u
      rw [mod_eq hu ⟨-n, h3⟩, h4, Complex.re_add_im]
    · exact absurd hu' (Complex.exp_ne_zero _)
  have g4 : ∀ (x : ℂ ⊕ Bool) σ u, loc x σ = some u → facP (u + σ) x = 0 := fun x σ u hu => by
    rcases x with w' | b
    · have h1 := (Option.some_injective _ hu).symm
      change Complex.sinh ((u + σ - w') / 2) = 0
      refine (h0 _).2 ⟨-toIcoDiv Real.two_pi_pos a (w' - σ).im, ?_⟩
      have h2 := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos a (w' - σ).im
      rw [zsmul_eq_mul] at h2
      have h3 : ((w' - σ).im : ℂ) = (toIcoMod Real.two_pi_pos a (w' - σ).im : ℝ) +
          (toIcoDiv Real.two_pi_pos a (w' - σ).im : ℂ) * (2 * π) := by
        rw [← h2]; push_cast; rw [h2]
      have h4 := Complex.re_add_im (w' - σ)
      rw [h1]
      push_cast
      linear_combination h4 - Complex.I * h3
    · exact absurd hu (by simp [loc])
  exact exists_points (φ := fun x w => facP w x) r V loc g1 g2 g3 g4

end Points

/-! ### The scales -/

/-- The estimates of `discs_asymp` at one length. -/
theorem discs_bound {ι : Type*} [Fintype ι] {p : ι → ℂ} {L b δ r₀ C₀ ε C D : ℝ} (hN : (Fintype.card ι : ℝ) ≤ C₀ * L) (hL : 0 < L)
    (hb : 0 < b) (d0 : 0 < δ) (d1 : δ ≤ r₀) (hr : r₀ < Real.exp (-2)) (h1 : C₀ * √(b / L) ≤ ε) (h2 : 4 * C₀ * (L * δ) < ε)
    (h3 : 4 * C₀ * (L * δ) + C ≤ D) (S : Discs p L (√(L / b)) δ r₀) :
    (S.sel.card : ℝ) ≤ ε * L ∧ (S.marked.card : ℝ) ≤ ε * L ∧
      ∑ D ∈ S.marked, diam D ≤ 16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε ∧
      (∀ x₀, (∃ x ∈ Ioo x₀ (x₀ + (16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε)), ∀ z ∈ S.E, z.re ≠ x) ∧
        ∃ y ∈ Ioo x₀ (x₀ + (16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε)), ∀ z ∈ S.E, z.im ≠ y) ∧
      ∀ z, Disjoint (connectedComponentIn S.E z) S.dil → diam (connectedComponentIn S.E z) + C ≤ D := by
  have l0 : 0 ≤ r₀ * Real.log (1 / r₀) ^ 2 := mul_nonneg (d0.le.trans d1) (sq_nonneg _)
  have m1 : √(L / b) * √(b / L) = 1 := by
    rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, mul_comm, div_self (by positivity), Real.sqrt_one]
  have key : ∀ s : ℝ, s * √(L / b) ≤ Fintype.card ι → s ≤ ε * L := fun s hs => by
    calc s = s * √(L / b) * √(b / L) := by rw [mul_assoc, m1, mul_one]
      _ ≤ C₀ * L * √(b / L) := mul_le_mul_of_nonneg_right (hs.trans hN) (Real.sqrt_nonneg _)
      _ = C₀ * √(b / L) * L := by ring
      _ ≤ ε * L := mul_le_mul_of_nonneg_right h1 hL.le
  obtain ⟨s1, s2, -⟩ := S.marked_le hL (Real.sqrt_nonneg _) d0 d1 hr
  have t1 : (Fintype.card ι : ℝ) / L ≤ C₀ := by rwa [div_le_iff₀ hL]
  have t2 : 4 * (Fintype.card ι : ℝ) * δ ≤ 4 * C₀ * (L * δ) := by
    calc 4 * (Fintype.card ι : ℝ) * δ ≤ 4 * (C₀ * L) * δ := by gcongr
      _ = _ := by ring
  have t4 : 16 * (Fintype.card ι / L) * (r₀ * Real.log (1 / r₀) ^ 2) + 4 * Fintype.card ι * δ <
      16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε := by
    refine add_lt_add_of_le_of_lt ?_ (t2.trans_lt h2)
    gcongr
  refine ⟨key _ (S.card_le hL.le), key _ s1, s2.trans t4.le,
    fun x₀ => S.exists_line hL (Real.sqrt_nonneg _) d0 d1 hr t4 x₀, fun z hz => ?_⟩
  have h4 := (S.comp_small d0 hz).2.2
  linarith

section Scales
variable {Λ : Type*} {F : Filter Λ} {n : Λ → ℕ} {h : Λ → ℝ}

/-- b_L = h_L + log²(L+1), 13b_precision.tex:229. -/
def bL (h : ℝ) (L : ℕ) : ℝ := h + Real.log (L + 1) ^ 2

variable (hn : Tendsto n F atTop) (hh : Tendsto h F atTop) (hh' : Tendsto (fun a => h a / n a) F (𝓝 0))
include hn hh hh'

/-- b_L → ∞ and b_L/L → 0 if h_L → ∞ and h_L/L → 0. -/
theorem bL_scales : Tendsto (fun a => bL (h a) (n a)) F atTop ∧ Tendsto (fun a => bL (h a) (n a) / n a) F (𝓝 0) := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  refine ⟨tendsto_atTop_mono (fun a => le_add_of_nonneg_right (sq_nonneg _)) hh, ?_⟩
  have h1 : Tendsto (fun a => Real.log ((n a : ℝ) + 1) ^ 2 / ((n a : ℝ) + 1)) F (𝓝 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 2)).tendsto_div_nhds_zero.comp (tendsto_atTop_add_const_right _ 1 hn')
  have h2 : Tendsto (fun a => Real.log ((n a : ℝ) + 1) ^ 2 / n a) F (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun a => by positivity) ?_ (by simpa using h1.const_mul 2)
    filter_upwards [hn'.eventually_ge_atTop 1] with a ha
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [sq_nonneg (Real.log ((n a : ℝ) + 1))]
  simpa [bL, add_div] using hh'.add h2

/-- L δ_L = L e^{-2b_L} is at most e^{-2h_L} for large L. -/
theorem n_delta : ∀ᶠ a in F, (n a : ℝ) * Real.exp (-2 * bL (h a) (n a)) ≤ Real.exp (-2 * h a) := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 := (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 hn')).eventually_ge_atTop 1
  filter_upwards [h1] with a ha
  have ha' : 1 ≤ Real.log ((n a : ℝ) + 1) := ha
  have h0 : (0:ℝ) < (n a : ℝ) + 1 := by positivity
  calc (n a : ℝ) * Real.exp (-2 * bL (h a) (n a))
      ≤ ((n a : ℝ) + 1) * Real.exp (-2 * bL (h a) (n a)) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = Real.exp (Real.log ((n a : ℝ) + 1) + -2 * bL (h a) (n a)) := by rw [Real.exp_add, Real.exp_log h0]
    _ ≤ Real.exp (-2 * h a) := Real.exp_le_exp.2 (by unfold bL; nlinarith)

/-- C'Lδ_L + C e^{-cL} ≤ e^{-h_L} for large L (13b_precision.tex:324). -/
theorem dev_le {c : ℝ} (hc : 0 < c) (C C' : ℝ) :
    ∀ᶠ a in F, C' * (n a * Real.exp (-2 * bL (h a) (n a))) + C * Real.exp (-(c * n a)) ≤ Real.exp (-h a) := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h1 : Tendsto (fun a => |C'| * Real.exp (-h a)) F (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)).const_mul |C'|
  have h2 : Tendsto (fun a => |C| * Real.exp (-(c / 2 * n a))) F (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn'.const_mul_atTop (half_pos hc)))).const_mul |C|
  filter_upwards [n_delta hn hh hh', h1.eventually_le_const (show (0:ℝ) < 1/2 by norm_num),
    h2.eventually_le_const (show (0:ℝ) < 1/2 by norm_num), hh'.eventually_le_const (half_pos hc),
    hn'.eventually_gt_atTop 0] with a a1 a2 a3 a4 a5
  rw [div_le_iff₀ a5] at a4
  have b1 : C' * (n a * Real.exp (-2 * bL (h a) (n a))) ≤ 1/2 * Real.exp (-h a) := by
    calc _ ≤ |C'| * Real.exp (-2 * h a) := by
          refine (mul_le_mul_of_nonneg_right (le_abs_self C') (by positivity)).trans ?_
          exact mul_le_mul_of_nonneg_left a1 (abs_nonneg _)
      _ = |C'| * Real.exp (-h a) * Real.exp (-h a) := by rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right a2 (Real.exp_pos _).le
  have b2 : C * Real.exp (-(c * n a)) ≤ 1/2 * Real.exp (-h a) := by
    calc _ ≤ |C| * Real.exp (-(c / 2 * n a) + -h a) := by
          refine (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le).trans ?_
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg _)
      _ = |C| * Real.exp (-(c / 2 * n a)) * Real.exp (-h a) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right a3 (Real.exp_pos _).le
  linarith

/-- e^{-cL} = o(δ_L) (13b_precision.tex:276 and 346). -/
theorem exp_div_delta {c : ℝ} (hc : 0 < c) :
    Tendsto (fun a => Real.exp (-(c * n a)) / Real.exp (-2 * bL (h a) (n a))) F (𝓝 0) := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  have h2 : Tendsto (fun a => Real.exp (-(c / 2 * n a))) F (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hn'.const_mul_atTop (half_pos hc)))
  refine squeeze_zero' (.of_forall fun a => by positivity) ?_ h2
  filter_upwards [(bL_scales hn hh hh').2.eventually_le_const (show (0:ℝ) < c / 4 by linarith), hn'.eventually_gt_atTop 0]
    with a a1 a2
  rw [div_le_iff₀ a2] at a1
  rw [← Real.exp_sub]
  exact Real.exp_le_exp.2 (by linarith)

variable {ι : Λ → Type*} [∀ a, Fintype (ι a)] {p : ∀ a, ι a → ℂ} {C₀ : ℝ}
  (hN : ∀ᶠ a in F, (Fintype.card (ι a) : ℝ) ≤ C₀ * n a) {r₀ : ℝ}
include hN

/-- **The components for O(L) points** (13b_precision.tex:233-241 and 312-325).  Let the number of the points be at most C₀L.  For
fixed r₀ < e^{-2} and all large L: the number of the selected discs and that of the marked components are at most εL; the total
diameter of the marked components is at most 16 C₀ r₀ log²(1/r₀) + ε; every interval of this length contains the real part of a
vertical line and the height of a horizontal line that avoid all discs; the diameter of each other component plus Ce^{-cL} is at
most e^{-h_L}. -/
theorem discs_asymp (h0 : 0 < r₀) (hr : r₀ < Real.exp (-2)) {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (C : ℝ) :
    ∀ᶠ a in F, ∀ S : Discs (p a) (n a) (√(n a / bL (h a) (n a))) (Real.exp (-2 * bL (h a) (n a))) r₀,
      (S.sel.card : ℝ) ≤ ε * n a ∧ (S.marked.card : ℝ) ≤ ε * n a ∧
      ∑ D ∈ S.marked, diam D ≤ 16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε ∧
      (∀ x₀, (∃ x ∈ Ioo x₀ (x₀ + (16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε)), ∀ z ∈ S.E, z.re ≠ x) ∧
        ∃ y ∈ Ioo x₀ (x₀ + (16 * C₀ * (r₀ * Real.log (1 / r₀) ^ 2) + ε)), ∀ z ∈ S.E, z.im ≠ y) ∧
      ∀ z, Disjoint (connectedComponentIn S.E z) S.dil →
        diam (connectedComponentIn S.E z) + C * Real.exp (-(c * n a)) ≤ Real.exp (-h a) := by
  have hn' : Tendsto (fun a => (n a : ℝ)) F atTop := tendsto_natCast_atTop_atTop.comp hn
  obtain ⟨g1, g2⟩ := bL_scales hn hh hh'
  have g3 : Tendsto (fun a => C₀ * √(bL (h a) (n a) / n a)) F (𝓝 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp g2).const_mul C₀
  have g4 : Tendsto (fun a => 4 * |C₀| * Real.exp (-h a)) F (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)).const_mul (4 * |C₀|)
  filter_upwards [hN, g1.eventually_gt_atTop 0, g1.eventually_ge_atTop (-Real.log r₀ / 2), hn'.eventually_gt_atTop 0,
    g3.eventually_le_const hε, g4.eventually_lt_const hε, n_delta hn hh hh', dev_le hn hh hh' hc C (4 * C₀),
    hh.eventually_ge_atTop 0] with a a1 a2 a3 a4 a5 a6 a7 a8 a9
  have d1 : Real.exp (-2 * bL (h a) (n a)) ≤ r₀ := by
    rw [← Real.exp_log h0]
    exact Real.exp_le_exp.2 (by linarith)
  have t3 : 4 * C₀ * (n a * Real.exp (-2 * bL (h a) (n a))) < ε := by
    refine lt_of_le_of_lt ?_ a6
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_abs_self C₀) (by norm_num)) (by positivity)).trans ?_
    exact mul_le_mul_of_nonneg_left (a7.trans (Real.exp_le_exp.2 (by linarith))) (by positivity)
  exact fun S => discs_bound a1 a4 a2 (Real.exp_pos _) d1 hr a5 t3 a8 S

omit hN in
/-- **The components at the second scale** (13b_precision.tex:335-350).  In an unmarked component with at most s of the points
shrink the discs to radii in [e^{-c₂L}, 2e^{-c₂L}).  For large L the new discs lie in the old component, and their components have
diameters at most 4s e^{-c₂L}. -/
theorem second_asymp (s : ℕ) {c₂ : ℝ} (hc₂ : 0 < c₂) (r₀ : ℝ) :
    ∀ᶠ a in F, ∀ (S : Discs (p a) (n a) (√(n a / bL (h a) (n a))) (Real.exp (-2 * bL (h a) (n a))) r₀) (z₀ : ℂ),
      Disjoint (connectedComponentIn S.E z₀) S.dil → (S.inC z₀).card ≤ s →
      ∀ ρ' : ι a → ℝ, (∀ i, ρ' i ∈ Ico (Real.exp (-(c₂ * n a))) (2 * Real.exp (-(c₂ * n a)))) →
        S.small z₀ ρ' ⊆ connectedComponentIn S.E z₀ ∧
        frontier (S.small z₀ ρ') ⊆ connectedComponentIn S.E z₀ \ interior (S.small z₀ ρ') ∧
        ∀ z, diam (connectedComponentIn (S.small z₀ ρ') z) ≤ 4 * s * Real.exp (-(c₂ * n a)) := by
  filter_upwards [(exp_div_delta hn hh hh' hc₂).eventually_le_const (show (0:ℝ) < 1/2 by norm_num)] with a a1 S z₀ hz hs ρ' hρ'
  rw [div_le_iff₀ (Real.exp_pos _)] at a1
  obtain ⟨h1, h2, -, h3⟩ := S.second (Real.exp_pos _) hz (Real.exp_pos _) (by linarith) hρ'
  refine ⟨h1, h2, fun z => (h3 z).trans ?_⟩
  have h4 : ((S.inC z₀).card : ℝ) ≤ s := by exact_mod_cast hs
  gcongr

end Scales

#print axioms generic_radii
#print axioms Discs.exists_generic
#print axioms points_line
#print axioms points_circ
#print axioms points_plane
#print axioms discs_asymp
#print axioms second_asymp

end XXZ.AnnalsGibbs.TBA.Trunc
end
