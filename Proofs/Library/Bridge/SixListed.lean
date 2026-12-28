import Bridge.SixGiven

/-!
The points of the common contours and their origin, 13b_precision.tex:210-219 and 13c_distinct.tex:240-243.

The points p₀ are the zeros of the translates Q(·+σ), σ ∈ V, of the Baxter polynomial, and the points p' are the zeros of the
functions 1 + Ψ_i, i ∈ T; both lists contain a zero as often as the sum of its orders in these functions.

* `mul_line`, `mul_circ`, `mul_plane`: the multiplicity of u among the points p₀ is the number of the pairs (σ,j) for which the
  root j has the position of u + σ;
* `exists_listed`: in a set K where the zeros of the functions 1 + Ψ_i are simple, every point is given the label (σ,j) of a
  translate and a root, or the label i of a function, such that points at one place have different labels (`Listed`).
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Asg Trunc Lim

/-! ### The zeros of the translates -/

section Mul
variable {n k : ℕ} {V : Finset ℂ} {p₀ : Fin k → ℂ} {u : ℂ}

/-- If Q(·+σ) is a product of entire functions with simple zeros, the sum over σ of its orders at u is the number of the factors
that vanish at u. -/
theorem mul_card {g : ℂ → Fin n → ℂ → ℂ} (h1 : ∀ σ j, Differentiable ℂ (g σ j) ∧ ∀ u, g σ j u = 0 → deriv (g σ j) u ≠ 0)
    (h : (mul p₀ u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => ∏ j, g σ j z) u) :
    mul p₀ u = {x : V × Fin n | g x.1 x.2 u = 0}.ncard := by
  classical
  have h2 : ∀ σ, analyticOrderAt (fun z => ∏ j, g σ j z) u = ∑ j, if g σ j u = 0 then (1:ℕ∞) else 0 := fun σ => by
    rw [order_prod (fun j => (h1 σ j).1) u Finset.univ]
    exact Finset.sum_congr rfl fun j _ => order_simple (h1 σ j).1 (h1 σ j).2 u
  have h3 : {x : V × Fin n | g x.1 x.2 u = 0}.ncard = (Finset.univ.filter fun x : V × Fin n => g x.1 x.2 u = 0).card := by
    rw [← ncard_coe_finset]; congr 1; ext x; simp
  rw [Finset.sum_congr rfl fun σ _ => h2 σ, ← Finset.sum_coe_sort V] at h
  rw [h3, Finset.card_filter, Fintype.sum_prod_type]
  exact_mod_cast h

variable (hV : ∀ σ ∈ V, σ.re = 0)
include hV

/-- **The zeros of the translates and the roots**, Δ = 1. -/
theorem mul_line {r : Fin n → OnePoint ℂ} (h : (mul p₀ u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qline r (z + σ)) u) :
    mul p₀ u = {x : V × Fin n | posR (r x.2) = some (u.re, u.im + (x.1:ℂ).im)}.ncard := by
  rw [mul_card (g := fun σ j z => (r j).elim (1:ℂ) fun w' => (z + σ - w') / 2) (fun σ j => line_simple σ (r j)) h]
  congr 1; ext x; exact line_zero (hV _ x.1.2) _ _

/-- The same for Δ > 1. -/
theorem mul_circ {r : Fin n → ℂ ⊕ Bool} (h : (mul p₀ u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qcirc r (z + σ)) u) :
    mul p₀ u = {x : V × Fin n | posC (r x.2) = some (((u.re : ℝ) : Circ), u.im + (x.1:ℂ).im)}.ncard := by
  rw [mul_card (g := fun σ j z => facC (z + σ) (r j)) (fun σ j => circ_simple σ (r j)) h]
  congr 1; ext x; exact circ_zero (hV _ x.1.2) _ _

/-- The same for 0 ≤ Δ < 1. -/
theorem mul_plane {r : Fin n → ℂ ⊕ Bool} (h : (mul p₀ u : ℕ∞) = ∑ σ ∈ V, analyticOrderAt (fun z => Qplane r (z + σ)) u) :
    mul p₀ u = {x : V × Fin n | posP (r x.2) = some (u.re, ((u.im : ℝ) : Circ) + (((x.1:ℂ).im : ℝ) : Circ))}.ncard := by
  rw [mul_card (g := fun σ j z => facP (z + σ) (r j)) (fun σ j => plane_simple σ (r j)) h]
  congr 1; ext x
  change facP (u + x.1) (r x.2) = 0 ↔ posP (r x.2) = _
  rw [plane_zero (hV _ x.1.2), AddCircle.coe_add]
end Mul

/-! ### The labels -/

/-- If every point u of K occurs among the points p at most as often as there are labels in B_u, the points in K can be given
labels in B_u, different for points at one place. -/
theorem exists_label {κ β : Type*} [Fintype κ] [Nonempty β] {p : κ → ℂ} {K : Set ℂ} {B : ℂ → Set β}
    (h : ∀ u ∈ K, (mul p u : ℕ∞) ≤ (B u).encard) :
    ∃ f : κ → β, (∀ i, p i ∈ K → f i ∈ B (p i)) ∧ ∀ i j, p i ∈ K → f i = f j → p i = p j → i = j := by
  classical
  have h1 : ∀ u, ∃ g : κ → β, u ∈ K → {i | p i = u} ⊆ g ⁻¹' B u ∧ InjOn g {i | p i = u} := fun u => by
    by_cases hu : u ∈ K
    · obtain ⟨g, h2⟩ := (toFinite {i | p i = u}).exists_injOn_of_encard_le (t := B u) (by
        refine le_trans (le_of_eq ?_) (h u hu)
        rw [mul, ← encard_coe_eq_coe_finsetCard]
        congr 1; ext i; simp)
      exact ⟨g, fun _ => h2⟩
    · exact ⟨fun _ => Classical.arbitrary β, fun h => absurd h hu⟩
  choose g hg using h1
  refine ⟨fun i => g (p i) i, fun i hi => (hg _ hi).1 rfl, fun i j hi e e' => (hg _ hi).2 rfl e'.symm ?_⟩
  have h2 : g (p i) i = g (p j) j := e
  rwa [← e'] at h2

variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z} {n : ℕ}
  {w : Fin n → Option (X × Z)} {𝕍 : Type*} [Finite 𝕍] {θ : 𝕍 → Z} {T : Finset ι} {Ψ : ι → ℂ → ℂ} {K : Set ℂ}

/-- **The origin of the points of the contours** (13b_precision.tex:210-219): let the multiplicity of every u ∈ K among the points
p₀ be the number of the pairs (v,j) for which the root j has the position of u relative to the height θ_v (`mul_line`, `mul_circ`,
`mul_plane`), let its multiplicity among the points p' be the sum of the orders of the functions 1 + Ψ_i, i ∈ T
(`Trunc.ZeroList`), and let the zeros of these functions in K be simple (`phase_simple`).  Then the points p₀ and p' together are
listed. -/
theorem exists_listed [Nonempty ι] {k k' : ℕ} {p₀ : Fin k → ℂ} {p' : Fin k' → ℂ}
    (h1 : ∀ u ∈ K, mul p₀ u = {x : 𝕍 × Fin n | w x.2 = some (φ u.re, ψ u.im + θ x.1)}.ncard)
    (h2 : ∀ u ∈ K, (mul p' u : ℕ∞) = ∑ i ∈ T, analyticOrderAt (fun z => 1 + Ψ i z) u)
    (h3 : ∀ i ∈ T, ∀ u ∈ K, 1 + Ψ i u = 0 → analyticOrderAt (fun z => 1 + Ψ i z) u = 1) :
    ∃ F, Listed φ ψ w θ T Ψ K (Sum.elim p₀ p') F := by
  classical
  obtain ⟨f, f1, f2⟩ := exists_label (p := p₀) (K := K) (β := (𝕍 × Fin n) ⊕ ι)
    (B := fun u => Sum.inl '' {x : 𝕍 × Fin n | w x.2 = some (φ u.re, ψ u.im + θ x.1)}) fun u hu => by
      rw [Sum.inl_injective.injOn.encard_image, h1 u hu, (toFinite _).cast_ncard_eq]
  obtain ⟨g, g1, g2⟩ := exists_label (p := p') (K := K) (β := (𝕍 × Fin n) ⊕ ι)
    (B := fun u => Sum.inr '' ((T.filter fun i => 1 + Ψ i u = 0 : Finset ι) : Set ι)) fun u hu => by
      rw [Sum.inr_injective.injOn.encard_image, h2 u hu, encard_coe_eq_coe_finsetCard, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      by_cases h0 : 1 + Ψ i u = 0
      · rw [h3 i hi u hu h0, ite_eq_left h0, Nat.cast_one]
      · rw [ite_eq_right h0, Nat.cast_zero]
        exact (not_not.1 fun h => h0 (apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun z => 1 + Ψ i z) h)).le
  refine ⟨Sum.elim f g, fun i hi v j e => ?_, fun i hi l e => ?_, fun i j hi e e' => ?_⟩
  · rcases i with i | i
    · obtain ⟨x, hx, h⟩ := f1 i hi
      obtain rfl := Sum.inl_injective (h.trans e)
      exact hx
    · obtain ⟨x, -, h⟩ := g1 i hi
      exact absurd (h.trans e) Sum.inr_ne_inl
  · rcases i with i | i
    · obtain ⟨x, -, h⟩ := f1 i hi
      exact absurd (h.trans e) Sum.inl_ne_inr
    · obtain ⟨x, hx, h⟩ := g1 i hi
      obtain rfl := Sum.inr_injective (h.trans e)
      exact Finset.mem_filter.1 hx
  · have hj : Sum.elim p₀ p' j ∈ K := e' ▸ hi
    rcases i with i | i <;> rcases j with j | j
    · exact congrArg _ (f2 i j hi e e')
    · obtain ⟨x, -, h⟩ := f1 i hi
      obtain ⟨y, -, h'⟩ := g1 j hj
      exact absurd (h.trans (e.trans h'.symm)) Sum.inl_ne_inr
    · obtain ⟨x, -, h⟩ := g1 i hi
      obtain ⟨y, -, h'⟩ := f1 j hj
      exact absurd (h.trans (e.trans h'.symm)) Sum.inr_ne_inl
    · exact congrArg _ (g2 i j hi e e')

#print axioms mul_line
#print axioms mul_circ
#print axioms mul_plane
#print axioms exists_listed

end XXZ.AnnalsGibbs.TBA.Bridge.Six
