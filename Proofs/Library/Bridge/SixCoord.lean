import AnnalsGibbs.ClaudeTBATrunc8
import XXZ.PhaseFourGAngleRouche

/-!
The positions of the roots relative to the lines of the centres, and the conclusions of Lemma B.1 and of the assignment for one
compact set, 13b_precision.tex:205-219 and 252-310, in a form that does not depend on the regime.

The positions lie in X × Z.  A point u of the rapidity plane near the real axis has the position (φ(Re u), ψ(Im u) + θ) relative
to the height θ (`Coord`): φ, ψ are the identity of ℝ or the projection ℝ → ℝ/2πℤ.  `rootsOver φ ψ w D θ` is the set of the roots
over D at the height θ, and `Loc` collects the conclusions for one compact set D.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Set Metric Function

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open XXZ.Step70.Angles

/-! ### Coordinates near the real axis -/

section Coord
variable {X Z : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z}

/-- Coordinates of the positions: φ maps the real part of the rapidity to X, ψ the distance from a line to Z.  Both are
1-Lipschitz, φ maps intervals to open sets, and ψ is a bijection from an interval about 0 onto a neighbourhood of 0. -/
structure Coord (φ : ℝ → X) (ψ : ℝ → Z) : Prop where
  lipX : LipschitzWith 1 φ
  lipZ : LipschitzWith 1 ψ
  zero : ψ 0 = 0
  opn : ∀ a b : ℝ, IsOpen (φ '' Ioo a b)
  loc : ∃ y₀ : ℝ, 0 < y₀ ∧ InjOn ψ (Icc (-y₀) y₀) ∧ ∀ ζ : Z, ‖ζ‖ < y₀ → ∃ y : ℝ, |y| ≤ ‖ζ‖ ∧ ψ y = ζ

theorem Coord.distX (hC : Coord φ ψ) (x y : ℝ) : dist (φ x) (φ y) ≤ |x - y| := by
  simpa [Real.dist_eq] using hC.lipX.dist_le_mul x y

theorem Coord.distZ (hC : Coord φ ψ) (x y : ℝ) : ‖ψ x - ψ y‖ ≤ |x - y| := by
  simpa [Real.dist_eq, dist_eq_norm] using hC.lipZ.dist_le_mul x y

theorem Coord.normZ (hC : Coord φ ψ) (x : ℝ) : ‖ψ x‖ ≤ |x| := by
  simpa [hC.zero] using hC.distZ x 0

/-- Finitely many different heights are separated: positions near two of them agree only if the heights and the distances from
them agree. -/
theorem Coord.sep (hC : Coord φ ψ) (Θ : Finset Z) : ∃ y₁ : ℝ, 0 < y₁ ∧ ∀ θ ∈ Θ, ∀ θ' ∈ Θ, ∀ y y' : ℝ, |y| ≤ y₁ → |y'| ≤ y₁ →
    ψ y + θ = ψ y' + θ' → θ = θ' ∧ y = y' := by
  classical
  obtain ⟨y₀, h0, h1, -⟩ := hC.loc
  obtain ⟨d, hd, h2⟩ : ∃ d : ℝ, 0 < d ∧ ∀ θ ∈ Θ, ∀ θ' ∈ Θ, θ ≠ θ' → d ≤ ‖θ - θ'‖ := by
    rcases Θ.offDiag.eq_empty_or_nonempty with e | e
    · refine ⟨1, one_pos, fun θ h3 θ' h4 h5 => ?_⟩
      have : (θ, θ') ∈ Θ.offDiag := Finset.mem_offDiag.2 ⟨h3, h4, h5⟩
      rw [e] at this
      exact absurd this (Finset.notMem_empty _)
    · obtain ⟨⟨θ, θ'⟩, h3, h4⟩ := Finset.exists_min_image _ (fun q : Z × Z => ‖q.1 - q.2‖) e
      exact ⟨‖θ - θ'‖, norm_sub_pos_iff.2 (Finset.mem_offDiag.1 h3).2.2, fun a ha b hb hab =>
        h4 (a, b) (Finset.mem_offDiag.2 ⟨ha, hb, hab⟩)⟩
  refine ⟨min y₀ (d/3), lt_min h0 (by linarith), fun θ hθ θ' hθ' y y' hy hy' e => ?_⟩
  have h3 := hy.trans (min_le_right _ _)
  have h4 := hy'.trans (min_le_right _ _)
  have h5 : θ = θ' := by
    by_contra hne
    have h6 := h2 θ hθ θ' hθ' hne
    rw [show θ - θ' = ψ y' - ψ y by rw [sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]] at h6
    have h7 := hC.distZ y' y
    linarith [abs_sub y' y]
  subst h5
  exact ⟨rfl, h1 (abs_le.1 (hy.trans (min_le_left _ _))) (abs_le.1 (hy'.trans (min_le_left _ _))) (add_right_cancel e)⟩

end Coord

/-! ### The roots over compact sets -/

section Sets
variable {X Z ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Z] {φ : ℝ → X} {ψ : ℝ → Z}
  {len : ι → ℕ} {hgt : ι → ℕ → Z} {T : Finset ι} {E : ι → Finset Z} {n : ℕ} {w : Fin n → Option (X × Z)}

/-- The roots over D at the height θ: their positions are (φ(Re u), ψ(Im u) + θ) with u ∈ D. -/
def rootsOver (φ : ℝ → X) (ψ : ℝ → Z) (w : Fin n → Option (X × Z)) (D : Set ℂ) (θ : Z) : Set (Fin n) :=
  {j | ∃ u ∈ D, w j = some (φ u.re, ψ u.im + θ)}

/-- **The conclusions of Lemma B.1 and of the assignment for one compact set D** (13b_precision.tex:252-310) for the types in T,
with m i strings of type i.  `count`: m i is the number of the roots over D at the height of the last member minus the numbers at
the heights in E i; `le`: m i is at most the number of the zeros of 1 + Ψ_i in D; `alloc`: these strings can be formed at the same
time for all types without using a root twice. -/
structure Loc (φ : ℝ → X) (ψ : ℝ → Z) (len : ι → ℕ) (hgt : ι → ℕ → Z) (T : Finset ι) (E : ι → Finset Z)
    (w : Fin n → Option (X × Z)) (Ψ : ι → ℂ → ℂ) (D : Set ℂ) (m : ι → ℕ) : Prop where
  count : ∀ i ∈ T, m i + ∑ θ ∈ E i, (rootsOver φ ψ w D θ).ncard = (rootsOver φ ψ w D (hgt i (len i))).ncard
  le : ∀ i ∈ T, (m i : ℤ) ≤ Rouche.count (fun z => 1 + Ψ i z) D
  alloc : ∃ g : (Σ i : T, Fin (m i) × Fin (len i)) → Fin n, Injective g ∧
    ∀ v, g v ∈ rootsOver φ ψ w D (hgt v.1 (v.2.2.1 + 1))
end Sets

#print axioms Coord.sep

end XXZ.AnnalsGibbs.TBA.Bridge.Six
