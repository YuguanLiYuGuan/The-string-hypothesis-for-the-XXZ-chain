import XXZ.FcFiniteMap
import XXZ.FcBoxCount
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Weighted polynomial subspaces, with the exact dimensions required
for the two comparisons of generic rank. -/
noncomputable section
open MvPolynomial Finsupp
namespace XXZ.Step37.WeightedMap
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

def piece (w : σ → ℕ) (m : ℕ) : Submodule ℂ (A) :=
  MvPolynomial.restrictSupport ℂ {d | weight w d ≤ m}

omit [Fintype σ] in
theorem mem_piece {w : σ → ℕ} {m : ℕ} {p : A} :
    p ∈ piece w m ↔ ∀ d ∈ p.support, weight w d ≤ m := by
  classical
  rfl

omit [Fintype σ] in
theorem piece_mono {w : σ → ℕ} {m k : ℕ} (h : m ≤ k) :
    piece w m ≤ piece w k :=
  fun _ hp => mem_piece.mpr fun d hd => (mem_piece.mp hp d hd).trans h

omit [Fintype σ] in
theorem in_piece (w : σ → ℕ) (p : A) : p ∈ piece w (weightedTotalDegree w p) :=
  mem_piece.mpr fun _ hd => le_weightedTotalDegree w hd

omit [Fintype σ] in
theorem piece_of_homogeneous {w : σ → ℕ} {k : ℕ} {p : A}
    (h : IsWeightedHomogeneous w p k) : p ∈ piece w k :=
  mem_piece.mpr fun _ hd => le_of_eq (h (MvPolynomial.mem_support_iff.mp hd))

omit [Fintype σ] in
theorem piece_mul {w : σ → ℕ} {k m : ℕ} {p q : A}
    (hp : p ∈ piece w k) (hq : q ∈ piece w m) :
    p*q ∈ piece w (k+m) := by
  classical
  apply mem_piece.mpr
  intro d hd
  obtain ⟨a,ha,b,hb,rfl⟩ := Finset.mem_add.mp (support_mul _ _ hd)
  rw [map_add]
  exact Nat.add_le_add (mem_piece.mp hp _ ha) (mem_piece.mp hq _ hb)

omit [Fintype σ] in
theorem piece_sum {w : σ → ℕ} {m : ℕ} {p : A}
    (hp : p ∈ piece w m) : (∑ i ∈ Finset.range (m+1), weightedHomogeneousComponent w i p) = p :=
  sumThrough w p m fun i hi => weightedHomogeneousComponent_eq_zero' i p
    (fun d hd => ((mem_piece.mp hp d hd).trans_lt hi).ne)

omit [Fintype σ] in
theorem piece_of_sum {w : σ → ℕ} {m : ℕ} {p : A}
    (hp : ∀ i, m < i → weightedHomogeneousComponent w i p = 0) :
    p ∈ piece w m := by
  rw [← sumThrough _ _ _ hp]
  exact Submodule.sum_mem _ fun i hi => piece_mono
    (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
      (piece_of_homogeneous (weightedHomogeneousComponent_isWeightedHomogeneous _ _))

theorem finite_piece (w : σ → ℕ) (hw : ∀ i, 0 < w i) (m : ℕ) :
    Module.Finite ℂ (piece w m) := by
  have := box_finite w hw m
  exact Module.Finite.of_basis (basisRestrictSupport ℂ {d | weight w d ≤ m})

omit [Fintype σ] in
theorem finrank_piece (w : σ → ℕ) (m : ℕ) :
    Module.finrank ℂ (piece w m) = boxCount w m :=
  Module.finrank_eq_nat_card_basis (basisRestrictSupport ℂ {d | weight w d ≤ m})

theorem finite_bound {r : ℕ} (w v : σ → ℕ) (hw : ∀ i, 0 < w i)
    (L : (A) →ₗ[ℂ] (Fin r → A)) (m : ℕ) :
    ∃ c : ℕ, ∀ p ∈ piece w m, ∀ i, L p i ∈ piece v c := by
  classical
  have := finite_piece w hw m
  obtain ⟨s,hs⟩ := (Module.Finite.iff_fg.mp this)
  let c := ∑ p ∈ s, ∑ i, weightedTotalDegree v (L p i)
  refine ⟨c, ?_⟩
  intro p hp i
  rw [← hs] at hp
  apply Submodule.span_induction (p := fun a _ => L a i ∈ piece v c) _ _ _ _ hp
  · intro a ha
    apply piece_mono _ (in_piece v (L a i))
    refine (Finset.single_le_sum (f := fun j => weightedTotalDegree v (L a j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans ?_
    exact Finset.single_le_sum (f := fun b => ∑ j, weightedTotalDegree v (L b j))
      (fun _ _ => Nat.zero_le _) ha
  · rw [map_zero]
    exact (piece v c).zero_mem
  · intro a b _ _ hi hj
    rw [map_add]
    exact (piece v c).add_mem hi hj
  · intro a b _ hi
    rw [map_smul]
    exact (piece v c).smul_mem a hi

end XXZ.Step37.WeightedMap
