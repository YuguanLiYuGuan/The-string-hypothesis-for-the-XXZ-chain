import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Basic.Real.Basic

/-! Step 61, fixed angle, §4. Restricting independent coordinate forms
to a subspace gives an injective projection onto at most its dimension
many coordinates. A family of cube vertices with a common colour thus
provides independent differences with entries in {-1,0,1}. -/

noncomputable section
open Module Submodule Finset
namespace XXZ.Step61.Fixed

variable {ι : Type}

def vertex (x : ι → Bool) : ι → ℝ := fun i => if x i then 1 else 0

def difference (x y : ι → Bool) : ι → ℤ :=
  fun i => (if x i then 1 else 0) - (if y i then 1 else 0)

def realVector (z : ι → ℤ) : ι → ℝ := fun i => z i

theorem realVector_difference (x y : ι → Bool) :
    realVector (difference x y) = vertex x - vertex y := by
  funext i
  cases hx : x i <;> cases hy : y i <;> simp [realVector, difference, vertex, hx, hy]

theorem difference_entry (x y : ι → Bool) (i : ι) :
    difference x y i ∈ ({-1, 0, 1} : Set ℤ) := by
  cases hx : x i <;> cases hy : y i <;> simp [difference, hx, hy]

variable [Fintype ι]

/-- At most 2^k vertices of the cube lie in a translate of a k-dimensional
subspace V of real coordinate space. -/
theorem cube_card_le (S : Finset (ι → Bool)) (V : Submodule ℝ (ι → ℝ))
    (v : ι → ℝ) (h : ∀ x ∈ S, vertex x - v ∈ V) :
    S.card ≤ 2 ^ finrank ℝ V := by
  classical
  let L : ι → Module.Dual ℝ V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨κ, j, hj, hspan, hlin⟩ := exists_linearIndependent' ℝ L
  let := Fintype.ofInjective j hj
  have hcard : Fintype.card κ ≤ finrank ℝ V := by
    simpa only [Subspace.dual_finrank_eq] using hlin.fintype_card_le_finrank
  let restrict : S → (κ → Bool) := fun x k => x.val (j k)
  have hi : Function.Injective restrict := by
    intro x y hxy
    let u : V := ⟨vertex x.val - v, h x.val x.property⟩
    let w : V := ⟨vertex y.val - v, h y.val y.property⟩
    have he : Set.EqOn (Module.Dual.eval ℝ V u) (Module.Dual.eval ℝ V w)
        (Set.range (L ∘ j)) := by
      rintro _ ⟨k, rfl⟩
      change vertex x.val (j k) - v (j k) = vertex y.val (j k) - v (j k)
      have hjk : x.val (j k) = y.val (j k) := congrFun hxy k
      simp [vertex, hjk]
    apply Subtype.ext
    funext i
    have hi : L i ∈ span ℝ (Set.range (L ∘ j)) := by
      rw [hspan]
      exact subset_span (Set.mem_range_self i)
    have hi' : vertex x.val i - v i = vertex y.val i - v i := LinearMap.eqOn_span he hi
    have hv := sub_left_inj.mp hi'
    cases hx : x.val i <;> cases hy : y.val i <;> simp [vertex, hx, hy] at hv ⊢
  have hc := Fintype.card_le_of_injective restrict hi
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] at hc
  exact hc.trans (Nat.pow_le_pow_right (by decide) hcard)

/-- If a colouring admits at most 2^(d-k) colours, there are k independent
integer differences of vertices, all with both endpoints in the same colour. -/
theorem independent_differences {κ : Type} [Fintype κ] [Nonempty κ]
    (f : (ι → Bool) → κ) {k : ℕ} (hc : Fintype.card κ * 2 ^ k ≤ 2 ^ Fintype.card ι) :
    ∃ (x : ι → Bool) (y : Fin k → ι → Bool),
      (∀ i, f (y i) = f x) ∧
      LinearIndependent ℝ (fun i => realVector (difference (y i) x)) := by
  classical
  have h : Fintype.card κ * 2 ^ k ≤ Fintype.card (ι → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    exact hc
  obtain ⟨b, hb⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f h
  let S := univ.filter (fun x => f x = b)
  have hS : 2 ^ k ≤ S.card := hb
  obtain ⟨x, hx⟩ := card_pos.mp ((pow_pos (by decide : 0 < (2 : ℕ)) k).trans_le hS)
  let g : S → (ι → ℝ) := fun y => realVector (difference y.val x)
  have hV := cube_card_le S (span ℝ (Set.range g)) (vertex x) (by
    intro z hz
    rw [← realVector_difference]
    exact subset_span (Set.mem_range_self (f := g) ⟨z, hz⟩))
  have hk := (pow_le_pow_iff_right₀ (by decide : 1 < (2 : ℕ))).mp (hS.trans hV)
  obtain ⟨τ, j, hj, hspan, hlin⟩ := exists_linearIndependent' ℝ g
  let := Fintype.ofInjective j hj
  rw [← hspan, finrank_span_eq_card hlin] at hk
  obtain ⟨e⟩ : Nonempty (Fin k ↪ τ) :=
    Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact hk)
  refine ⟨x, fun i => (j (e i)).val, ?_, hlin.comp e e.injective⟩
  intro i
  exact (mem_filter.mp (j (e i)).property).2.trans (mem_filter.mp hx).2.symm

end XXZ.Step61.Fixed
