import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Countable.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! The estimates hold simultaneously on countably many disks.
Assign a geometric fraction of the exceptional count to each disk,
starting at its own chain length. -/
noncomputable section
open Filter Finset
open scoped Classical
namespace XXZ.Step70.Fusion.Band
variable {ι : Type} {n : ℕ} {W : ℕ → Type} [∀ n, Fintype (W n)]
  {budget : ℕ → ℝ}

theorem half_sum (S : Finset ℕ) : ∑ i ∈ S, (1/2:ℝ)^i * (1/2) ≤ 1 := by
  have h (m : ℕ) : (∑ i ∈ range m, (1/2:ℝ)^i * (1/2)) + (1/2:ℝ)^m = 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ,pow_succ]
      linarith
  let m := S.sup id + 1
  have hs : S ⊆ range m := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f:=id) hi))
  have hr : 0 ≤ (1/2:ℝ)^m := by positivity
  exact (sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => by positivity)).trans (by linarith [h m])

theorem combine (budget_nonneg : ∀ n, 0 ≤ budget n) (w : ι → ℝ) (hw : ∀ S : Finset ι, ∑ i ∈ S, w i ≤ 1)
    (E : ι → Finset (W n)) (he : ∀ i, ((E i).card:ℝ) ≤ w i * budget n) :
    ∃ U : Finset (W n), (U.card:ℝ) ≤ budget n ∧ ∀ i, E i ⊆ U := by
  let U := univ.filter fun r => ∃ i, r ∈ E i
  have h (r : U) : ∃ i, r.val ∈ E i := (mem_filter.mp r.property).2
  choose l hl using h
  let s := univ.image l
  have hs : U ⊆ s.biUnion E := by
    intro r hr
    let a : U := ⟨r,hr⟩
    exact mem_biUnion.mpr ⟨l a,mem_image_of_mem _ (mem_univ a),hl a⟩
  have hc : (U.card:ℝ) ≤ ∑ i ∈ s, ((E i).card:ℝ) := by
    exact_mod_cast (card_le_card hs).trans card_biUnion_le
  refine ⟨U,?_,fun i r hr => mem_filter.mpr ⟨mem_univ _,i,hr⟩⟩
  refine (hc.trans (sum_le_sum fun i _ => he i)).trans ?_
  rw [←Finset.sum_mul]
  exact mul_le_of_le_one_left (budget_nonneg _) (hw _)

theorem countable_choice [Countable ι] (budget_nonneg : ∀ n, 0 ≤ budget n) (P : ι → ∀ n, W n → Prop)
    (h : ∀ i δ, 0<δ → ∀ᶠ n in atTop, ∃ E : Finset (W n), (E.card:ℝ) ≤ δ*budget n ∧
        ∀ r, r ∉ E → P i n r) :
    ∃ E : ∀ n, Finset (W n), (∀ n, ((E n).card:ℝ) ≤ budget n) ∧
      ∀ i, ∀ᶠ n in atTop, ∀ r, r ∉ E n → P i n r := by
  obtain ⟨l,hl⟩ := Countable.exists_injective_nat ι
  let w := fun i => (1/2:ℝ)^(l i) * (1/2)
  have hp (i : ι) : 0<w i := by unfold w;positivity
  have hw (S : Finset ι) : ∑ i ∈ S, w i ≤ 1 := by
    simpa only [sum_image hl.injOn,w] using half_sum (S.image l)
  have hh (i : ι) := h i (w i) (hp i)
  have hs (i : ι) (n : ℕ) : ∃ E : Finset (W n),
      (E.card:ℝ) ≤ w i*budget n ∧
      ((∃ V : Finset (W n), (V.card:ℝ) ≤ w i*budget n ∧ ∀ r, r ∉ V → P i n r) →
        ∀ r, r ∉ E → P i n r) := by
    by_cases he : ∃ V : Finset (W n), (V.card:ℝ) ≤ w i*budget n ∧ ∀ r, r ∉ V → P i n r
    · obtain ⟨V,hV,hV'⟩ := he
      exact ⟨V,hV,fun _ => hV'⟩
    exact ⟨∅,by simpa using mul_nonneg (hp i).le (budget_nonneg n),fun e => (he e).elim⟩
  choose V hV hV' using hs
  have hu n := combine (W:=W) (n:=n) budget_nonneg w hw (fun i => V i n) (fun i => hV i n)
  choose E hE hE' using hu
  exact ⟨E,hE,fun i => (hh i).mono fun n hn r hr =>
    hV' i n hn r (fun e => hr (hE' n i e))⟩

end XXZ.Step70.Fusion.Band
end

