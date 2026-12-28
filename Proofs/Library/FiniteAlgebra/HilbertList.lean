import XXZ.PhaseThreeGradedStep
import XXZ.PhaseThreeRegularSequence

/-! Iteration of the quotient identity for a regular sequence. -/
noncomputable section
open MvPolynomial Module RingTheory.Sequence
namespace XXZ.Step37.WeightedMap.Graded
variable {σ : Type} [Fintype σ]
local notation "A" => MvPolynomial σ ℂ

def factor (n : ℕ) : PowerSeries ℤ := 1-PowerSeries.X^n

omit [Fintype σ] in
theorem regular_last {l : List (A)} {p : A}
    (h : IsWeaklyRegular (A) (l ++ [p])) :
    IsWeaklyRegular (A) l ∧ IsSMulRegular ((A) ⧸ Ideal.ofList l) p := by
  rw [isWeaklyRegular_append_iff] at h
  have he : ∀ I : Ideal (A), I • (⊤ : Submodule (A) (A)) = I :=
    fun I => Ideal.mul_top I
  rw [he] at h
  exact ⟨h.1,(isWeaklyRegular_singleton_iff ..).mp h.2⟩

theorem by_list {w d : σ → ℕ} (hw : ∀ i, 0 < w i) {q : σ → A}
    (hq : ∀ i, IsWeightedHomogeneous w (q i) (d i))
    (l : List σ) (hr : IsWeaklyRegular (A) (l.map q)) :
    Closed w (Ideal.ofList (l.map q)) ∧
    series w (Ideal.ofList (l.map q)) =
      (l.map (factor ∘ d)).prod * series w ⊥ := by
  induction l using List.reverseRecOn with
  | nil => simp [closed_bot]
  | append_singleton l i ih =>
    rw [List.map_append,List.map_singleton] at hr
    obtain ⟨h',h''⟩ := regular_last hr
    obtain ⟨hc,he⟩ := ih h'
    rw [List.map_append,List.map_singleton,Ideal.ofList_append,Ideal.ofList_singleton]
    exact ⟨hc.next (hq i),by
      rw [next_series hw hc (hq i) h'',he,List.map_append,List.prod_append,
        List.map_singleton,List.prod_singleton,Function.comp_apply,factor]
      ac_rfl⟩

theorem by_sequence {w d : σ → ℕ} (hw : ∀ i, 0 < w i) {q : σ → A}
    (hq : ∀ i, IsWeightedHomogeneous w (q i) (d i))
    (hr : ∀ l : List σ, l.Nodup → IsWeaklyRegular (A) (l.map q)) :
    series w (Ideal.span (Set.range q)) =
      (∏ i, factor (d i)) * series w ⊥ := by
  classical
  let l := (Finset.univ : Finset σ).toList
  have he := (by_list hw hq l (hr l (Finset.nodup_toList _))).2
  have hi : Ideal.ofList (l.map q) = Ideal.span (Set.range q) := by
    unfold Ideal.ofList
    congr 1
    ext
    simp [l]
  rw [hi] at he
  simpa only [l,Finset.prod_map_toList,Function.comp_apply, Function.comp_def] using he

end XXZ.Step37.WeightedMap.Graded
