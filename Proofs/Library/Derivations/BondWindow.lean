import AFOBondRotate

/-! Compare the two embeddings entry by entry. On each site outside the
translated interval the added tensor factor imposes equality of the spins.
Only the first d sites have to be translated without wrapping around. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

theorem embed_entry (h : d ≤ R) (X : Product.Physical d) (x y : Bits R) :
    embed h X x y =
      if ∀ i : Fin R, d ≤ i.val → x i = y i then
        X (fun j => x (Fin.castLE h j)) (fun j => y (Fin.castLE h j))
      else 0 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_add]
  change Product.join false X (1 : Product.Physical t) x y = _
  have hg : Product.last false d t x = Product.last false d t y ↔
      ∀ i : Fin (d+t), d ≤ i.val → x i = y i := by
    constructor
    · intro he i hi
      let j : Fin t := ⟨i.val - d, by omega⟩
      have eq : j.natAdd d = i := Fin.ext (Nat.add_sub_of_le hi)
      rw [← eq]
      exact congrFun he j
    intro he
    funext j
    exact he (j.natAdd d) (Nat.le_add_right _ _)
  simp only [Product.join,of_apply,Matrix.one_apply,hg,mul_ite,mul_one,mul_zero]
  rfl

theorem cyclic_outside (hk : k+d ≤ R) (i : Fin R) :
    d ≤ i.val ↔ (cyclic R k i).val < k ∨ k+d ≤ (cyclic R k i).val := by
  constructor
  · intro hi
    by_contra! h
    let j : Fin R := ⟨(cyclic R k i).val - k, by omega⟩
    have hj : j.val < d := by dsimp [j]; omega
    have e : cyclic R k j = cyclic R k i := by
      apply Fin.ext
      rw [cyclic_val j (by omega)]
      dsimp [j]
      omega
    exact (Nat.not_lt_of_le hi) (((cyclic R k).injective e) ▸ hj)
  intro hi
  by_contra! h
  rw [cyclic_val i (by omega)] at hi
  omega

theorem translate_entry (h : d ≤ R) (hk : k+d ≤ R) (X : Product.Physical d) (x y : Bits R) :
    translateSites R k (embed h X) x y =
      if ∀ i : Fin R, (i.val < k ∨ k+d ≤ i.val) → x i = y i then
        X (fun j => x ⟨j.val+k,by omega⟩) (fun j => y ⟨j.val+k,by omega⟩)
      else 0 := by
  change embed h X (fun i => x (cyclic R k i)) (fun i => y (cyclic R k i)) = _
  rw [embed_entry]
  have he : (∀ i : Fin R, d ≤ i.val → x (cyclic R k i) = y (cyclic R k i)) ↔
      ∀ i : Fin R, (i.val < k ∨ k+d ≤ i.val) → x i = y i := by
    constructor
    · intro hu i
      obtain ⟨j,rfl⟩ := (cyclic R k).surjective i
      exact fun hi => hu j ((cyclic_outside hk j).mpr hi)
    exact fun hu i hi => hu _ ((cyclic_outside hk i).mp hi)
  have hv (j : Fin d) :
      cyclic R k (Fin.castLE h j) = ⟨j.val+k,by omega⟩ := by
    apply Fin.ext
    exact cyclic_val _ (by simp only [Fin.val_castLE]; omega)
  simp only [he,hv]

theorem embed_translate (h : d ≤ N) (hk : k+d ≤ N) (hr : N ≤ R) (X : Product.Physical d) :
    embed hr (translateSites N k (embed h X)) =
      translateSites R k (embed (h.trans hr) X) := by
  ext x y
  rw [embed_entry,translate_entry _ (hk.trans hr)]
  by_cases hu : ∀ i : Fin R, N ≤ i.val → x i = y i
  · rw [ite_eq_left hu,translate_entry _ hk]
    have he : (∀ i : Fin N, (i.val < k ∨ k+d ≤ i.val) →
        x (Fin.castLE hr i) = y (Fin.castLE hr i)) ↔
        ∀ i : Fin R, (i.val < k ∨ k+d ≤ i.val) → x i = y i := by
      constructor
      · intro hw i hi
        by_cases hs : N ≤ i.val
        · exact hu i hs
        exact hw ⟨i.val,by omega⟩ hi
      exact fun hw i hi => hw (Fin.castLE hr i) hi
    exact if_congr he rfl rfl
  have hn : ¬ ∀ i : Fin R, (i.val < k ∨ k+d ≤ i.val) → x i = y i :=
    fun hw => hu fun i hi => hw i (Or.inr (hk.trans hi))
  rw [ite_eq_right hu,ite_eq_right hn]

#print axioms embed_translate
end XXZ.StringsIX.FiniteDifference.Bonds
end
