import XXZ.PhaseFourHardyPair

/-! Pairing the Hardy subspace against its reflection. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι

theorem on_positive {x y : Loop F} (hx : x ∈ positive) (hy : y ∈ positive) :
    ⟪x,flip y⟫ = ⟪coef 0 x,coef 0 y⟫ := by
  have hw : ∀ v ∈ (positive (E:=F)), ⟪flip y,v⟫ = ⟪coef 0 y,coef 0 v⟫ := by
    let S := innerSL ℂ (flip y) - (innerSL ℂ (coef 0 y)).comp (coef 0)
    intro v hv
    rw [← sub_eq_zero]
    refine positive_le S.isClosed_ker ?_ hv
    intro k hk w
    change ⟪flip y, mode k w⟫ - ⟪coef 0 y,coef 0 (mode k w)⟫ = 0
    rw [sub_eq_zero,←inner_conj_symm,←coef_inner,coef_flip,coef_mode]
    rcases eq_or_lt_of_le hk with h|h
    · subst k
      simp
    · rw [(mem_positive y).mp hy _ (by omega)]
      simp [h.ne]
  rw [←inner_conj_symm,hw x hx,inner_conj_symm]

theorem positive_reflected (y : Loop F) (h : ∀ k : ℤ, 0 < k → ∀ v, ⟪mode k v,flip y⟫ = 0) :
    y ∈ positive := by
  rw [mem_positive]
  intro k hk
  apply ext_inner_left ℂ
  intro v
  have he := h (-k) (by omega) v
  rw [←coef_inner,coef_flip,neg_neg] at he
  rw [inner_zero_right]
  exact he

end XXZ.Step65.Hardy
end
