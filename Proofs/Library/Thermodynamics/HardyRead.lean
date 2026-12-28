import XXZ.PhaseFourHardyAvg
import XXZ.PhaseFourHardyCenter

/-! Constant coefficients on the subspace of equivariant sections. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y

variable {U : Loop E →L[ℂ] Loop E} {d : ℕ}
def Preserves (U : Loop E →L[ℂ] Loop E) : Prop :=
  ∀ x ∈ positive, U x ∈ positive ∧ coef 0 (U x) = coef 0 x

theorem avg_coeff (hd : 0 < d) (h : Preserves U) {x : Loop E} (hx : x ∈ positive) :
    avg U d x ∈ positive ∧ coef 0 (avg U d x) = coef 0 x := by
  have hpow (j : ℕ) : (U^j) x ∈ positive ∧ coef 0 ((U^j) x) = coef 0 x := by
    induction j with
    | zero => rw [pow_zero]; exact ⟨hx,rfl⟩
    | succ j ih =>
      rw [pow_succ']
      have hh := h _ ih.1
      exact ⟨hh.1,hh.2.trans ih.2⟩
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [avg,smul_apply,sum_apply]
  refine ⟨Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => (hpow i).1),?_⟩
  simp only [map_smul,map_sum,fun j => (hpow j).2,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀ hn]

def analyticPart (U : Loop E →L[ℂ] Loop E) : Submodule ℂ (invariants U) :=
  Submodule.comap (invariants U).subtype positive

def zeroPart (U : Loop E →L[ℂ] Loop E) : Submodule ℂ (invariants U) :=
  analyticPart U ⊓ ((coef 0).comp (invariants U).subtypeL).ker

theorem zero_closed : IsClosed (zeroPart U : Set (invariants U)) :=
  (closed_positive.preimage (invariants U).subtypeL.continuous).inter
    ((coef 0).comp (invariants U).subtypeL).isClosed_ker

theorem onto (hd : 0 < d) (hp : U^d = 1) (h : Preserves U) (v : E) :
    ∃ x ∈ analyticPart U, coef 0 (x : Loop E) = v := by
  have hh := avg_coeff hd h (mode_positive le_rfl v)
  refine ⟨⟨_, avg_fixed hp (mode 0 v)⟩,hh.1,hh.2.trans ?_⟩
  simp [coef_mode]

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι

theorem annihilate {B : C(T,F →L[ℂ] F)} {Q : Loop F →L[ℂ] Loop F}
    (hd : 0 < d) (hp : Q^d = 1) (h : Preserves Q) (hq : form B * Q = star Q * form B)
    (hinv : ∀ x, times B x ∈ positive → x ∈ positive)
    (y : invariants Q) (hy : ∀ x ∈ zeroPart Q, ⟪x.val,form B y.val⟫=0) :
    y ∈ analyticPart Q := by
  apply hinv
  apply positive_reflected
  intro k hk v
  have ht := avg_coeff hd h (mode_positive hk.le v)
  have hz : (⟨_, avg_fixed hp (mode k v)⟩ : invariants Q) ∈ zeroPart Q :=
    ⟨ht.1,ht.2.trans (by simp [coef_mode,hk.ne])⟩
  have hh := hy _ hz
  change ⟪avg Q d (mode k v),form B y.val⟫ = 0 at hh
  rw [←adj_pair (avg_symm d hq),avg_eq hd y.property] at hh
  exact hh

end XXZ.Step65.Hardy
end
