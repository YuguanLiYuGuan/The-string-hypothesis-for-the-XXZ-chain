import XXZ.PhaseFourHardyModes

/-! Nonnegative modes in the vector-valued Hardy space. -/
noncomputable section
open MeasureTheory Filter AddCircle
open scoped ENNReal Real ComplexConjugate InnerProductSpace
namespace XXZ.Step65.Hardy
local notation "T" => AddCircle (2*π)
local notation "μ" => (@haarAddCircle (2*π) inferInstance)
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
local notation "Op" => E →L[ℂ] E
local notation "⟪" x ", " y "⟫" => inner ℂ x y


def positive : Submodule ℂ (Loop E) := ⨅ k : {k : ℤ // k < 0}, (coef (E:=E) k.val).ker

theorem mem_positive (x : Loop E) : x ∈ positive ↔ ∀ k < 0, coef k x = 0 := by
  simp [positive, Submodule.mem_iInf]

theorem closed_positive : IsClosed (positive (E:=E) : Set (Loop E)) := by
  simp only [positive, Submodule.coe_iInf]
  exact isClosed_iInter fun k => ContinuousLinearMap.isClosed_ker _

theorem mode_positive {k : ℤ} (hk : 0 ≤ k) (v : E) : mode k v ∈ positive := by
  rw [mem_positive]
  intro j hj
  simp [coef_mode,show j≠k by omega]

theorem shift_positive {k : ℤ} (hk : 0 ≤ k) {x : Loop E} (hx : x ∈ positive) :
    shift k x ∈ positive := by
  rw [mem_positive]
  intro j hj
  rw [shift_coef]
  exact (mem_positive x).mp hx _ (by omega)

variable {ι : Type} [Fintype ι]
local notation "F" => EuclideanSpace ℂ ι

theorem coef_ext {x : Loop F} (hx : ∀ k, coef k x = 0) : x = 0 := by
  have aux (g : F →L[ℂ] ℂ) : g.compLp x = 0 := by
    have hf (k : ℤ) : fourierCoeff (g.compLp x) k = 0 := by
      have h := congrArg g (hx k)
      have hi := (Lp.memLp x).integrable (by norm_num : (1:ℝ≥0∞) ≤ 2)
      rw [coef_eq,fourierCoeff,map_zero,←g.integral_comp_comm (hi.fourier_smul _)] at h
      refine Eq.trans (integral_congr_ae ?_) h
      filter_upwards [g.coeFn_compLp x] with t ht
      simp only [ht,map_smul]
    have ha := hasSum_fourier_series_L2 (g.compLp x)
    simp only [hf,zero_smul] at ha
    exact ha.unique hasSum_zero
  apply Lp.ext
  have he : ∀ᵐ t ∂μ, ∀ i : ι, x t i = 0 := by
    rw [ae_all_iff]
    intro i
    let g : F →L[ℂ] ℂ := EuclideanSpace.proj i
    have hi := g.coeFn_compLp x
    rw [aux g] at hi
    filter_upwards [hi,Lp.coeFn_zero F 2 μ,Lp.coeFn_zero ℂ 2 μ] with t ht _ he
    exact ht.symm.trans he
  filter_upwards [he,Lp.coeFn_zero F 2 μ] with t ht hz
  rw [hz]
  exact PiLp.ext ht

theorem positive_le {S : Submodule ℂ (Loop F)} (hS : IsClosed (S : Set (Loop F)))
    (h : ∀ k : ℤ, 0 ≤ k → ∀ v, mode k v ∈ S) : positive ≤ S := by
  let W := S ⊓ positive
  have hw : IsClosed (W : Set (Loop F)) := hS.inter closed_positive
  let : CompleteSpace W := hw.completeSpace_coe
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K:=W) x
  have hzp : z ∈ positive := by
    simpa using (positive (E:=F)).sub_mem hx hy.2
  have hh : z = 0 := by
    apply coef_ext
    intro k
    rcases lt_or_ge k 0 with hk|hk
    · exact (mem_positive z).mp hzp _ hk
    apply ext_inner_left ℂ
    intro v
    rw [inner_zero_right,coef_inner]
    exact hz (mode k v) ⟨h k hk v,mode_positive hk v⟩
  rw [hh,add_zero]
  exact hy.1

end XXZ.Step65.Hardy
end
