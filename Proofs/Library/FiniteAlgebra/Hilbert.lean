import XXZ.PhaseThreeHilbertList

/-! Hilbert series of the quotient by the top coordinates. The equality
is in integral formal power series. It includes the degree-zero term. -/
noncomputable section
open MvPolynomial Module Submodule
namespace XXZ.Step37.WeightedMap.Graded
variable {σ : Type}
local notation "A" => MvPolynomial σ ℂ

def originIdeal (σ : Type) := Ideal.span (Set.range (X (R := ℂ) (σ := σ)))

theorem mem_originIdeal (p : A) : p ∈ originIdeal σ ↔ p.coeff 0 = 0 := by
  classical
  rw [originIdeal,← Set.image_univ,mem_ideal_span_X_image]
  constructor
  · intro h
    by_contra hn
    obtain ⟨j,_,hj⟩ := h 0 (mem_support_iff.mpr hn)
    exact hj rfl
  intro h m hm
  by_contra! h'
  have h0 : m = 0 := Finsupp.ext fun i => h' i (Set.mem_univ i)
  exact (mem_support_iff.mp hm) (h0.symm ▸ h)

theorem originIdeal_series {w : σ → ℕ} (hw : ∀ i, 0 < w i) : series w (originIdeal σ) = 1 := by
  let I := originIdeal σ
  let z := Ideal.Quotient.mk I (1:A)
  have hz : z ≠ 0 := by
    change Ideal.Quotient.mk (originIdeal σ) (1:A) ≠ 0
    rw [Ne,Ideal.Quotient.eq_zero_iff_mem,mem_originIdeal,← constantCoeff_eq,map_one]
    exact one_ne_zero
  ext m
  rw [series,PowerSeries.coeff_mk,PowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m
    have he : pieceAt w (originIdeal σ) 0 = ℂ ∙ z := by
      refine le_antisymm ?_ ((span_singleton_le_iff_mem _ _).mpr
        (pieceAt_mem.mpr ⟨1,isWeightedHomogeneous_one ℂ w,rfl⟩))
      intro y hy
      obtain ⟨p,hp,rfl⟩ := pieceAt_mem.mp hy
      have he : p = C (p.coeff 0) :=
        hp.weightedHomogeneousComponent_same.symm.trans
          (weightedHomogeneousComponent_zero p (fun i => (hw i).ne'))
      apply mem_span_singleton.mpr
      refine ⟨p.coeff 0,?_⟩
      change p.coeff 0 • (Ideal.Quotient.mkₐ ℂ I) 1 = (Ideal.Quotient.mkₐ ℂ I) p
      rw [← map_smul]
      apply congrArg
      rw [Algebra.smul_def,mul_one]
      exact he.symm
    rw [he,finrank_span_singleton hz]
    simp
  have he : pieceAt w (originIdeal σ) m = ⊥ := by
    refine eq_bot_iff.mpr fun y hy => ?_
    obtain ⟨p,hp,rfl⟩ := pieceAt_mem.mp hy
    rw [Submodule.mem_bot,Ideal.Quotient.eq_zero_iff_mem,mem_originIdeal]
    by_contra h
    exact hm ((hp h).symm.trans (map_zero _))
  rw [he,finrank_bot,if_neg hm]
  rfl

variable [Fintype σ]
theorem hilbert {w d : σ → ℕ} (hw : ∀ i, 0 < w i) {q : σ → A}
    (hq : ∀ i, IsWeightedHomogeneous w (q i) (d i))
    [Module.Finite (ring q) (A)] [Module.Free (ring q) (A)] :
    series w (Ideal.span (Set.range q)) * (∏ i, factor (w i)) = ∏ i, factor (d i) := by
  have hs := by_sequence hw (fun i => isWeightedHomogeneous_X ℂ w i)
    (fun l hl => variable_regular l hl)
  rw [by_sequence hw hq (fun l hl => (regular_coordinates q l hl).toIsWeaklyRegular),
    mul_assoc,mul_comm (series w ⊥),← hs]
  have hone := originIdeal_series hw
  unfold originIdeal at hone
  rw [hone,mul_one]

end XXZ.Step37.WeightedMap.Graded
