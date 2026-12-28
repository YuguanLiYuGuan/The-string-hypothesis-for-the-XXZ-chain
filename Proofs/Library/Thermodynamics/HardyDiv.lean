import XXZ.PhaseFourHardyRotation

/-! Divisibility by the pullback of the quotient parameter on the
space of invariant sections. -/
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

variable {a : T} {d : ℕ}

theorem gen_positive (a : T) {R : ℝ} (hR : 0 < R)
    {V : ℂ → F →L[ℂ] F} (ha : AnalyticOnNhd ℂ V (Metric.closedBall 0 R))
    (hz : V 0 = 1) {x : Loop F} (hx : x ∈ positive) :
    generator a (symbol hR ha) x ∈ positive ∧ coef 0 (generator a (symbol hR ha) x) = coef 0 x := by
  change rot (-a) (times _ x) ∈ positive ∧ coef 0 (rot (-a) (times _ x)) = _
  constructor
  · rw [mem_positive]
    intro k hk
    rw [coef_rot,(mem_positive _).mp (pos_times hR ha hx) k hk,smul_zero]
  · rw [coef_rot,const_times hR ha hx,hz,fourier_zero,one_smul]
    rfl

theorem divide_positive {V : C(T,F →L[ℂ] F)} (ha : IsPrimitiveRoot (fourier 1 a) d)
    (hV : ∀ x ∈ positive, coef 0 (generator a V x) = coef 0 x)
    (x : Loop F) (hx : x ∈ positive) (h0 : coef 0 x = 0) (h : generator a V x = x) :
    shift (-(d:ℤ)) x ∈ positive := by
  suffices ∀ m : ℕ, m ≤ d → shift (-(m:ℤ)) x ∈ positive from this _ le_rfl
  intro m
  induction m with
  | zero => simpa [shift_zero] using hx
  | succ m ih =>
    intro hm
    have hp := ih (by omega)
    have hz : coef 0 (shift (-(m:ℤ)) x) = 0 := by
      by_cases he : m=0
      · simpa [he,shift_zero] using h0
      have t := hV _ hp
      rw [gen_shift,h,map_smul,fourier_neg_arg,neg_neg,←pow_fourier] at t
      have t' : ((fourier 1 a)^m - 1) • coef 0 (shift (-(m:ℤ)) x) = 0 := by
        rw [sub_smul,one_smul,t,sub_self]
      exact (smul_eq_zero.mp t').resolve_left (sub_ne_zero.mpr
        (ha.pow_ne_one_of_pos_of_lt he (by omega)))
    rw [mem_positive]
    intro k hk
    rw [shift_coef]
    by_cases e : k = -1
    · rw [shift_coef] at hz
      rw [show k - -(↑(m+1:ℕ):ℤ) = 0 - -(m:ℤ) by omega]
      exact hz
    · have hneg := (mem_positive _).mp hp (k+1) (by omega)
      rw [shift_coef] at hneg
      rw [show k - -(↑(m+1:ℕ):ℤ) = k+1 - -(m:ℤ) by omega]
      exact hneg

end XXZ.Step65.Hardy
end
