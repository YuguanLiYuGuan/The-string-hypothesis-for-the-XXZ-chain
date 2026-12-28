import StringsIX.ThermoAffinity
import StringsIX.ThermoWords

/-! An arbitrarily rare block may be used to test strict convexity:
its probability, though small, is fixed when the volume tends to infinity. -/
noncomputable section
namespace XXZ.StringsIX.Thermo
open Finset
variable {p q : Law} {C : ℝ} {n : ℕ}

theorem Control.one_le (hp : Control p C) : 1 ≤ C := by
  have ht := hp.total 0
  rw [Fintype.sum_unique] at ht
  have hh (x : Word 0) : p 0 x = 1 := (congrArg (p 0) (Subsingleton.elim x _)).trans ht
  have h := hp.lo (i:=0) (j:=0) default default
  change p 0 default * p 0 default ≤ C * p 0 _ at h
  simpa only [hh, mul_one] using h

theorem one_event (hp : Control p C) {x : Word n} (hx : 0 < p n x)
    (hb : 4*C^3*C^3*q n x ≤ p n x) :
    ∃ A : Finset (Word n), ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      C^3*r ≤ event (p n) A ∧ C^3*event (q n) A ≤ r/4 := by
  classical
  have hc := hp.pos
  have hx' : p n x ≤ 1 := (single_le_sum (f := p n) (fun y _ => hp.nonneg n y)
    (mem_univ x)).trans_eq (hp.total n)
  refine ⟨{x},p n x / C^3,by positivity,?_,?_,?_⟩
  · rw [div_le_iff₀ (by positivity),one_mul]
    exact hx'.trans (one_le_pow₀ hp.one_le)
  · simp [event, mul_div_cancel₀ _ (pow_ne_zero 3 hc.ne')]
  · simp only [event, sum_singleton]
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),le_div_iff₀ (by positivity)]
    linarith

#print axioms one_event
end XXZ.StringsIX.Thermo
end
