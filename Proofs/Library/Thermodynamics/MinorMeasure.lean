import XXZ.PhaseFourMinorOutput
import XXZ.PhaseFourMinorString
import XXZ.PhaseFourDetGramMahler

/-! Step 70. Keep the string-length-dependent constant on the vanishing
term. The absolute bound on the unselected mass must be uniform in the
lengths. All logarithms in Control are in unscaled units. -/
noncomputable section
open Matrix Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Volume
open Angles
namespace Window.Chain
variable {n q b p a : ℕ} {A B δ C β ε : ℝ} {w : Window n q b p a} {c : w.Chain}

def Priced (c : w.Chain) (B C β ε v : ℝ) : Prop :=
  ∃ R U D S, c.Control R U D ε ∧
    (∀ i e, |w.shiftLog w.cost i e-S i e| ≤ ε) ∧
    (∑ i, c.tails U D i)/(n:ℝ)^2 ≤ C * β + ε/n ∧
    |c.value R S/(n:ℝ)^2 - v| ≤ ε/n ∧
    ∀ i, (4:ℝ)*c.rank i+3 ≤ B

theorem price (h : w.Geometry A B) (hB : 0 ≤ B) (hg : ∀ j, w.γ j ≠ 0) {v : ℝ}
    (hn : 0 < (n:ℝ)) (hε : 0 ≤ ε)
    (hp : Priced c B C β ε v) :
    |w.mainTerm/(n:ℝ)^2-v| ≤ C * β + (B+2)*(ε/n) := by
  obtain ⟨R,U,D,S,hc,hs,hd,hv,hk⟩ := hp
  have h₁ : |w.mainTerm - c.value R S| ≤
      n*(B*ε) + ∑ i, c.tails U D i := by
    rw [w.measured h.1 h.2.2.1 h.2.1 hg,value,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h₂ : ∑ _ : Fin q, B*ε = q*(B*ε) := by simp
    have hq : (q:ℝ) ≤ n := by exact_mod_cast (show q ≤ n by have := w.count; omega)
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right hq (mul_nonneg hB hε)) le_rfl)
    rw [←h₂,←Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => (hc.local_error h.1 h.2.2.1 i (hs i)).trans
      (add_le_add (mul_le_mul_of_nonneg_right (hk i) hε) le_rfl)
  refine (abs_sub_le _ (c.value R S/(n:ℝ)^2) _).trans ?_
  rw [←sub_div,abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)^2)]
  have hx := div_le_div_of_nonneg_right h₁ (sq_nonneg (n:ℝ))
  rw [add_div, show n*(B*ε)/(n:ℝ)^2=B*(ε/n) by field_simp] at hx
  linarith only [hx,hd,hv]

end Window.Chain
end XXZ.Step70.Volume
end
