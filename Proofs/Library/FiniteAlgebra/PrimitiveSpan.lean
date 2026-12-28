import XXZ.PhaseThreePrimitiveClear

/-! Step 60, values §1. For the comparison, membership in the evaluated
order at all but finitely many rational q suffices. Neither a polynomial
change of basis nor an integral proportionality factor is an input. -/

noncomputable section
open Polynomial Matrix Filter
namespace XXZ.Step61.Fixed
open Step22 Step33 Step37

namespace Comparison
variable {n : ℕ} {a : OrderBasis n} {B : Family n}

theorem InSpan.proportional (h : InSpan a B) (hne : traceGram B ≠ 0) :
    ∃ k, Proportional a (scaled k B) := by
  classical
  obtain ⟨p,hp⟩ := exists_coordinates a
  let t := Finset.univ.sup (fun i => Finset.univ.sup fun u =>
    Finset.univ.sup fun v => (p i (Matrix.single u v 1)).natDegree)
  let m := Finset.univ.sup (fun f => Finset.univ.sup fun g =>
    (minor (matrices a) f g).natDegree)
  have ht (i u v) : (p i (Matrix.single u v 1)).natDegree ≤ t :=
    (Finset.le_sup (f := fun w => (p i (Matrix.single u w 1)).natDegree)
      (Finset.mem_univ v)).trans ((Finset.le_sup (f := fun z => Finset.univ.sup fun w =>
        (p i (Matrix.single z w 1)).natDegree) (Finset.mem_univ u)).trans
        (Finset.le_sup (f := fun j => Finset.univ.sup fun u =>
          Finset.univ.sup fun v => (p j (Matrix.single u v 1)).natDegree) (Finset.mem_univ i)))
  have hd (f g) : (minor (matrices a) f g).natDegree ≤ m * Fintype.card (Word n) := by
    have hc : 0 < Fintype.card (Word n) := by
      rw [sector_card]
      exact Nat.choose_pos (by omega)
    apply le_trans _ (Nat.le_mul_of_pos_right m hc)
    exact (Finset.le_sup (f := fun z => (minor (matrices a) f z).natDegree)
      (Finset.mem_univ g)).trans (Finset.le_sup (f := fun y => Finset.univ.sup fun z =>
        (minor (matrices a) y z).natDegree) (Finset.mem_univ f))
  have hm := minors_cleared hp ht h hd
  refine ⟨m+t, m * Fintype.card (Word n), (transition t p B).det, ?_, hd, hm⟩
  intro hz
  have e := trailingCoeff_traceGram (matrices a) (scaled (m+t) B) hd hm
  rw [trailingCoeff_scaled, hz, trailingCoeff_zero, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
  exact hne (trailingCoeff_eq_zero.mp (Int.cast_eq_zero.mp e))

theorem InSpan.trailing_eq (h : InSpan a B) (hne : traceGram B ≠ 0)
    (ha : PrimitiveCoordinates a) : ∃ t : ℤ, t ≠ 0 ∧
    ((traceGram B).trailingCoeff : ℚ) = (t : ℚ)^2 * (orderGram a).leadingCoeff := by
  obtain ⟨k,hk⟩ := h.proportional hne
  simpa only [trailingCoeff_scaled] using Comparison.trailing_eq ha hk

theorem InSpan.leading_le (h : InSpan a B) (hne : traceGram B ≠ 0)
    (ha : PrimitiveCoordinates a) :
    |((orderGram a).leadingCoeff : ℝ)| ≤ |((traceGram B).trailingCoeff : ℝ)| := by
  obtain ⟨k,hk⟩ := h.proportional hne
  simpa only [trailingCoeff_scaled] using Comparison.leading_le ha hk

end Comparison

def SpanBound : Prop :=
  ∃ C : ℝ, ∀ᶠ n in atTop, ∃ B : Comparison.Family n, traceGram B ≠ 0 ∧
    (∀ a : OrderBasis n, Comparison.InSpan a B) ∧
    Real.log |((traceGram B).trailingCoeff : ℝ)| ≤
      C * dimR n * lengthR n * Real.log (2 * lengthR n)

theorem SpanBound.comparison (h : SpanBound) : ComparisonBound := by
  obtain ⟨C,hC⟩ := h
  refine ⟨C, ?_⟩
  filter_upwards [hC] with n hn
  obtain ⟨B,hB,hs,hlog⟩ := hn
  intro a _ _
  obtain ⟨k,hk⟩ := (hs a).proportional hB
  exact ⟨Comparison.scaled k B, hk, by rw [Comparison.trailingCoeff_scaled]; exact hlog⟩

theorem SpanBound.orderLeading (h : SpanBound) : OrderLeadingBound :=
  h.comparison.orderLeading

end XXZ.Step61.Fixed
