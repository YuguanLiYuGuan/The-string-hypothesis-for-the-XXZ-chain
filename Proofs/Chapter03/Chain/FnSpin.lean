import FnSpinCenter

/-! Thermal §3.1 at 745498f1. Conditional variance at fixed bond records.

For a site with two empty records the centered occupation is orthogonal
to every function invariant under its flip. Subtracting this centered
occupation leaves the flip differences at all nonadjacent sites intact.
Iterating gives the bound directly for unnormalized weights. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original.UnrestrictedRecord
open Step61.Site.Fusion.Spin.Pass
variable {L : ℕ}

namespace SpinVariance

theorem orthogonal (b z Δ : ℝ) {B : Fin L → UnrestrictedRecord} {i : Fin L}
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (f : Bits L → ℝ) (hf : ∀ x, f (flip i x) = f x) :
    ∑ x, amplitude b z Δ x x B * centered b z Δ B i x * f x = 0 := by
  let g := fun x => amplitude b z Δ x x B * centered b z Δ B i x * f x
  have hg (x : Bits L) : g (flip i x) = -g x := by
    dsimp only [g]
    rw [centered_skew b z Δ hi x,hf,neg_mul]
  have hsum : (∑ x, g (flip i x)) = ∑ x, g x :=
    Equiv.sum_comp (Function.Involutive.toPerm (flip i) (flip_flip i)) g
  simp only [hg, Finset.sum_neg_distrib] at hsum
  change (∑ x, g x) = 0
  linarith

theorem split_square (b z Δ : ℝ) {B : Fin L → UnrestrictedRecord} {i : Fin L}
    (hi : records B i.val = vacuum ∧ records B (i.val+1) = vacuum)
    (f : Bits L → ℝ) (hf : ∀ x, f x - f (flip i x) = direction i x) :
    (∑ x, amplitude b z Δ x x B * f x ^ 2) =
      (∑ x, amplitude b z Δ x x B * centered b z Δ B i x ^ 2) +
        ∑ x, amplitude b z Δ x x B * (f x - centered b z Δ B i x)^2 := by
  have ho := orthogonal b z Δ hi (fun x => f x - centered b z Δ B i x)
    (fun x => by linarith [hf x,centered_diff b z Δ B i x])
  calc
    _ = (∑ x, amplitude b z Δ x x B * centered b z Δ B i x ^ 2) +
        (∑ x, amplitude b z Δ x x B * (f x - centered b z Δ B i x)^2) +
        2 * ∑ x, amplitude b z Δ x x B * centered b z Δ B i x *
          (f x - centered b z Δ B i x) := by
      rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [ho,mul_zero,add_zero]

theorem bound (b z Δ : ℝ) (B : Fin L → UnrestrictedRecord) (s : Finset (Fin L))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val + 1 ≠ j.val)
    (f : Bits L → ℝ) (hf : ∀ i ∈ s, ∀ x, f x - f (flip i x) = direction i x) :
    spinConstant b z Δ * (∑ i ∈ s, ∑ x : Bits L,
      if records B i.val = vacuum ∧ records B (i.val+1) = vacuum
        then amplitude b z Δ x x B else 0) ≤
      ∑ x, amplitude b z Δ x x B * (f x)^2 := by
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.sum_empty,mul_zero]
    exact Finset.sum_nonneg fun x _ =>
      mul_nonneg (spin_amplitude_nonneg b z Δ x B) (sq_nonneg _)
  | @insert i s his ih =>
    have hi : i ∈ insert i s := Finset.mem_insert_self ..
    have inc : ∀ j ∈ s, j ∈ insert i s := fun j hj => Finset.mem_insert_of_mem hj
    have hs' : ∀ j ∈ s, ∀ k ∈ s, j ≠ k → j.val + 1 ≠ k.val :=
      fun j hj k hk => hs j (inc j hj) k (inc k hk)
    rw [Finset.sum_insert his]
    by_cases he : records B i.val = vacuum ∧ records B (i.val+1) = vacuum
    · rw [mul_add,split_square b z Δ he f (hf i hi)]
      apply add_le_add
      · simp only [ite_eq_left he,Finset.mul_sum]
        exact Finset.sum_le_sum fun x _ => centered_bound b z Δ he x
      · apply ih hs' (fun x => f x - centered b z Δ B i x)
        intro j hj x
        have hn : i ≠ j := fun e => his (e.symm ▸ hj)
        have hj' := inc j hj
        rw [centered_other b z Δ B x hn (hs i hi j hj' hn) (hs j hj' i hi hn.symm)]
        linarith [hf j hj' x]
    · simp only [ite_eq_right he,Finset.sum_const_zero,zero_add]
      exact ih hs' f (fun j hj => hf j (inc j hj))

end SpinVariance

theorem spin_variance (b z Δ a : ℝ) (B : Fin L → UnrestrictedRecord) (s : Finset (Fin L))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → i.val + 1 ≠ j.val) :
    spinConstant b z Δ * (∑ i ∈ s, ∑ x : Bits L,
      if records B i.val = vacuum ∧ records B (i.val+1) = vacuum
        then amplitude b z Δ x x B else 0) ≤
      ∑ x : Bits L, amplitude b z Δ x x B * ((Bethe.numberDown x : ℝ) - a)^2 := by
  apply SpinVariance.bound b z Δ B s hs (fun x => (Bethe.numberDown x : ℝ) - a)
  intro i _ x
  rw [sub_sub_sub_cancel_right,SpinVariance.number_diff]

end XXZ.AnnalsGibbs.Original.UnrestrictedRecord
end
