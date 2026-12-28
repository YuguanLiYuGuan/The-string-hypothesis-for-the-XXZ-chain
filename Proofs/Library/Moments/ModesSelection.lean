import Mathlib
import XXZ.Step34ModesGrid

/-! The selection rule holds even for accidental coincidences of free energies. -/
noncomputable section
open Finset Real
namespace XXZ.Step34.Modes

lemma sin_cross (h : ℕ) (x y : ℝ)
    (hm : (∑ r ∈ range h, cos (grid r (x-y))) = 0)
    (hp : (∑ r ∈ range h, cos (grid r (x+y))) = 0) :
    (∑ r ∈ range h, sin (grid r x) * sin (grid r y)) = 0 := by
  have prod (r : ℕ) : sin (grid r x) * sin (grid r y) =
      (cos (grid r (x-y)) - cos (grid r (x+y))) / 2 := by
    unfold grid
    rw [mul_sub, mul_add, cos_sub, cos_add]
    ring
  simp_rw [prod]
  rw [← sum_div, sum_sub_distrib, hm, hp]
  norm_num

lemma conserved (h : ℕ) {a b c d : ℝ}
    (ha : sin (h*a) = 0) (hb : sin (h*b) = 0) (hc : sin (h*c) = 0) (hd : sin (h*d) = 0)
    (e : cos a + cos b = cos c + cos d) (ac : cos a ≠ cos c) (ad : cos a ≠ cos d)
    (ne : cos a + cos b ≠ 0) :
    (∑ r ∈ range h, sin (grid r (a+b)) * sin (grid r (c+d))) = 0 := by
  apply sin_cross
  · exact grid_cos_sum _ _ (by simp [mul_add,mul_sub,sin_add,sin_sub,ha,hb,hc,hd])
      (nonresonant e ac ad ne)
  · apply grid_cos_sum _ _ (by simp [mul_add,sin_add,ha,hb,hc,hd])
    rw [show a+b+(c+d) = a+b-(-c + -d) by ring]
    exact nonresonant (by simpa using e) (by simpa using ac) (by simpa using ad) ne

lemma orth_linear (h : ℕ) (u v w : ℕ → ℝ) (a b c : ℝ)
    (hu : (∑ r ∈ range h, u r * w r) = 0)
    (hv : (∑ r ∈ range h, v r * w r) = 0) :
    (∑ r ∈ range h, a*(b*u r-c*v r)*w r) = 0 := by
  simp only [mul_assoc,sub_mul,← Finset.mul_sum,sum_sub_distrib,hu,hv,mul_zero,sub_self]

lemma minor_sin (h i j : ℕ) (hh : 0 < h) {c d : ℝ}
    (hc : sin (h*c) = 0) (hd : sin (h*d) = 0)
    (e : cos (phase h i) + cos (phase h j) = cos c + cos d)
    (ac : cos (phase h i) ≠ cos c) (ad : cos (phase h i) ≠ cos d)
    (ne : cos (phase h i) + cos (phase h j) ≠ 0) :
    (∑ r ∈ range h, minor h i j r * sin (grid r (c+d))) = 0 := by
  simp_rw [minor_grid]
  apply orth_linear
  · simp only [sub_eq_add_neg]
    exact conserved h (phase_sin _ _ hh) (by simp [phase_sin _ _ hh])
      hc hd (by simpa using e) ac ad (by simpa using ne)
  · exact conserved h (phase_sin _ _ hh) (phase_sin _ _ hh) hc hd e ac ad ne

lemma no_overlap (h i j k l : ℕ) (hh : 0 < h)
    (e : cos (phase h i) + cos (phase h j) = cos (phase h k) + cos (phase h l))
    (ac : cos (phase h i) ≠ cos (phase h k)) (ad : cos (phase h i) ≠ cos (phase h l))
    (ne : cos (phase h i) + cos (phase h j) ≠ 0) :
    (∑ r ∈ range h, minor h i j r * minor h k l r) = 0 := by
  have swap (r : ℕ) : minor h i j r * minor h k l r = minor h k l r * minor h i j r :=
    mul_comm _ _
  simp_rw [swap, minor_grid h k l]
  apply orth_linear
  · simpa only [sub_eq_add_neg, mul_comm] using
      (minor_sin h i j hh (c := phase h k) (d := -phase h l)
        (phase_sin _ _ hh) (by simp [phase_sin _ _ hh]) (by simpa using e)
        ac (by simpa using ad) ne)
  · simpa only [mul_comm] using
      (minor_sin h i j hh (phase_sin h k hh) (phase_sin h l hh) e ac ad ne)

/-- Equal-energy disjoint replacements can couple only between two opposite
pairs. In fact it suffices that the first index be absent from the second pair. -/
theorem selection {h i j k l : ℕ}
    (hi : 0 < i) (ih : i < h) (hj : 0 < j) (jh : j < h)
    (hk : 0 < k) (kh : k < h) (hl : 0 < l) (lh : l < h)
    (ik : i ≠ k) (il : i ≠ l)
    (e : cos (phase h i) + cos (phase h j) = cos (phase h k) + cos (phase h l))
    (coupled : (∑ r ∈ range h, minor h i j r * minor h k l r) ≠ 0) :
    i+j=h ∧ k+l=h := by
  have ez : cos (phase h i) + cos (phase h j) = 0 := by
    by_contra hn
    exact coupled (no_overlap h i j k l (by omega) e
      (fun he => ik (cos_phase_inj hi ih hk kh he))
      (fun he => il (cos_phase_inj hi ih hl lh he)) hn)
  exact ⟨sum_opp hi ih hj jh ez, sum_opp hk kh hl lh (e.symm.trans ez)⟩

end XXZ.Step34.Modes
