import StringsIX.OpSegFinite

/-! The ratios Z and W are unchanged by common scalar multiples
of q and h after shifting the segment. This accommodates changes
of representative of the angle as well as of the starting edge. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion Finset
set_option maxHeartbeats 1000000

structure Translation (q h q' h' : ℕ → ℂ) (i D : ℕ) : Prop where
  coefficients : ∃ r c : ℂ, r ≠ 0 ∧ c ≠ 0 ∧
    ∀ j ≤ D+1, q (i+j) = r*q' j ∧ h (i+j) = c*h' j

variable {q h q' h' : ℕ → ℂ} {i D : ℕ}

theorem Translation.all (e : Translation q h q' h' i D) :
    A q h i (i+D) / h i = A q' h' 0 D / h' 0 ∧
    Z q h i (i+D) = Z q' h' 0 D ∧ W q h i (i+D) = W q' h' 0 D := by
  obtain ⟨r,c,hr,hc,he⟩ := e.coefficients
  have hf (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ D+1) :
      F q h (i+k) (i+l) = c * F q' h' k l := by
    rw [F,F,(he k (hkl.trans hl)).1,(he l hl).1,
      show Ico (i+k) (i+l) = Ico (k+i) (l+i) by rw [Nat.add_comm i k,Nat.add_comm i l],
      ← sum_Ico_add (fun j => h j / (q j * q (j+1))) k l i,Finset.mul_sum,
      Finset.mul_sum,Finset.mul_sum]
    refine sum_congr rfl fun j hj => ?_
    have hu := (mem_Ico.mp hj).2
    rw [(he j (by omega)).2,(he j (by omega)).1,Nat.add_assoc i j 1,(he (j+1) (by omega)).1,
      mul_mul_mul_comm r (q' k),mul_mul_mul_comm r (q' j),← mul_div_assoc,
      mul_assoc (r*r), mul_div_mul_left _ _ (mul_ne_zero hr hr)]
    ring
  have h0 := hf 0 D (Nat.zero_le _) (Nat.le_succ D)
  have hh := (he 0 (by omega)).2
  rw [Nat.add_zero] at hh h0
  have h1 := hf 1 (D+1) (by omega) le_rfl
  rw [← Nat.add_assoc] at h1
  refine ⟨by rw [A,A,h0,hh,mul_div_mul_left _ _ hc],?_⟩
  rw [Z,Z,W,W,A,A,B,B,h0,h1,hh,(he D (by omega)).2,(he D (by omega)).1,(he 1 (by omega)).1]
  constructor <;> rw [mul_mul_mul_comm c _ r,mul_mul_mul_comm c _ r,
    mul_div_mul_left _ _ (mul_ne_zero hc hr)]

theorem Translation.ratios (e : Translation q h q' h' i D) :
    Z q h i (i+D) = Z q' h' 0 D ∧ W q h i (i+D) = W q' h' 0 D :=
  e.all.2

#print axioms XXZ.StringsIX.Segment.Translation.all
#print axioms XXZ.StringsIX.Segment.Translation.ratios
end XXZ.StringsIX.Segment
end
