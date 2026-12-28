import Bridge.LinesBasis

noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Complex
open Q.Generic.ABA.Limit.Negative (twist_length)

def flipField (per : Bool) (L : ℕ) (b : ℝ) : ℝ :=
  if per then b + Real.pi * L else -b

private theorem flip_B (t b d : ℝ) (v : ℂ) :
    (Ends.mk (Real.pi - t) (-b) (-d)).B (-v) = (Ends.mk t b d).B v := by
  have hs : Q.Generic.ABA.Limit.s 1 = sinh := by
    funext u
    rw [Q.Generic.ABA.Limit.s_ne one_ne_zero, inv_one, one_mul, one_mul]
  have hc : Q.Generic.ABA.Limit.c 1 = cosh := by
    funext u
    rw [Q.Generic.ABA.Limit.c, one_mul]
  have he : (Real.pi : ℂ) * I - I * t = I * ((Real.pi - t : ℝ) : ℂ) := by
    push_cast
    ring
  have hy := Q.Generic.ABA.Limit.Negative.hyperbolic
  have h := (hy.change_ends (I * t) (-v) b d).1
  rw [hs, hc, he, neg_neg] at h
  exact h

private theorem flip_r (t b d : ℝ) (v : ℂ) (s : ℕ) :
    (Ends.mk (Real.pi - t) (-b) (-d)).r (-v) s = (Ends.mk t b d).r v s := by
  unfold Ends.r
  refine Finset.prod_congr rfl ?_
  intro j _
  obtain ⟨σ, h⟩ := XXZ.StringsIX.Segment.int_shift (j : ℤ)
  rw [Int.cast_natCast] at h
  have hu : (Ends.mk (Real.pi - t) (-b) (-d)).u (-v) j =
      -((Ends.mk t b d).u v j) + j * (Real.pi : ℂ) * I := by
    simp only [Ends.u, Ends.η, ofReal_sub]
    ring
  have hn : -(Ends.mk (Real.pi - t) (-b) (-d)).u (-v) j =
      -(-((Ends.mk t b d).u v j)) + -(j * (Real.pi : ℂ) * I) := by
    rw [hu]
    ring
  rw [hn, hu, h.boundary, h.neg.boundary, flip_B, flip_B]

theorem flip_nonres {L k s : ℕ} (hks : k ≤ s) (per : Bool) (t b d : ℝ) :
    Nonresonant per L k s t b d ↔
      Nonresonant per L (s-k) s (Real.pi - t) (flipField per L b) (-d) := by
  cases per
  · change (∃ v : ℂ, v.re ≠ 0 ∧ (Ends.mk t b d).r v s ≠ 1) ↔
      ∃ v : ℂ, v.re ≠ 0 ∧ (Ends.mk (Real.pi - t) (-b) (-d)).r v s ≠ 1
    constructor
    · rintro ⟨v, hv, hr⟩
      exact ⟨-v, by rw [neg_re]; exact neg_ne_zero.mpr hv, by rwa [flip_r]⟩
    · rintro ⟨v, hv, hr⟩
      refine ⟨-v, by rw [neg_re]; exact neg_ne_zero.mpr hv, ?_⟩
      rw [← flip_r t b d (-v) s, neg_neg]
      exact hr
  · change (-1 : ℂ)^(k*L) / Q.twist b ^ s ≠ 1 ↔
      (-1 : ℂ)^((s-k)*L) / Q.twist (b + Real.pi * L) ^ s ≠ 1
    have hp : (-1 : ℂ)^(k*L) * ((-1 : ℂ)^L)^s = (-1 : ℂ)^((s-k)*L) := by
      rw [← pow_mul, Nat.mul_comm L s,
        show s*L = k*L + (s-k)*L by rw [← Nat.add_mul, Nat.add_sub_of_le hks],
        pow_add, ← mul_assoc, ← pow_two, pow_right_comm, neg_one_sq, one_pow, one_mul]
    have hz : ((-1 : ℂ)^L)^s ≠ 0 := pow_ne_zero _ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [twist_length, mul_pow, ← hp, mul_div_mul_right _ _ hz]

#print axioms flip_nonres
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
