import StringsIX.FlipIXStep

/-! §2, eq:negtau in the physical spin coordinates. The periodic sign
acts on the column word, and is therefore scalar on each particle sector.
Both conventions for the order of an open transfer matrix are included. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
open Matrix Complex Finset Step33.WallCount Gibbs.Bond.FlipIX
open scoped ComplexConjugate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1000000
variable {L M : ℕ} {z Ω : ℂ} {l : List (Fin L)}

abbrev down (L : ℕ) := (List.finRange L).reverse

def Related (l : List (Fin L)) (z Ω η u : ℂ) (j k : ℕ) : Prop :=
  ∀ (a d : Bool) (r t : Finset (Fin L)),
    row l z (Ω-η) (-u) a d r t = edge j a r * edge k d t * row l z η u a d r t

variable {η u : ℂ} {j k : ℕ}

theorem Period.rows (h : Period z Ω) (L : ℕ) (η u : ℂ) :
    Related (down L) z Ω η u L 0 := by
  intro a d r t
  simpa only [List.length_reverse,List.length_finRange] using
    h.row_entry (descends_range L) η u a d r t

theorem Related.rev (g : Related l z Ω η u j k) :
    Related l.reverse z Ω η u k j := by
  intro a d r t
  rw [row_reverse,g d a t r,row_reverse,mul_comm (edge j d t)]

theorem Related.inner (g : Related l z Ω η u j k) (a d : Bool)
    (r t : Finset (Fin L)) :
    (row l z (Ω-η) (-u) a d * row l.reverse z (Ω-η) (-u) d a) r t =
      cut j r * cut j t * (row l z η u a d * row l.reverse z η u d a) r t := by
  have he : edge j a r * edge j a t = cut j r * cut j t := by
    rw [edge,edge,mul_mul_mul_comm,colour_sq,one_mul]
  rw [Matrix.mul_apply,Matrix.mul_apply,mul_sum,←he]
  refine sum_congr rfl fun v _ => ?_
  rw [g a d r v,g.rev d a v t]
  exact cancel _ _ _ _ _ (edge_sq _ _ _)

theorem Period.diag_entry (h : Period z Ω) (g : Related l z Ω η u j k) (q : ℂ)
    (a : Bool) (r t : Finset (Fin L)) :
    diag l z (Ω-η) (-q) (-u) a r t =
      cut j r * cut j t * diag l z η q u a r t := by
  simp only [diag,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,h.inner,g.inner]
  ring

theorem Period.open_entry (h : Period z Ω) (g : Related l z Ω η u j k) (p q : ℂ)
    (r t : Finset (Fin L)) :
    opFull l z (Ω-η) (-p) (-q) (-u) r t =
      -(cut j r * cut j t * opFull l z η p q u r t) := by
  obtain ⟨ha,hb⟩ := h.outer_pair p u η
  simp only [opFull,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,ha,hb,h.diag_entry g]
  ring

theorem Period.periodic_entry (h : Period z Ω) (η u : ℂ) (φ : ℝ)
    (r t : Finset (Fin L)) :
    perFull (down L) z (Ω-η) (twist (φ+Real.pi*L)) (-u) r t =
      (-1:ℂ)^t.card * (Gibbs.Bond.FlipIX.sign (bits L r) * Gibbs.Bond.FlipIX.sign (bits L t) *
        perFull (down L) z η (twist φ) u r t) := by
  have e (a : Bool) := (h.rows L η u) a a r t
  have ht : (-1:ℂ)^L * (-1)^L = 1 := colour_sq L true
  simp only [perFull,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,twist_length,
    e,edge,cut_last,cut_first,colour,Bool.false_eq_true,ite_false,ite_true,pow_zero]
  linear_combination ((twist φ) * Gibbs.Bond.FlipIX.sign (bits L r) * ((-1:ℂ)^t.card * Gibbs.Bond.FlipIX.sign (bits L t)) *
    row (down L) z η u true true r t) * ht

theorem Period.periodic_sector (h : Period z Ω) (η u : ℂ) (φ : ℝ)
    (r t : Sector L M) :
    per M (down L) z (Ω-η) (twist (φ+Real.pi*L)) (-u) r t =
      (-1:ℂ)^M * (Gibbs.Bond.FlipIX.sign (bits L r.val) * Gibbs.Bond.FlipIX.sign (bits L t.val) *
        per M (down L) z η (twist φ) u r t) := by
  have he := h.periodic_entry η u φ r.val t.val
  rw [t.property] at he
  exact he

theorem Period.periodic_physical (h : Period z Ω) (η u : ℂ) (φ : ℝ) (L M : ℕ) :
    spinMatrix (perFull (down L) z (Ω-η) (twist (φ+Real.pi*L)) (-u)) * Gibbs.sector L M =
      (-1:ℂ)^M • (V L * spinMatrix (perFull (down L) z η (twist φ) u) * V L *
        Gibbs.sector L M) := by
  ext x y
  obtain ⟨r,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [←alternating_apply,Matrix.smul_apply,Gibbs.sector,Matrix.mul_diagonal,
    Matrix.mul_diagonal,alternating_entry,spinMatrix_apply,spinMatrix_apply,
    h.periodic_entry,numberDown_bits,smul_eq_mul]
  split
  next e =>
    rw [e]
    ring
  simp

theorem Period.open_physical (h : Period z Ω) (η u p q : ℂ)
    (hl : l = down L ∨ l = List.finRange L) :
    spinMatrix (opFull l z (Ω-η) (-p) (-q) (-u)) =
      -(V L * spinMatrix (opFull l z η p q u) * V L) := by
  ext x y
  obtain ⟨r,rfl⟩ := (bits L).surjective x
  obtain ⟨t,rfl⟩ := (bits L).surjective y
  rw [←alternating_apply,Matrix.neg_apply,alternating_entry,spinMatrix_apply,spinMatrix_apply]
  rcases hl with rfl|rfl
  · rw [h.open_entry (h.rows L η u),cut_last,cut_last]
    ring
  have g : Related (List.finRange L) z Ω η u 0 L := by
    simpa only [down,List.reverse_reverse] using (h.rows L η u).rev
  rw [h.open_entry g,cut_first,cut_first]
  by_cases e : r.card = t.card
  · rw [e,mul_mul_mul_comm ((-1:ℂ)^t.card),
      show (-1:ℂ)^t.card * (-1)^t.card = 1 from colour_sq t.card true,one_mul]
    ring
  simp [opFull,diag_off _ _ _ _ _ _ _ _ e]

theorem Period.open_fields (h : Period z Ω) (η u : ℂ) (gPlus gMinus : ℝ)
    (hl : l = down L ∨ l = List.finRange L) :
    spinMatrix (opFull l z (Ω-η) (Negative.coefficient z (Ω-η) (-gPlus))
      (Negative.coefficient z (Ω-η) (-gMinus)) (-u)) =
      -(V L * spinMatrix (opFull l z η (Negative.coefficient z η gPlus)
        (Negative.coefficient z η gMinus) u) * V L) := by
  rw [h.coefficient,h.coefficient,h.open_physical _ _ _ _ hl]

#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.rows
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Related.rev
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Related.inner
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.diag_entry
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_entry
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_entry
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_sector
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.periodic_physical
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_physical
#print axioms XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative.Period.open_fields
end XXZ.AnnalsGibbs.Q.Generic.ABA.Limit.Negative
end
