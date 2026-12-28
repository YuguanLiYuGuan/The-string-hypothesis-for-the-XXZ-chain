import XXZ.PhaseFourGAngleNodeRows

/-! Step 69, step69_sum_alt.md §§3–5. The entries in a row of the
symmetric double sum are the values and first derivatives used in
the scattering recursion. We omit the derivative of the row weight,
which is only needed internally in the cancellation lemma. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.StringAngles

structure Entry where
  D : ℝ
  D' : ℝ
  t : ℝ
  t' : ℝ
  r : ℝ
  b : ℝ

def entryFor (α : ℝ) (w : DetRow) (a y r : ℝ) : Entry :=
  ⟨D α w a 0, D₁ α w a, sinh (residue α w*a), -(w.len:ℝ)*cosh (residue α w*a), r,
    orientation (residue α w)*sinh (y - |residue α w| * a)⟩

def actualEntry (α : ℝ) (s : ℕ) (z : ℝ) (i : ℕ) : Entry :=
  entryFor α (rationalRow α s i) (s/π*z) (s*z)
    (sinh (s*z)*rationalTransform α s i (s/π*z))

def recursionEntry (q : ScatteringPair) (s : ℕ) (z r : ℝ) : Entry :=
  ⟨q.D 0,deriv q.D 0,q.σ*sinh (q.A*z),-(q.u:ℝ)*cosh (q.A*z),r,
    q.σ*sinh (s*z-q.A*z)⟩

def ordinaryEntry (q : ScatteringPair) (s : ℕ) (z : ℝ) :=
  recursionEntry q s z (scatteringWeight q.u q.v (q.A*z) (q.B*z))

variable {α z r : ℝ} {s i : ℕ} {q : ScatteringPair} {w : Pair}

theorem entryFor_eq (h : q.Valid s z) (hz : 0 < z) {t : DetRow}
    (hu : t.len = q.u) (hd : nodeSum α t.len t.phase (s/π*z) = q.D)
    (he : residue α t * (s/π*z) = q.σ*(q.A*z)) (r : ℝ) :
    entryFor α t (s/π*z) (s*z) r = recursionEntry q s z r := by
  have hs : 0 < (s:ℝ) := by
    have h₀ := h.hu
    have h₁ := h.hb
    have h₂ := h.sum
    exact Nat.cast_pos.mpr ((Nat.mul_pos h₀ h₁).trans_le (Nat.le_add_right _ _ |>.trans_eq h₂))
  have ha := mul_pos (div_pos hs pi_pos) hz
  have hv := mul_pos (Nat.cast_pos.mpr h.ha) hz
  have hD : D α t (s/π*z) = q.D := funext fun x => (D_eq_nodeSum α t _ x).trans (congrFun hd x)
  have hD' := (D_deriv α t (s/π*z)).deriv
  rw [hD] at hD'
  have hσ := sq_eq_one_iff.mp h.sign
  have h₁ : orientation (residue α t) = q.σ := by
    unfold orientation
    rcases hσ with h1|h1 <;> rw [h1] at he
    · rw [one_mul] at he
      have hh := pos_of_mul_pos_left (hv.trans_eq he.symm) ha.le
      rw [ite_eq_left hh.le,h1]
    · rw [neg_mul,one_mul] at he
      have hh : residue α t < 0 := neg_of_mul_neg_left (he.trans_lt (neg_neg_of_pos hv)) ha.le
      rw [ite_eq_right (not_le.mpr hh),h1]
  have h₂ : |residue α t| * (s/π*z) = q.A*z := by
    rw [← abs_of_pos ha,← abs_mul,he,abs_mul,abs_of_pos hv]
    rcases hσ with h1|h1 <;> simp [h1]
  rw [entryFor,recursionEntry,hD,← hD',hu,h₁,h₂,he]
  rcases hσ with h1|h1 <;> simp [h1]

theorem stringTransform_scaled (u v s : ℕ) (A B z : ℝ) (hs : 0 < s) (hz : 0 < z) :
    sinh (s*z) * stringTransform u v A B (s/π*z) =
      scatteringWeight u v (s*A*z) (s*B*z) := by
  have hy := sinh_pos_iff.mpr (mul_pos (Nat.cast_pos.mpr hs) hz)
  rw [stringTransform,scatteringWeight,show π*(s/π*z) = s*z by field_simp,
    show π*A*(s/π*z) = s*A*z by field_simp,
    show π*(A-2*B)*(s/π*z) = s*A*z-2*(s*B*z) by field_simp,
    mul_div_cancel₀ _ hy.ne']

namespace Matches

theorem actual_left (m : Matches α s z w q) (hz : 0 < z)
    (hw : state α i = w) (hi : i < s) (h : q.B < q.A) :
    actualEntry α s z i = ordinaryEntry q s z := by
  have hq := m.order.mp h
  have ht : (rationalRow α s i).len = w.u := by
    simp only [rationalRow,ite_eq_left hi,ordinaryRow,hw,Pair.rowLength,ite_eq_left hq]
  have hp : (rationalRow α s i).phase = π*(1-w.m) := by
    simp only [rationalRow,ite_eq_left hi,ordinaryRow,hw,Pair.phase,ite_eq_left hq]
  rw [actualEntry,ordinaryEntry]
  have hr : sinh (s*z)*rationalTransform α s i (s/π*z) =
      scatteringWeight q.u q.v (q.A*z) (q.B*z) := by
    simp only [rationalTransform,ite_eq_left hi,ordinaryTransform,hw,ite_eq_left hq,
      stringTransform_scaled _ _ _ _ _ _ (by omega : 0 < s) hz,m.sizeU,m.sizeV,m.remA,m.remB]
  rw [hr]
  refine entryFor_eq m.valid hz (ht.trans m.sizeU.symm) ?_ ?_ _
  · rw [ht,hp,m.rowD]
  · rw [residue,argument,hp,ht,m.sign,m.remA,Pair.a]
    field_simp
    ring

theorem actual_right (m : Matches α s z w q) (hz : 0 < z)
    (hw : state α i = w) (hi : i < s) (h : q.A < q.B) :
    actualEntry α s z i = ordinaryEntry q.flip s z := by
  have hq := m.order'.mp h
  have ht : (rationalRow α s i).len = w.v := by
    simp only [rationalRow,ite_eq_left hi,ordinaryRow,hw,Pair.rowLength,ite_eq_right
      (not_lt.mpr hq.le)]
  have hp : (rationalRow α s i).phase = π*(1-w.n) := by
    simp only [rationalRow,ite_eq_left hi,ordinaryRow,hw,Pair.phase,ite_eq_right
      (not_lt.mpr hq.le)]
  rw [actualEntry,ordinaryEntry]
  have hr : sinh (s*z)*rationalTransform α s i (s/π*z) =
      scatteringWeight q.flip.u q.flip.v (q.flip.A*z) (q.flip.B*z) := by
    simp only [rationalTransform,ite_eq_left hi,ordinaryTransform,hw,ite_eq_right
      (not_lt.mpr hq.le),ite_eq_left hq,stringTransform_scaled _ _ _ _ _ _ (by omega : 0 < s) hz,
      ScatteringPair.flip,m.sizeU,m.sizeV,m.remA,m.remB]
  rw [hr]
  refine entryFor_eq m.valid.flip hz (ht.trans m.sizeV.symm) ?_ ?_ _
  · rw [ht,hp]
    exact m.rowE.symm
  · rw [residue,argument,hp,ht]
    simp only [ScatteringPair.flip,m.sign,m.remB,Pair.b]
    field_simp
    ring

theorem actual_tie (m : Matches α s z w q) (hw : state α i = w) (hi : i < s) (he : q.A = q.B) :
    (actualEntry α s z i).r = 0 := by
  have h : w.a α = w.b α := le_antisymm
    (not_lt.mp fun h => (ne_of_lt (m.order.mpr h)) he.symm)
    (not_lt.mp fun h => (ne_of_lt (m.order'.mpr h)) he)
  simp [actualEntry,entryFor,rationalTransform,hi,ordinaryTransform,hw,h]

theorem actual_end_left (m : Matches α s z w q) (hz : 0 < z)
    (hw : state α s = w) (he : q.A = q.B) :
    actualEntry α s z s = recursionEntry q s z (q.last.a * sinh z) := by
  have hs := m.spos
  have hv : 0 < (q.u:ℝ) := Nat.cast_pos.mpr m.valid.hu
  have hy := sinh_pos_iff.mpr (mul_pos hs hz)
  have hu : (q.u:ℝ)+q.v = s := by
    exact_mod_cast (show q.u+q.v = s by simpa [(m.valid.tie he).1,(m.valid.tie he).2] using m.valid.sum)
  have ht : (rationalRow α s s).len = w.u := by simp [rationalRow,hw,DetRow.terminal]
  have hp : (rationalRow α s s).phase = π*(1-w.m) := by simp [rationalRow,hw,DetRow.terminal]
  have hr : sinh (s*z)*rationalTransform α s s (s/π*z) = q.last.a*sinh z := by
    simp only [rationalTransform,lt_self_iff_false,ite_false,ite_true,hw,EndRows.a,
      ScatteringPair.last,show π*(s/π*z) = s*z by field_simp,mul_div_cancel_left₀ z hs.ne',
      mul_div_cancel₀ _ hy.ne',hu,← m.sizeV,← m.sizeU]
    ring
  rw [actualEntry,hr]
  refine entryFor_eq m.valid hz (ht.trans m.sizeU.symm) ?_ ?_ _
  · rw [ht,hp,m.rowD]
  · rw [residue,argument,hp,ht,m.sign,m.remA,Pair.a]
    field_simp
    ring

theorem actual_end_right (m : Matches α s z w q) (hz : 0 < z)
    (hw : state α s = w) (he : q.A = q.B) :
    actualEntry α s z (s+1) = recursionEntry q.flip s z (q.last.b * sinh z) := by
  have hs := m.spos
  have hy := sinh_pos_iff.mpr (mul_pos hs hz)
  have hu : (q.u:ℝ)+q.v = s := by
    exact_mod_cast (show q.u+q.v = s by simpa [(m.valid.tie he).1,(m.valid.tie he).2] using m.valid.sum)
  have ht : (rationalRow α s (s+1)).len = w.v := by simp [rationalRow,hw,DetRow.terminal]
  have hp : (rationalRow α s (s+1)).phase = π*(1-w.n) := by simp [rationalRow,hw,DetRow.terminal]
  have hr : sinh (s*z)*rationalTransform α s (s+1) (s/π*z) = q.last.b*sinh z := by
    simp only [rationalTransform,Nat.not_succ_lt_self,Nat.succ_ne_self,ite_false,ite_true,
      hw,EndRows.b,ScatteringPair.last,show π*(s/π*z) = s*z by field_simp,
      mul_div_cancel_left₀ z hs.ne',mul_div_cancel₀ _ hy.ne',hu,← m.sizeV,← m.sizeU]
    ring
  rw [actualEntry,hr]
  refine entryFor_eq m.valid.flip hz (ht.trans m.sizeV.symm) ?_ ?_ _
  · rw [ht,hp]
    exact m.rowE.symm
  · rw [residue,argument,hp,ht]
    simp only [ScatteringPair.flip,m.sign,m.remB,Pair.b]
    field_simp
    ring

end Matches
end XXZ.Step70.Angles.StringAngles
