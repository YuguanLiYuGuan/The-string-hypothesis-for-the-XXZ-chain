import XXZ.PhaseFourGAngle

/-! Step 69 §4. Uniform Lipschitz estimates for the individual summands. -/
noncomputable section
open Set Real Filter
open scoped Topology NNReal
namespace XXZ.Step70.Angles

/-- Along a fixed subtraction path, the two remainders have opposite slopes.
The equations allow a displacement of length t without changing the order
at earlier subtractions. The current pair is allowed to cross. -/
structure Move (R : ℝ) (u v : ℕ) (a b c d t : ℝ) : Prop where
  hu : 0 < u
  hv : 0 < v
  ha : a ≤ R
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : d ≤ R
  ht : 0 ≤ t
  inv : u * b + v * a = 1
  ac : a - c = u * t
  db : d - b = v * t

namespace Move

variable {R a b c d t : ℝ} {u v : ℕ} (h : Move R u v a b c d t)
include h

theorem ca : c ≤ a := sub_nonneg.mp (h.ac.symm ▸ mul_nonneg (Nat.cast_nonneg _) h.ht)
theorem bd : b ≤ d := sub_nonneg.mp (h.db.symm ▸ mul_nonneg (Nat.cast_nonneg _) h.ht)
theorem inv' : u * d + v * c = 1 := by
  linear_combination h.inv + (u:ℝ) * h.db - (v:ℝ) * h.ac

theorem flip : Move R v u d c b a t :=
  ⟨h.hv, h.hu, h.hd, h.hc, h.hb, h.ha, h.ht, by rw [add_comm, h.inv'], h.db, h.ac⟩

theorem step (hcd : d ≤ c) : Move R (u+v) v (a-b) b (c-d) d t := by
  refine ⟨by have := h.hu; omega, h.hv, (sub_le_self _ h.hb).trans h.ha, h.hb,
    sub_nonneg.mpr hcd, h.hd, h.ht, ?_, ?_, h.db⟩
  · push_cast
    linear_combination h.inv
  · push_cast
    linear_combination h.ac + h.db

/-- Split a segment at the tie. Both pieces are oriented toward the tie. -/
theorem cut (hab : b ≤ a) (hcd : c ≤ d) :
    ∃ q x y, x + y = t ∧ Move R u v a b q q x ∧ Move R v u d c q q y := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast h.hu
  have hv : 0 < (v:ℝ) := by exact_mod_cast h.hv
  let q := 1 / ((u:ℝ) + v)
  let x := (a-b) / ((u:ℝ) + v)
  let y := (d-c) / ((u:ℝ) + v)
  have hq : 0 ≤ q := by unfold q; positivity
  have hx : 0 ≤ x := div_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hy : 0 ≤ y := div_nonneg (sub_nonneg.mpr hcd) (by positivity)
  have eqx : a - q = u * x := by
    unfold q x
    field_simp
    linear_combination h.inv
  have eqy : d - q = v * y := by
    unfold q y
    field_simp
    linear_combination h.inv'
  have hqR : q ≤ R := (sub_nonneg.mp (eqx.symm ▸ mul_nonneg hu.le hx)).trans h.ha
  refine ⟨q, x, y, ?_, ⟨h.hu,h.hv,h.ha,h.hb,hq,hqR,hx,h.inv,eqx,?_⟩,
    ⟨h.hv,h.hu,h.hd,h.hc,hq,hqR,hy,h.flip.inv,eqy,?_⟩⟩
  · unfold x y
    field_simp
    linear_combination h.ac + h.db
  · unfold q x
    field_simp
    linear_combination -h.inv
  · unfold q y
    field_simp
    linear_combination -h.inv'

theorem D_bound {M : ℝ≥0} (hR : R < 1) (hM : LipschitzOnWith M dH (Icc 0 R))
    (hcd : d ≤ c) : |D a b - D c d| ≤ M * t := by
  let A := fun z : ℝ => a - u * z
  let B := fun z : ℝ => b + v * z
  let F := fun z => D (A z) (B z)
  let f := fun z => - (u:ℝ) * (dH (A z) - dH (A z - B z)) +
    (v:ℝ) * (dH (A z - B z) - dH (B z))
  have Haux (z : ℝ) (hz : z ∈ Icc 0 t) :
      A z ∈ Icc 0 R ∧ B z ∈ Icc 0 R ∧ B z ≤ A z := by
    have h1 := mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg (α := ℝ) u)
    have h2 := mul_le_mul_of_nonneg_left hz.2 (Nat.cast_nonneg (α := ℝ) v)
    have h3 := mul_nonneg (Nat.cast_nonneg (α := ℝ) u) hz.1
    have h4 := mul_nonneg (Nat.cast_nonneg (α := ℝ) v) hz.1
    unfold A B
    rw [mem_Icc, mem_Icc]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
    all_goals linarith only [h1,h2,h3,h4,h.ac,h.db,h.ha,h.hb,h.hc,h.hd,hcd]
  have hder (z : ℝ) (hz : z ∈ Icc 0 t) : HasDerivWithinAt F (f z) (Icc 0 t) z := by
    obtain ⟨hA,hB,hBA⟩ := Haux z hz
    have hA' : HasDerivAt A (-(u:ℝ)) z := by
      simpa [A] using ((hasDerivAt_id' z).const_mul (u:ℝ)).const_sub a
    have hB' : HasDerivAt B (v:ℝ) z := by
      simpa [B] using ((hasDerivAt_id' z).const_mul (v:ℝ)).const_add b
    have H1 := (hasDerivAt_H ⟨hA.1, hA.2.trans_lt hR⟩).comp z hA'
    have H2 := (hasDerivAt_H ⟨hB.1, hB.2.trans_lt hR⟩).comp z hB'
    have H3 := (hasDerivAt_H ⟨sub_nonneg.mpr hBA,
      (sub_le_self _ hB.1).trans_lt (hA.2.trans_lt hR)⟩).comp z (hA'.sub hB')
    apply HasDerivAt.hasDerivWithinAt
    convert (H1.sub H2).sub H3 using 1
    · rfl
    · simp only [f]
      ring
  have hbound (z : ℝ) (hz : z ∈ Icc 0 t) : ‖f z‖ ≤ (M:ℝ) := by
    obtain ⟨hA,hB,hBA⟩ := Haux z hz
    have hC : A z - B z ∈ Icc 0 R := ⟨sub_nonneg.mpr hBA, (sub_le_self _ hB.1).trans hA.2⟩
    have h1 := hM.dist_le_mul _ hA _ hC
    have h2 := hM.dist_le_mul _ hC _ hB
    rw [Real.dist_eq, Real.dist_eq, sub_sub_cancel, abs_of_nonneg hB.1] at h1
    rw [Real.dist_eq, Real.dist_eq] at h2
    have hh : |A z - B z - B z| ≤ A z := abs_le.mpr ⟨by linarith, by linarith [hB.1]⟩
    have h3 : (u:ℝ)*B z + v*A z = 1 := by
      unfold A B
      linear_combination h.inv
    rw [Real.norm_eq_abs]
    unfold f
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) u), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) v)]
    calc
      _ ≤ (u:ℝ) * (M * B z) + v * (M * A z) := add_le_add
        (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left hh M.coe_nonneg))
          (Nat.cast_nonneg _))
      _ = M := by linear_combination (M:ℝ) * h3
  have Ht := (convex_Icc 0 t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
    (left_mem_Icc.mpr h.ht) (right_mem_Icc.mpr h.ht)
  have hAt : A t = c := by unfold A; linarith only [h.ac]
  have hBt : B t = d := by unfold B; linarith only [h.db]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg h.ht, abs_sub_comm] at Ht
  simpa [F, hAt, hBt, show A 0 = a by simp [A], show B 0 = b by simp [B]] using Ht

private theorem glue {M : ℝ≥0} {n : ℕ}
    (hs : ∀ {u v : ℕ} {a b c d t : ℝ}, Move R u v a b c d t → d ≤ c →
      |term n u v a b - term n u v c d| ≤ 2 / ((u:ℝ) + v + n)^2 * M * t) :
    |term n u v a b - term n u v c d| ≤ 2 / ((u:ℝ) + v + n)^2 * M * t := by
  rcases le_total d c with he | he
  · exact hs h he
  rcases le_total a b with hf | hf
  · rw [term_swap n u v (h.hc.trans h.ca), term_swap n u v h.hc, abs_sub_comm,
      add_comm (u:ℝ) _]
    exact hs h.flip hf
  obtain ⟨q,x,y,hxy,hx,hy⟩ := h.cut hf he
  have h1 := hs hx le_rfl
  have h2 := hs hy le_rfl
  rw [term_tie n u v hx.hc, sub_zero] at h1
  rw [term_tie n v u hy.hc, sub_zero, add_comm (v:ℝ) _, term_swap n v u (h.hb.trans h.bd)] at h2
  rw [← hxy, mul_add]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

theorem term_bound {M : ℝ≥0} (hR : R < 1) (hM : LipschitzOnWith M dH (Icc 0 R))
    (n : ℕ) : |term n u v a b - term n u v c d| ≤ 2 / ((u:ℝ) + v + n)^2 * M * t := by
  induction n generalizing u v a b c d t with
  | zero =>
    apply h.glue
    intro u v a b c d t h he
    have hf := (h.bd.trans he).trans h.ca
    rw [term, term, ite_eq_left hf, ite_eq_left he, ← mul_sub, abs_mul, abs_of_pos (w_pos h.hu h.hv),
      Nat.cast_zero, add_zero, mul_assoc]
    exact mul_le_mul (w_bound h.hu h.hv) (h.D_bound hR hM he) (abs_nonneg _) (by positivity)
  | succ n ih =>
    apply h.glue
    intro u v a b c d t h he
    have hf := (h.bd.trans he).trans h.ca
    rw [term, term, ite_eq_left hf, ite_eq_left he]
    apply (ih (h.step he)).trans
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ M.coe_nonneg) h.ht
    have hu : 0 < (u:ℝ) := by exact_mod_cast h.hu
    have hv : 1 ≤ (v:ℝ) := by exact_mod_cast h.hv
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    push_cast
    linarith
end Move
end XXZ.Step70.Angles
