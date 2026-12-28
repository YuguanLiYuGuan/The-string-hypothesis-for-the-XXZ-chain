import AnnalsGibbs.ClaudeTBABaxA
import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBATargetC

/-!
The roots of the Baxter polynomials of Lemma 2.1 in the three regimes (01_statement.tex, Section 1.2 and (1.3)).

φ(w) = w/2 for Δ = 1, sin(w/2) for Δ > 1 and sinh(w/2) for Δ < 1.  A nonzero function of the form of Lemma 2.1 in the sector M
is a constant times `Qline`, `Qcirc` or `Qplane` for a list of rM roots, r = 1 for periodic and r = 2 for open chains; the roots
at the ends record the losses of degree.  If Q(w̄) = conj Q(w), the list is invariant under conjugation, with multiplicity. -/

set_option linter.unusedSectionVars false

noncomputable section
open Set Filter Polynomial
open scoped Topology Real ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Bax
open Lim Seg Axis
open Ang (reflCyl)

/-! ### The three regimes -/

/-- Δ = 1: the coordinate is w itself. -/
theorem coord_line : Coord (R := OnePoint ℂ) (fun w a => a.elim 1 fun w' => (w - w') / 2) (fun a => a.elim none some) id
    fun _ => 1 where
  eq a := by
    induction a using OnePoint.rec with
    | infty => exact ⟨1, one_ne_zero, fun w => by simp [lin]⟩
    | coe w' => exact ⟨1/2, by norm_num, fun w => by simp [lin]; ring⟩
  surj o := by
    cases o with
    | none => exact ⟨OnePoint.infty, rfl⟩
    | some a => exact ⟨(a : OnePoint ℂ), rfl⟩
  onto z _ := ⟨z, rfl⟩
  ne _ := one_ne_zero

theorem trig_line : Trig id (fun _ => 1) id (fun _ => 1) (C (1/2) * X) 1 1 where
  sA w := by simp; ring
  cB w := by simp
  oD w := by simp
  dA := (natDegree_C_mul_le _ _).trans natDegree_X_le
  dB := by simp
  dD := by simp

/-- The coordinate e^{w'} of a root for Δ < 1; the ends Re w' = -∞, +∞ are 0, ∞. -/
def κP : ℂ ⊕ Bool → Option ℂ := Sum.elim (fun w' => some (Complex.exp w')) fun b => cond b none (some 0)

/-- The coordinate e^{iw'} of a root for Δ > 1; the ends Im w' = +∞, -∞ are 0, ∞. -/
def κC : ℂ ⊕ Bool → Option ℂ := Sum.elim (fun w' => some (Complex.exp (Complex.I * w'))) fun b => cond b (some 0) none

theorem sinh_half (w w' : ℂ) : Complex.sinh ((w - w') / 2) =
    (2 * Complex.exp (w'/2))⁻¹ * (Complex.exp (-(w/2)) * (Complex.exp w - Complex.exp w')) := by
  have h1 : Complex.exp w = Complex.exp (w/2) * Complex.exp (w/2) := by rw [← Complex.exp_add]; ring_nf
  have h2 : Complex.exp w' = Complex.exp (w'/2) * Complex.exp (w'/2) := by rw [← Complex.exp_add]; ring_nf
  have h3 := Complex.exp_ne_zero (w/2)
  have h4 := Complex.exp_ne_zero (w'/2)
  rw [Complex.sinh, show (w - w')/2 = w/2 - w'/2 by ring, show -(w/2 - w'/2) = w'/2 - w/2 by ring, Complex.exp_sub,
    Complex.exp_sub, h1, h2, Complex.exp_neg]
  field_simp

theorem coord_plane : Coord facP κP Complex.exp fun w => Complex.exp (-(w/2)) where
  eq a := by
    rcases a with w' | b
    · exact ⟨(2 * Complex.exp (w'/2))⁻¹, inv_ne_zero (mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)), fun w => sinh_half w w'⟩
    · refine ⟨1, one_ne_zero, fun w => ?_⟩
      cases b
      · simp only [facP, κP, Sum.elim_inr, Bool.cond_false, lin, Option.elim_some, sub_zero, one_mul, ← Complex.exp_add]
        ring_nf
      · simp only [facP, κP, Sum.elim_inr, Bool.cond_true, lin, Option.elim_none, mul_one, one_mul]
        ring_nf
  surj o := by
    cases o with
    | none => exact ⟨.inr true, rfl⟩
    | some a =>
      rcases eq_or_ne a 0 with rfl | h
      · exact ⟨.inr false, rfl⟩
      · exact ⟨.inl (Complex.log a), by simp [κP, Complex.exp_log h]⟩
  onto z hz := ⟨Complex.log z, Complex.exp_log hz⟩
  ne _ := Complex.exp_ne_zero _

theorem trig_plane : Trig Complex.sinh Complex.cosh Complex.exp (fun w => Complex.exp (-(w/2))) (C (1/2) * (X - C 1))
    (C (1/2) * (X + C 1)) X where
  sA w := by
    have h := sinh_half w 0
    rw [sub_zero] at h
    rw [h]
    simp; ring
  cB w := by
    have h1 : Complex.exp w = Complex.exp (w/2) * Complex.exp (w/2) := by rw [← Complex.exp_add]; ring_nf
    have h3 := Complex.exp_ne_zero (w/2)
    simp only [eval_mul, eval_C, eval_add, eval_X]
    rw [Complex.cosh, h1, Complex.exp_neg]
    field_simp
  oD w := by
    simp only [eval_X, ← Complex.exp_nat_mul, ← Complex.exp_add]
    rw [show ((2:ℕ):ℂ) * -(w/2) + w = 0 by push_cast; ring, Complex.exp_zero]
  dA := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le 1)
  dB := (natDegree_C_mul_le _ _).trans (natDegree_X_add_C 1).le
  dD := natDegree_X_le.trans one_le_two

theorem sin_half (w w' : ℂ) : Complex.sin ((w - w') / 2) = (2 * Complex.I * Complex.exp (Complex.I*w'/2))⁻¹ *
    (Complex.exp (-(Complex.I*w/2)) * (Complex.exp (Complex.I*w) - Complex.exp (Complex.I*w'))) := by
  have h := sinh_half (Complex.I*w) (Complex.I*w')
  have h1 : Complex.sinh ((Complex.I*w - Complex.I*w')/2) = Complex.sin ((w-w')/2) * Complex.I := by
    rw [← Complex.sinh_mul_I]; ring_nf
  rw [h1] at h
  have h2 : Complex.sin ((w-w')/2) = -(Complex.sin ((w-w')/2) * Complex.I * Complex.I) := by
    rw [mul_assoc, Complex.I_mul_I]; ring
  have h3 := Complex.exp_ne_zero (Complex.I*w'/2)
  rw [h2, h]
  field_simp
  rw [Complex.I_sq]; ring

theorem coord_circ : Coord facC κC (fun w => Complex.exp (Complex.I*w)) fun w => Complex.exp (-(Complex.I*w/2)) where
  eq a := by
    rcases a with w' | b
    · exact ⟨(2 * Complex.I * Complex.exp (Complex.I*w'/2))⁻¹,
        inv_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero) (Complex.exp_ne_zero _)), fun w => sin_half w w'⟩
    · refine ⟨1, one_ne_zero, fun w => ?_⟩
      cases b
      · simp only [facC, κC, Sum.elim_inr, Bool.cond_false, lin, Option.elim_none, mul_one, one_mul]
        ring_nf
      · simp only [facC, κC, Sum.elim_inr, Bool.cond_true, lin, Option.elim_some, sub_zero, one_mul, ← Complex.exp_add]
        ring_nf
  surj o := by
    cases o with
    | none => exact ⟨.inr false, rfl⟩
    | some a =>
      rcases eq_or_ne a 0 with rfl | h
      · exact ⟨.inr true, rfl⟩
      · refine ⟨.inl (-Complex.I * Complex.log a), ?_⟩
        simp only [κC, Sum.elim_inl]
        rw [show Complex.I * (-Complex.I * Complex.log a) = Complex.log a by
          linear_combination (-Complex.log a) * Complex.I_mul_I, Complex.exp_log h]
  onto z hz := ⟨-Complex.I * Complex.log z, by
    change Complex.exp _ = z
    rw [show Complex.I * (-Complex.I * Complex.log z) = Complex.log z by
      linear_combination (-Complex.log z) * Complex.I_mul_I, Complex.exp_log hz]⟩
  ne _ := Complex.exp_ne_zero _

theorem trig_circ : Trig Complex.sin Complex.cos (fun w => Complex.exp (Complex.I*w)) (fun w => Complex.exp (-(Complex.I*w/2)))
    (C ((2 * Complex.I)⁻¹) * (X - C 1)) (C (1/2) * (X + C 1)) X where
  sA w := by
    have h := sin_half w 0
    rw [sub_zero] at h
    rw [h]
    simp; ring
  cB w := by
    have h := trig_plane.cB (Complex.I*w)
    rw [show Complex.I*w/2 = w/2 * Complex.I by ring, Complex.cosh_mul_I] at h
    rw [h, show Complex.I*w/2 = w/2 * Complex.I by ring]
  oD w := trig_plane.oD (Complex.I*w)
  dA := (natDegree_C_mul_le _ _).trans (natDegree_X_sub_C_le 1)
  dB := (natDegree_C_mul_le _ _).trans (natDegree_X_add_C 1).le
  dD := natDegree_X_le.trans one_le_two

/-! ### Existence of the root lists and conjugation -/

/-- Δ = 1: the rM roots of a Baxter polynomial on the sphere, with multiplicity; the losses of degree are roots at infinity. -/
theorem roots_line (e : Ends) {M : ℕ} {q : Fin (M+1) → ℂ} (hq : poly id (fun _ => 1) q e ≠ 0) :
    ∃ (r : Fin (e.r * M) → OnePoint ℂ) (C : ℂ), C ≠ 0 ∧ ∀ w, poly id (fun _ => 1) q e w = C * Qline r w :=
  trig_line.exists_list coord_line e hq

/-- Δ > 1: the rM roots of a Baxter polynomial on the cylinder with its two ends, with multiplicity. -/
theorem roots_circ (e : Ends) {M : ℕ} {q : Fin (M+1) → ℂ} (hq : poly Complex.sin Complex.cos q e ≠ 0) :
    ∃ (r : Fin (e.r * M) → ℂ ⊕ Bool) (C : ℂ), C ≠ 0 ∧ ∀ w, poly Complex.sin Complex.cos q e w = C * Qcirc r w :=
  trig_circ.exists_list coord_circ e hq

/-- Δ < 1: the rM roots of a Baxter polynomial on the cylinder with its two ends, with multiplicity. -/
theorem roots_plane (e : Ends) {M : ℕ} {q : Fin (M+1) → ℂ} (hq : poly Complex.sinh Complex.cosh q e ≠ 0) :
    ∃ (r : Fin (e.r * M) → ℂ ⊕ Bool) (C : ℂ), C ≠ 0 ∧ ∀ w, poly Complex.sinh Complex.cosh q e w = C * Qplane r w :=
  trig_plane.exists_list coord_plane e hq

section Conj
variable {n : ℕ} {F : ℂ → ℂ} {C : ℂ}

/-- Δ = 1: the roots of a real Baxter polynomial are invariant under conjugation, with multiplicity. -/
theorem conj_line (hF : ∀ w, F (conj w) = conj (F w)) {r : Fin n → OnePoint ℂ} (hC : C ≠ 0) (h : ∀ w, F w = C * Qline r w) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, r (σ i) = OnePoint.map (starRingEnd ℂ) (r i) := by
  obtain ⟨σ, hσ⟩ := coord_line.conj_perm (cj := OnePoint.map (starRingEnd ℂ)) (fun w a => by
    induction a using OnePoint.rec with
    | infty => simp
    | coe w' => simp [map_ofNat]) hF hC h
  refine ⟨σ, fun i => ?_⟩
  have h1 : ∀ a b : OnePoint ℂ, a.elim none some = b.elim none some → a = b := by
    intro a b h
    induction a using OnePoint.rec <;> induction b using OnePoint.rec
    · rfl
    · exact absurd h (by simp)
    · exact absurd h (by simp)
    · exact congrArg _ (Option.some.inj h)
  exact h1 _ _ (hσ i)

/-- Equal coordinates give the same point of the cylinder ℝ × ℝ/2πℤ. -/
theorem κP_cyl {a b : ℂ ⊕ Bool} (h : κP a = κP b) : cylP a = cylP b := by
  rcases a with a | a <;> rcases b with b | b
  · have h1 : Complex.exp a = Complex.exp b := Option.some.inj h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : a.re = b.re := by rw [hn]; simp
    have h3 : a.im = b.im + n * (2 * π) := by rw [hn]; simp
    change (Sum.inl (((a.im : ℝ) : Circ), a.re) : Cyl) = Sum.inl (((b.im : ℝ) : Circ), b.re)
    have h4 : (((b.im + n * (2 * π) : ℝ)) : Circ) = ((b.im : ℝ) : Circ) := by
      have h5 : ((n * (2 * π) : ℝ) : Circ) = 0 := (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨n, by simp⟩
      rw [AddCircle.coe_add, h5, add_zero]
    rw [h2, h3, h4]
  · cases b
    · exact absurd (Option.some.inj h) (Complex.exp_ne_zero _)
    · exact absurd h (by simp [κP])
  · cases a
    · exact absurd (Option.some.inj h).symm (Complex.exp_ne_zero _)
    · exact absurd h (by simp [κP])
  · cases a <;> cases b <;> first | rfl | exact absurd h (by simp [κP])

/-- Conjugation of the lifts, Δ < 1: the ends are fixed. -/
def cjP : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map conj id

/-- Conjugation of the lifts, Δ > 1: the ends are exchanged. -/
def cjC : ℂ ⊕ Bool → ℂ ⊕ Bool := Sum.map conj (!·)

/-- Δ < 1: the roots of a real Baxter polynomial are invariant under conjugation on the cylinder, with multiplicity. -/
theorem conj_plane (hF : ∀ w, F (conj w) = conj (F w)) {r : Fin n → ℂ ⊕ Bool} (hC : C ≠ 0) (h : ∀ w, F w = C * Qplane r w) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i)) := by
  obtain ⟨σ, hσ⟩ := coord_plane.conj_perm (cj := cjP) (fun w a => by
    rcases a with w' | b
    · change Complex.sinh ((conj w - conj w') / 2) = conj (Complex.sinh ((w - w') / 2))
      rw [← Complex.sinh_conj]; simp [map_ofNat]
    · cases b
      · change Complex.exp (1 * (conj w / 2)) = conj (Complex.exp (1 * (w / 2)))
        rw [← Complex.exp_conj]; simp [map_ofNat]
      · change Complex.exp (-1 * (conj w / 2)) = conj (Complex.exp (-1 * (w / 2)))
        rw [← Complex.exp_conj]; simp [map_ofNat]) hF hC h
  refine ⟨σ, fun i => (κP_cyl (hσ i)).trans ?_⟩
  rcases r i with w' | b
  · change (Sum.inl ((((conj w').im : ℝ) : Circ), (conj w').re) : Cyl) = Sum.inl (-((w'.im : ℝ) : Circ), w'.re)
    rw [Complex.conj_im, Complex.conj_re, AddCircle.coe_neg]
  · rfl

/-- Equal coordinates give the same point of the cylinder ℝ/2πℤ × ℝ. -/
theorem κC_cyl {a b : ℂ ⊕ Bool} (h : κC a = κC b) : cyl a = cyl b := by
  rcases a with a | a <;> rcases b with b | b
  · have h1 : Complex.exp (Complex.I * a) = Complex.exp (Complex.I * b) := Option.some.inj h
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
    have h2 : a.im = b.im := by
      have := congrArg Complex.re hn
      simpa using this
    have h3 : a.re = b.re + n * (2 * π) := by
      have := congrArg Complex.im hn
      simpa using this
    change (Sum.inl (((a.re : ℝ) : Circ), a.im) : Cyl) = Sum.inl (((b.re : ℝ) : Circ), b.im)
    have h4 : (((b.re + n * (2 * π) : ℝ)) : Circ) = ((b.re : ℝ) : Circ) := by
      have h5 : ((n * (2 * π) : ℝ) : Circ) = 0 := (AddCircle.coe_eq_zero_iff (2*π)).2 ⟨n, by simp⟩
      rw [AddCircle.coe_add, h5, add_zero]
    rw [h2, h3, h4]
  · cases b
    · exact absurd h (by simp [κC])
    · exact absurd (Option.some.inj h) (Complex.exp_ne_zero _)
  · cases a
    · exact absurd h (by simp [κC])
    · exact absurd (Option.some.inj h).symm (Complex.exp_ne_zero _)
  · cases a <;> cases b <;> first | rfl | exact absurd h (by simp [κC])

/-- Δ > 1: the roots of a real Baxter polynomial are invariant under conjugation on the cylinder, with multiplicity; the two ends
are exchanged. -/
theorem conj_circ (hF : ∀ w, F (conj w) = conj (F w)) {r : Fin n → ℂ ⊕ Bool} (hC : C ≠ 0) (h : ∀ w, F w = C * Qcirc r w) :
    ∃ σ : Equiv.Perm (Fin n), ∀ i, cyl (r (σ i)) = conjCyl (cyl (r i)) := by
  obtain ⟨σ, hσ⟩ := coord_circ.conj_perm (cj := cjC) (fun w a => by
    rcases a with w' | b
    · change Complex.sin ((conj w - conj w') / 2) = conj (Complex.sin ((w - w') / 2))
      rw [← Complex.sin_conj]; simp [map_ofNat]
    · cases b
      · change Complex.exp (1 * (Complex.I * conj w / 2)) = conj (Complex.exp (-1 * (Complex.I * w / 2)))
        rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]; ring
      · change Complex.exp (-1 * (Complex.I * conj w / 2)) = conj (Complex.exp (1 * (Complex.I * w / 2)))
        rw [← Complex.exp_conj]; congr 1; simp [map_ofNat]; ring) hF hC h
  refine ⟨σ, fun i => (κC_cyl (hσ i)).trans ?_⟩
  rcases r i with w' | b
  · change (Sum.inl ((((conj w').re : ℝ) : Circ), (conj w').im) : Cyl) = Sum.inl (((w'.re : ℝ) : Circ), -w'.im)
    rw [Complex.conj_im, Complex.conj_re]
  · rfl
end Conj

#print axioms roots_line
#print axioms roots_circ
#print axioms roots_plane
#print axioms conj_line
#print axioms conj_circ
#print axioms conj_plane

end XXZ.AnnalsGibbs.TBA.Bax
end
