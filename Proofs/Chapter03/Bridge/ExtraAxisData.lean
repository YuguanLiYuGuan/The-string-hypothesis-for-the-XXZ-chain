import Bridge.ExtraAxisFusion

/-!
(3.22) for the column with n temperature pairs and one extra pair, for every weight of the model.

The extra pair has the dimension m + 1, the real centre x₀ and the displacement λ_1; the temperature pairs have the displacements
λ_2, …, λ_{n+1}.  `pairT` are the fused eigenvalues 𝒯_D(λ; y) on an eigenline `PairLine`, `pairR` the reduced ones.  The zeros of
the factors removed in (3.22) are zeros of φ = s(·/2) up to imaginary shifts and shifts by λ_ν/2.  If the zeros of the extra pair
are apart from those of the temperature pairs (`Apart`), then (3.24) gives entire quotients for small λ (`pair_quotient`).
`pairR_spec` is (3.22) with both kinds of factors.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open StringsIX.QtmClose.Expansion
open AxisPair
open Column (Qs two remP)
open ExtraPair (lastFirst lastFirst_last lastFirst_castSucc two_diff reduced_all)

local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

/-! ### The zeros of the removed factors -/

section Zeros
variable {φ : ℂ → ℂ} {η : ℂ} {n : ℕ}

theorem Qs_zero_re (hη : η.re = 0) {l : ℕ} {w : ℂ} (h : Qs φ η l w = 0) : ∃ v, φ v = 0 ∧ v.re = w.re := by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
  refine ⟨_, hi, ?_⟩
  have e : ((l:ℂ) - 1 - 2 * (i:ℂ)) = (((l:ℝ) - 1 - 2 * (i:ℝ) : ℝ) : ℂ) := by push_cast; ring
  rw [Complex.add_re, e, Complex.re_ofReal_mul, hη, mul_zero, add_zero]

theorem two_zero_re (hη : η.re = 0) {l : ℕ} {w lam : ℂ} (h : two η (Qs φ η l) w lam = 0) :
    ∃ v, φ v = 0 ∧ |v.re - w.re| ≤ ‖lam‖/2 := by
  have h2 : |(lam/2).re| ≤ ‖lam‖/2 := by
    rw [Complex.div_ofNat_re, abs_div, abs_two]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm lam) zero_le_two
  rcases mul_eq_zero.1 h with h | h
  · obtain ⟨v, v1, v2⟩ := Qs_zero_re hη h
    refine ⟨v, v1, ?_⟩
    rwa [v2, Complex.add_re, Complex.add_re, hη, zero_add, add_sub_cancel_left]
  · obtain ⟨v, v1, v2⟩ := Qs_zero_re hη h
    refine ⟨v, v1, ?_⟩
    rwa [v2, Complex.sub_re, Complex.add_re, hη, zero_add, sub_sub_cancel_left, abs_neg]

/-- The real part of the difference of two zeros of φ is at a distance at least δ from x₀. -/
def Apart (φ : ℂ → ℂ) (x₀ δ : ℝ) : Prop := ∀ v w : ℂ, φ v = 0 → φ w = 0 → δ ≤ |x₀ - (v.re - w.re)|

/-- For small displacements the factors of the extra pair and those of the temperature pairs have no common zeros. -/
theorem pair_disjoint (hη : η.re = 0) {x₀ δ : ℝ} (ha : Apart φ x₀ δ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < δ) {l l' r : ℕ}
    {y : ℂ} (h : two η (Qs φ η l) (x₀ - y) (lam 0) = 0) : (∏ i : Fin n, two η (Qs φ η l') (0 - (y + r * η)) (lam i.succ)) ≠ 0 :=
    fun h3 => by
  obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h3
  obtain ⟨v, v1, v2⟩ := two_zero_re hη h
  obtain ⟨w, w1, w2⟩ := two_zero_re hη hi
  have h6 := norm_le_pi_norm lam 0
  have h7 := norm_le_pi_norm lam i.succ
  have e1 : (0 - (y + r * η)).re = -y.re := by
    rw [Complex.sub_re, Complex.add_re, Complex.zero_re, ← Complex.ofReal_natCast, Complex.re_ofReal_mul, hη]; ring
  rw [Complex.sub_re, Complex.ofReal_re] at v2
  rw [e1] at w2
  have h8 := ha v w v1 w1
  have h9 := abs_le.1 v2
  have h10 := abs_le.1 w2
  have h11 : |x₀ - (v.re - w.re)| ≤ ‖lam‖ := by rw [abs_le]; constructor <;> linarith [h9.1, h9.2, h10.1, h10.2]
  linarith

end Zeros

/-! ### The factors of one extra pair -/

section Factors
variable {n m : ℕ} {x₀ : ℝ} (φ : ℂ → ℂ) (η : ℂ)

/-- The removed factors: those of the temperature pairs times those of the extra pair. -/
theorem remP_pair (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    remP φ η (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0) D lam y =
      (∏ i : Fin n, Column.rem φ η 2 D (0 - y) (lam i.succ)) * Column.rem φ η (m+1) D (x₀ - y) (lam 0) := by
  unfold Column.remP
  rw [Fin.prod_univ_succ, mul_comm]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun i _ => ?_) rfl
  change Column.rem φ η (1+1) D (((0:ℝ):ℂ) - y) (lam i.succ) = _
  rw [Complex.ofReal_zero]

theorem rem_thermal {D : ℕ} (hD : 2 ≤ D) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    ∏ i : Fin n, Column.rem φ η 2 D (0 - y) (lam i.succ) = 1 := by
  refine Finset.prod_eq_one fun i _ => ?_
  unfold Column.rem Column.two
  rw [show 2 - D = 0 by omega, Column.Qs_zero, Column.Qs_zero, one_mul]

theorem pair_split (u : ℂ) (l : ℕ → ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) :
    ∏ i, two η (Qs φ η (l (Extra.size n m i))) (Extra.center n u i - y) (lastFirst n lam i) =
      (∏ i : Fin n, two η (Qs φ η (l 1)) (0 - y) (lam i.succ)) * two η (Qs φ η (l m)) (u - y) (lam 0) := by
  rw [Fin.prod_univ_castSucc, AxisPair.size_last, AxisPair.center_last, lastFirst_last]
  simp only [size_cast, center_cast, lastFirst_castSucc]

end Factors

/-! ### The fused eigenvalues -/

section Pair
variable {W : Q.Weights} {n m : ℕ} {z x₀ : ℝ} (A : PairLine W n m z x₀)

/-- The eigenvector on the expanded sites at the displacements λ, λ_1 for the extra pair. -/
def pairB (lam : Fin (n+1) → ℂ) : Frame (Points (mult (Extra.size n m))) :=
  pairFrame (Extra.size n m) W.η (Extra.center n x₀) (lastFirst n lam) (A.w (lastFirst n lam))

/-- 𝒯_D(λ; y) for the extra pair of dimension m + 1 at x₀ with the displacement λ_1 and n temperature pairs with the displacements
λ_2, …, λ_{n+1}. -/
def pairT (D : ℕ) (lam : Fin (n+1) → ℂ) (y : ℂ) : ℂ := (pairB A lam).q W z D y

/-- The reduced eigenvalues of (3.22): the trace in (3.20) for D = 2, and the quotient of 𝒯_D and the factors for D ≠ 2 wherever
it is entire. -/
def pairR (D : ℕ) (lam : Fin (n+1) → ℂ) : ℂ → ℂ :=
  open scoped Classical in
  if D = 2 then fun y => rawF W.s (mult (Extra.size n m)) W.η z (centers W.η (Extra.center n x₀) (lastFirst n lam)) (pairs (n+1))
      y (A.w (lastFirst n lam)) (distinguished (Extra.size n m))
  else if h : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, pairT A D lam y =
      g y * remP (phi W) W.η (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0) D lam y then h.choose else 0

variable {A} (hW : Physical W) (hw : W.s W.η ≠ 0)

theorem pairT_one {lam : Fin (n+1) → ℂ} (h : (pairB A lam).Line W z) (y : ℂ) :
    pairT A 1 lam y = (∏ i : Fin n, two W.η (Qs (phi W) W.η 1) (0 - y) (lam i.succ)) *
      Column.rem (phi W) W.η (m+1) 1 (x₀ - y) (lam 0) := by
  unfold Column.rem
  rw [Nat.add_sub_cancel]
  exact (line_one h y).trans (pair_split (phi W) W.η x₀ id lam y)

include hW in
theorem pairT_two (hm : 0 < m) (lam : Fin (n+1) → ℂ) (y : ℂ) : pairT A 2 lam y = pairR A 2 lam y *
    Column.rem (phi W) W.η (m+1) 2 (x₀ - y) (lam 0) := by
  have h := (line_two (z := z) (ζ := Extra.center n x₀) (δ := lastFirst n lam) (w := A.w (lastFirst n lam)) hW
    (Extra.positive n hm) y).trans (congrArg (pairR A 2 lam y * ·) (pair_split (phi W) W.η x₀ (· - 1) lam y))
  refine h.trans ?_
  unfold Column.rem
  rw [show m + 1 - 2 = m - 1 by omega]
  congr 1
  rw [Finset.prod_eq_one, one_mul]
  intro i _
  unfold Column.two
  rw [Nat.sub_self, Column.Qs_zero, Column.Qs_zero, one_mul]

theorem pairT_diff (D : ℕ) (lam : Fin (n+1) → ℂ) : Differentiable ℂ (pairT A D lam) := line_diff D

include hw in
theorem pairT_ne {lam : Fin (n+1) → ℂ} (h : (pairB A lam).Line W z) (c : ℂ) :
    ∀ᶠ y in codiscrete ℂ, pairT A 1 lam (y + c) ≠ 0 := by
  filter_upwards [vacuum_nonzero (W := W) hw (pairB A lam).ξ (pairB A lam).a (-c)] with y hy
  have := h.one (y + c)
  rw [sub_neg_eq_add] at hy
  exact fun h0 => hy (this.symm.trans h0)

theorem weight_re (W : Q.Weights) : W.η.re = 0 := by
  have h := congrArg Complex.re W.symm.imaginary
  rw [Complex.conj_re, Complex.neg_re] at h
  linarith

include hW hw in
/-- **The quotient (3.22) is entire** for small displacements. -/
theorem pair_quotient (hm : 0 < m) {δ : ℝ} (ha : Apart (phi W) x₀ δ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < δ)
    (h : (pairB A lam).Line W z) (D : ℕ) : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧
      ∀ y, pairT A (D+1) lam y = g y * Column.rem (phi W) W.η (m+1) (D+1) (x₀ - y) (lam 0) := by
  have h2 : ∀ D, Differentiable ℂ (pairT A D lam) := fun D => pairT_diff D lam
  have h3 : Differentiable ℂ fun y => ∏ i : Fin n, two W.η (Qs (phi W) W.η 1) (0 - y) (lam i.succ) :=
    Differentiable.fun_finsetProd fun i _ => two_diff (Column.Qs_diff (phi_diff hW) 1) 0 (lam i.succ)
  have h4 : Differentiable ℂ (pairR A 2 lam) := raw_diff hW _ _ _
  have h5 := pairT_one h
  have h6 := pairT_two (A := A) hW hm lam
  have h7 : ∀ D : ℕ, 1 ≤ D → ∀ y, pairT A D lam (y - W.η) * pairT A 2 lam (y + ((D:ℂ) - 1)*W.η) =
      pairT A (D+1) lam y * pairT A 1 lam (y + ((D:ℂ) - 2)*W.η) + pairT A (D-1) lam (y - 2*W.η) * pairT A 1 lam (y + D*W.η) :=
    fun D hD y => h.forward hW hw D hD y
  have h8 := pairT_ne (A := A) hw h
  have h9 : ∀ (r : ℕ) y, Column.rem (phi W) W.η (m+1) (r+3) (x₀ - y) (lam 0) = 0 →
      (∏ i : Fin n, two W.η (Qs (phi W) W.η 1) (0 - (y + r * W.η)) (lam i.succ)) ≠ 0 :=
    fun r y h0 => pair_disjoint (weight_re W) ha hl h0
  generalize pairR A 2 lam = R at h4 h6
  generalize pairT A = T at h2 h5 h6 h7 h8 ⊢
  exact reduced_all (q := fun D => T D lam) (phi_diff hW) h2 h3 h4 h5 h6 h7 h8 h9 D

include hW hw in
/-- (3.22): 𝒯_D is the product of the reduced eigenvalue, an entire function, and the factors of all pairs. -/
theorem pairR_spec (hm : 0 < m) {δ : ℝ} (ha : Apart (phi W) x₀ δ) {lam : Fin (n+1) → ℂ} (hl : ‖lam‖ < δ)
    (h : (pairB A lam).Line W z) {D : ℕ} (hD : 1 ≤ D) : Differentiable ℂ (pairR A D lam) ∧ ∀ y, pairT A D lam y =
      pairR A D lam y * remP (phi W) W.η (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0) D lam y := by
  have hr := remP_pair (n := n) (m := m) (x₀ := x₀) (phi W) W.η
  by_cases h2 : D = 2
  · subst h2
    refine ⟨raw_diff hW _ _ _, fun y => ?_⟩
    rw [hr, rem_thermal _ _ le_rfl, one_mul]
    exact pairT_two hW hm lam y
  · have h1 : ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ y, pairT A D lam y =
        g y * remP (phi W) W.η (Fin.cons m fun _ => 1 : Fin (n+1) → ℕ) (Fin.cons x₀ fun _ => 0) D lam y := by
      rcases Nat.lt_or_ge D 2 with h3 | h3
      · obtain rfl : D = 1 := by omega
        refine ⟨fun _ => 1, differentiable_const _, fun y => ?_⟩
        rw [hr, one_mul, pairT_one h]
        rfl
      · obtain ⟨g, g1, g2⟩ := pair_quotient hW hw hm ha hl h (D-1)
        rw [show D-1+1 = D by omega] at g2
        refine ⟨g, g1, fun y => ?_⟩
        rw [hr, rem_thermal _ _ h3, one_mul]
        exact g2 y
    unfold pairR
    rw [ite_eq_right h2, dite_eq_left h1]
    exact h1.choose_spec

end Pair

#print axioms pair_quotient
#print axioms pairR_spec
end XXZ.AnnalsGibbs.TBA.Bridge.ExtraAxis
end
