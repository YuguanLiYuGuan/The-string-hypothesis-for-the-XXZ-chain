import Bridge.SixChainPos
import Bridge.SixLast

/-!
The available positions of all types of a finite table (rational easy-plane angles, 0 < α ≤ 1/2): the sets `posPlane` of
`Bridge.SixState` and the functions Ψ of the library (`psiS`).

The table has J rows.  The types j ≤ J - 1 are ordinary rows, and the types J and J+1 are the two types U_J, V_J of the last row,
for which Ψ = ω_*F_{0,u}/F_{u,s}, s = u + v (13b_precision.tex, l. 37-43).

* `signJ`: the sign ω_* = (-1)^{pm} for a Baxter polynomial with m roots, p = αs; `signJ_turn`: Q(w + 2πiαs) = ω_*Q(w).
* `endE_turn`: the function of a terminal type does not change if the height t' changes by a multiple of 2π.
* `kind_avail`: off x = 0, a position in `posPlane` is a point with Ψ(x) = -|Ψ(x)|, and conversely if Ψ(x) ≠ 0.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lim Inv Plane
open Har (PsiT)
open Trunc (psiP psiL lastTy lastTau lastTauV)

/-! ### The sign ω_* -/

section Sign
variable {α : ℝ} {J : ℕ}

/-- The factor ω_* = (-1)^{pm} in Q_{i+s} = ω_*Q_i for a polynomial with m roots: s = u + v for the last row, p = αs. -/
def signJ (α : ℝ) (J m : ℕ) : ℂ := (-1) ^ (⌊α * ((row α J).u + (row α J).v : ℕ)⌋₊ * m)

theorem signJ_sq (α : ℝ) (J m : ℕ) : signJ α J m * signJ α J m = 1 := by
  unfold signJ
  rw [← mul_pow]
  norm_num

/-- α(u+v) is a natural number for the last row. -/
theorem last_int (hJ : Complete α J) (h0 : 0 < α) : ∃ p : ℕ, α * ((row α J).u + (row α J).v : ℕ) = p := by
  obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := Plane.phase_int α J
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 hJ.d_last
  have h1 : α * ((row α J).u + (row α J).v : ℕ) = ((m1 + m2 : ℤ) : ℝ) := by
    rw [hA] at p1
    push_cast
    linear_combination p1 + p2
  have h2 : 0 ≤ m1 + m2 := by
    have h3 : (0:ℝ) ≤ ((m1 + m2 : ℤ) : ℝ) := by rw [← h1]; positivity
    exact_mod_cast h3
  exact ⟨(m1+m2).toNat, by rw [h1]; exact_mod_cast (Int.toNat_of_nonneg h2).symm⟩

theorem Qplane_turns {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : ∀ (k : ℕ) (w : ℂ),
    Qplane r (w + k * ((2 * π : ℝ) * Complex.I)) = (-1) ^ (k * m) * Qplane r w
  | 0, w => by simp
  | k+1, w => by
    rw [show w + ((k+1:ℕ):ℂ) * ((2 * π : ℝ) * Complex.I) = (w + k * ((2 * π : ℝ) * Complex.I)) + (2 * π : ℝ) * Complex.I by
      push_cast; ring, Qplane_turn, Qplane_turns r k, ← mul_assoc, ← pow_add]
    congr 2; ring

/-- Q(w + 2πiαs) = ω_*Q(w), s = u + v for the last row. -/
theorem signJ_turn (hJ : Complete α J) (h0 : 0 < α) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (w : ℂ) :
    Qplane r (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = signJ α J m * Qplane r w := by
  obtain ⟨p, hp⟩ := last_int hJ h0
  unfold signJ
  rw [hp, Nat.floor_natCast, ← Qplane_turns r p w]
  have h1 : (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) = p * (2*π) := by rw [← hp]; ring
  rw [h1]
  congr 2
  push_cast; ring

end Sign

/-! ### The height modulo 2π -/

section Height
variable {α : ℝ} (e : Lim.Ends) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool)

/-- The sums (2.8) are multiplied by one factor, independent of the indices, under the shift by 2πi. -/
theorem fused_turn (t : ℝ) : ∃ k : ℂ, k ≠ 0 ∧ ∀ (i j : ℕ) (w : ℂ),
    fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t i j (w + (2 * π : ℝ) * Complex.I) =
      k * fused (e.h Complex.sinh Complex.cosh (t * Complex.I) L) (Qplane r) t i j w := by
  obtain ⟨ς, h1, h2⟩ := (Ang.Edge.edgeP e t L).per
  refine ⟨ς, fun h0 => by rw [h0, norm_zero] at h1; exact zero_ne_one h1, fun i j w => ?_⟩
  unfold fused
  have e1 : (fun l : ℕ => Qplane r (w + (2 * π : ℝ) * Complex.I + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I)) =
      fun l : ℕ => (-1) ^ m * Qplane r (w + ((2*(l:ℝ) - 1) * t : ℝ) * Complex.I) := by
    funext l
    rw [← Qplane_turn]
    congr 1; ring
  rw [e1, Ang.Fu_sign _ _ (by rw [← mul_pow]; norm_num)]
  simp only [h2]
  rw [Ang.Fu_mul]

/-- The function of a terminal type depends on the height t' only modulo 2π. -/
theorem endE_turn (ω : ℂ) {t₁ t₂ : ℝ} (k : ℤ) (h : t₁ = t₂ + 2 * π * k) (u v : ℕ) :
    endE (hyperbolic α) e L ((hyperbolic α).Q r) ω t₁ u v = endE (hyperbolic α) e L ((hyperbolic α).Q r) ω t₂ u v := by
  rw [← Regime.Qplane_eq]
  obtain ⟨c, h1, h2⟩ := fused_turn e L r (π*α)
  have h3 : Function.Periodic (PsiT ω (fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α)) u v)
      ((2 * π : ℝ) * Complex.I) := fun w => by
    unfold PsiT
    rw [h2, h2, mul_left_comm, mul_div_mul_left _ _ h1]
  funext w
  have h4 := h3.int_mul (-k) (w + ((-t₂ : ℝ) : ℂ) * Complex.I)
  rw [show w + ((-t₂ : ℝ) : ℂ) * Complex.I + ((-k : ℤ) : ℂ) * (((2 * π : ℝ) : ℂ) * Complex.I) =
    w + ((-t₁ : ℝ) : ℂ) * Complex.I by rw [h]; push_cast; ring] at h4
  exact h4

end Height

/-! ### All types of a finite table -/

section Kinds
variable {α : ℝ} {J : ℕ} (e : Lim.Ends) (L : ℕ) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) {F : ℕ → ℕ → ℂ → ℂ}
  (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F)

theorem reached_le (hJ : Complete α J) {j : ℕ} : Reached α j ↔ j ≤ J := by
  rw [reached_iff hJ.isLen.pos hJ.isLen.le_half, ← hJ.isLen.eq_len]
  exact Nat.cast_le

include hF

/-- **The available positions at a rational angle**: those of the j-th recorded type (`posPlane`) and those of the function Ψ of
the library, for every type of the table. -/
theorem kind_avail (hJ : Complete α J) {j : ℕ} (hj : Main.Listed α j) {x : ℝ} (hx : x ≠ 0) :
    (x ∈ planeE α e L ((hyperbolic α).Q r) m j →
      Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α J m) F α J (kind α j)) x) ∧
    (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α J m) F α J (kind α j) x ≠ 0 →
      Pos (psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α J m) F α J (kind α j)) x →
        x ∈ planeE α e L ((hyperbolic α).Q r) m j) := by
  have h0 := hJ.isLen.pos
  have hh := hJ.isLen.le_half
  have hu : 1 ≤ (row α J).u := u_pos α J hJ.one_le
  have hv : 1 ≤ (row α J).v := (hJ.toAdm.inv J le_rfl).v_pos
  by_cases h1 : Reached α (j+1)
  · -- an ordinary row
    have h2 : j < J := (reached_le hJ).1 h1
    have h3 : kind α j = .U j := ite_eq_left ((reached_le hJ).2 h2.le)
    have h4 : psiS (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (signJ α J m) F α J (.U j) =
      psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j := ite_eq_left h2
    rw [h3, h4]
    exact plane_avail e L r hF h0 hh hj.1 h1 hx m
  · have h5 : ∀ x, x ∈ planeE α e L ((hyperbolic α).Q r) m j ↔ Avail (endE (hyperbolic α) e L ((hyperbolic α).Q r)
        ((-1) ^ (⌊α * ((entry α j).u + other α j : ℕ)⌋₊ * m)) (height α j) (entry α j).u (other α j)) x := fun x => by
      unfold planeE
      rw [ite_eq_right h1]
      exact Iff.rfl
    have hF' := hF
    rw [Regime.Qplane_eq (α := α)] at hF'
    by_cases h6 : Reached α j
    · -- the first type of the last row
      have h7 : j = J := le_antisymm ((reached_le hJ).1 h6) (by
        by_contra h; exact h1 ((reached_le hJ).2 (by omega)))
      subst h7
      obtain ⟨e1, e2, e3⟩ := height_row hj.1 h6
      have h3 : kind α j = lastSp j false := ite_eq_left h6
      rw [h3, psiS_last, h5, e1, e2, e3]
      exact end_avail (off_hyperbolic α) e L r hF' hu hv (signJ α j m) (tU α j) hx
    · -- the second type of the last row
      have h7 : j = J + 1 := by
        have h8 := (reached_le hJ).1 hj.2
        have h9 : ¬ j ≤ J := fun h => h6 ((reached_le hJ).2 h)
        omega
      subst h7
      obtain ⟨p1, p2, p3, p4, p5⟩ := pair_eq α J hJ.one_le
      have h3 : kind α (J+1) = lastSp J true := ite_eq_right h6
      have e0 : entry α (J+1) = ⟨(row α J).v, (row α J).c, -(row α J).σ⟩ := by
        rw [← p3, ← p4, ← p5]
        exact ite_eq_right h6
      have e3 : other α (J+1) = (row α J).u := by
        rw [← p1]
        exact ite_eq_right h6
      have hA : (row α J).A = (row α J).c := sub_eq_zero.1 hJ.d_last
      obtain ⟨k, hk⟩ := lastTauV_im α J
      have e4 : height α (J+1) = (tU α J - 2 * (row α J).u * (π*α)) + 2 * π * (k + 1 : ℤ) := by
        unfold height
        rw [e0]
        simp only [lastTauV, Complex.im_ofReal_mul, Complex.I_im, mul_one] at hk
        unfold tU at hk ⊢
        rw [hA] at hk ⊢
        push_cast
        linear_combination hk
      rw [h3, psiS_last, h5, endE_turn e L r _ (k+1) e4, e0, e3]
      have h8 := end_avail (off_hyperbolic α) e L r hF' hv hu (signJ α J m) (tU α J - 2 * (row α J).u * (π*α)) hx
      have h9 : psiL (signJ α J m) F α J true = fun w => PsiT (signJ α J m) F (row α J).v (row α J).u
          (w + ((-(tU α J - 2 * (row α J).u * (π*α)) : ℝ) : ℂ) * Complex.I) := by
        funext w
        change PsiT _ F (row α J).v (row α J).u (w + ((-tU α J + 2 * (row α J).u * (π*α) : ℝ) : ℂ) * Complex.I) = _
        rw [show -tU α J + 2 * (row α J).u * (π*α) = -(tU α J - 2 * (row α J).u * (π*α)) by ring]
      rw [h9, Nat.add_comm (row α J).v (row α J).u]
      exact h8

end Kinds

#print axioms signJ_turn
#print axioms endE_turn
#print axioms kind_avail
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
