import AnnalsGibbs.ClaudeTBATruncJ
import AnnalsGibbs.ClaudeTBATruncH
import AnnalsGibbs.ClaudeTBAGapC2
import AnnalsGibbs.ClaudeTBAFactor

/-!
The common contours for the types of the table and the premises of Lemma B.1 for all types at the same time, with
probability tending to one, Δ < 1 (13b_precision.tex:29-43, 205-250, 259-286 and 312-350; appendices/fus_roots.tex:22-42).

At an irrational angle the types are the rows 1, …, N; at a rational angle they are the ordinary rows 1, …, J-1 and both types U
and V of the last pair.  The hypotheses are those of Theorem A(i) in the form `Ang.thmA_irrational`, `Ang.thmA_rational`, for the
premises of the local count also the bound CL for the number of the zeros of 1 + Ψ_U and the lower bound (6.2).  The
functions Ψ_U are formed with the fused eigenvalues F_ij as holomorphic functions, `Inv.HolExt`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw Ang Plane Smooth
open Har (PsiO PsiT PsiV EdgeReg mult)
open Inv (HolExt)

variable {α : ℝ} {J : ℕ}

/-! ### The functions Ψ of the table -/

/-- Ψ_j of an ordinary row j, u = u_j, v = v_j, at the point w of the line of the string centres. -/
def psiP (h : ℕ → ℂ → ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (j : ℕ) (w : ℂ) : ℂ :=
  PsiO h F (row α j).u (row α j).v (w + rowTau α j)

/-- The two types of the last pair: the shift of the heights, the number of the vertices of the string and the number of the
vertices of the complementary arc, (u,v) for the type U (`false`) and (v,u) for the type V (`true`). -/
def lastTy (α : ℝ) (J : ℕ) : Bool → ℂ × ℕ × ℕ
  | false => (lastTau α J, (row α J).u, (row α J).v)
  | true => (lastTauV α J, (row α J).v, (row α J).u)

/-- Ψ_U and Ψ_V of the last pair at the point w of the line of the string centres, Q_{i+s} = ςQ_i. -/
def psiL (ς : ℂ) (F : ℕ → ℕ → ℂ → ℂ) (α : ℝ) (J : ℕ) (b : Bool) (w : ℂ) : ℂ :=
  PsiT ς F (lastTy α J b).2.1 (lastTy α J b).2.2 (w + (lastTy α J b).1)

/-- The sign ω_* of (3.11) at a rational angle, s = u + v of the last pair: Q(w + 2sη) = ω_* Q(w), ω_*² = 1. -/
theorem exists_omega (h : Complete α J) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) : ∃ ς : ℂ, ς * ς = 1 ∧
    ∀ w, Qplane r (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς * Qplane r w := by
  obtain ⟨⟨m1, p1⟩, ⟨m2, p2⟩⟩ := phase_int α J
  have hA : (row α J).A = (row α J).c := sub_eq_zero.1 h.d_last
  obtain ⟨ς, h1, h2⟩ := Qplane_per r
  have e : ∀ w : ℂ, w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I =
      w + (m1 + m2 : ℤ) * ((2 * π : ℝ) * Complex.I) := fun w => by
    rw [hA] at p1
    have : (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) = ((m1 + m2 : ℤ) : ℝ) * (2 * π) := by
      push_cast; linear_combination (2 * π) * p1 + (2 * π) * p2
    rw [this]; push_cast; ring
  rcases mul_self_eq_one_iff.1 h1 with rfl | rfl
  · have h3 : Function.Periodic (Qplane r) ((2 * π : ℝ) * Complex.I) := fun w => by rw [h2, one_mul]
    exact ⟨1, one_mul 1, fun w => by rw [e, h3.int_mul, one_mul]⟩
  · have h3 : Function.Antiperiodic (Qplane r) ((2 * π : ℝ) * Complex.I) := fun w => by rw [h2, neg_one_mul]
    exact ⟨(-1)^(m1 + m2), by rw [← mul_zpow]; norm_num, fun w => by rw [e, h3.add_int_mul_eq, Int.cast_negOnePow]⟩

theorem sh_zero_add (w : ℂ) (t : ℝ) (s : ℕ) : w + sh t s = w + sh t 0 + (2 * s * t : ℝ) * Complex.I := by
  unfold sh; push_cast; ring

/-- Starting at the edge u (13b_precision.tex:37-43): for the sums F_ij of (2.8) the function Ψ of the type V is
ω_* F_{u,s}/(m F_{0,u}) at the point of the type U, with the multiplier m of (2.4). -/
theorem psiL_true (e : Ends) {p : ℤ} (hp : (((row α J).u + (row α J).v : ℕ) : ℝ) * α = p) (L : ℕ) {Q : ℂ → ℂ} {ς : ℂ}
    (hς : ς ≠ 0) (hQ : ∀ w, Q (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) = ς * Q w) {w : ℂ}
    (hw : w.re ≠ 0) : psiL ς (fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) Q (π*α)) α J true w =
      PsiV ς (mult e ((π*α : ℝ) * Complex.I) L p ((row α J).u + (row α J).v))
        (fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) Q (π*α)) (row α J).u (row α J).v (w + lastTau α J) := by
  set u := (row α J).u with hu
  set v := (row α J).v with hv
  set h := e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L with hh
  set w' := w + lastTau α J with hw'
  have hw0 : w'.re ≠ 0 := by rw [hw', Complex.add_re, show (lastTau α J).re = 0 by simp [lastTau], add_zero]; exact hw
  have e1 : w + lastTauV α J = w' + 2 * u * ((π*α : ℝ) * Complex.I) := by
    rw [hw']; unfold lastTauV lastTau; push_cast; ring
  -- the common factor of the shift of the indices by u
  set g := Ang.Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e u w' with hg
  have hg0 : g ≠ 0 := fun h0 => by
    have h1 := Har.h_shift e Complex.sinh Complex.cosh (π*α) L u 0 w'
    rw [← hg, h0, zero_mul] at h1
    exact h_ne e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _) (Har.reg_plane hw0) L (0+u) h1
  have a1 : fused h Q (π*α) (0+u) (v+u) w' = g * fused h Q (π*α) 0 v (w + lastTauV α J) := by
    rw [e1]; exact fused_shift (e := e) _ _ (π*α) L Q u 0 v w'
  have a2 : fused h Q (π*α) (v+u) (v+u+u) w' = g * fused h Q (π*α) v (v+u) (w + lastTauV α J) := by
    rw [e1]; exact fused_shift (e := e) _ _ (π*α) L Q u v (v+u) w'
  have a3 : fused h Q (π*α) (0+(u+v)) (u+(u+v)) w' =
      mult e ((π*α : ℝ) * Complex.I) L p (u+v) w' * fused h Q (π*α) 0 u w' :=
    Har.Fu_cycle hς (fun l => by
      rw [show w' + ((2 * ((l + (u+v) : ℕ) : ℝ) - 1) * (π*α) : ℝ) * Complex.I =
        w' + ((2 * (l:ℝ) - 1) * (π*α) : ℝ) * Complex.I + (2 * (u + v : ℕ) * (π*α) : ℝ) * Complex.I by push_cast; ring, hQ])
      (fun l => Har.h_cycle e hp L l w') 0 u
  change ς * fused h Q (π*α) 0 v (w + lastTauV α J) / fused h Q (π*α) v (v+u) (w + lastTauV α J) =
    ς * fused h Q (π*α) u (u+v) w' / (mult e ((π*α : ℝ) * Complex.I) L p (u+v) w' * fused h Q (π*α) 0 u w')
  rw [← a3, show 0 + (u+v) = v + u by omega, show u + (u+v) = v + u + u by omega, a2, show u + v = v + u by omega,
    show fused h Q (π*α) u (v+u) w' = g * fused h Q (π*α) 0 v (w + lastTauV α J) by rw [← a1, Nat.zero_add],
    show ς * (g * fused h Q (π*α) 0 v (w + lastTauV α J)) = g * (ς * fused h Q (π*α) 0 v (w + lastTauV α J)) by ring,
    mul_div_mul_left _ _ hg0]

/-! ### The step from the sums over the arcs to the premises of the local count -/

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {K U₀ : Set ℂ} {h : ℕ → ℝ} {γ t C₂ c₃ a₀ : ℝ}
  {ι' : (Σ L, Ω L) → Type*} [∀ a, Fintype (ι' a)] {n : ∀ L, Ω L → ℕ}

/-- The common contours for a list of arcs give the premises of Lemma B.1 for the types j of a set T, if the leading terms
and the comparisons of each type follow from the sums over the arcs of the list. -/
theorem PlaneContours.count {B : Finset (ℂ × ℕ × ℕ)} {e : Ends} {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool}
    {p' : ∀ a : Σ L, Ω L, ι' a → ℂ} (H : PlaneContours ℙ h e t B r K a₀ p' γ) (hh : Tendsto h atTop atTop)
    (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (hKa : ∀ w ∈ K, w.im ∈ Ioo a₀ (a₀ + 2*π)) {κ : Type*} {T : Set κ}
    {D : κ → (Σ L, Ω L) → ℝ → ℂ → Prop} (hD : ∀ j a ε ε' w, ε ≤ ε' → D j a ε w → D j a ε' w)
    {Y Y' Ψ R : κ → (Σ L, Ω L) → ℂ → ℂ} {C₄ : ℝ} (hC₄ : 0 < C₄)
    (hP : ∀ (a : Σ L, Ω L) ε, 0 ≤ ε → C₄ * ε ≤ 1 → ∀ w ∈ K, (∀ σ ∈ arcShifts t B, Qplane (r a.1 a.2) (w + σ) ≠ 0) →
      (∀ q ∈ B, ArcSums (e.h Complex.sinh Complex.cosh ((t:ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) t ε (w + q.1) q.2.1 q.2.2) →
      ∀ j ∈ T, D j a (C₄ * ε) w ∧ Lead (Y j a w) (Y' j a w) (Ψ j a w) (R j a w) (C₄ * ε))
    (hz : ZerosIn ℙ T Ψ U₀ p') (hc₃ : 0 < c₃) (hsep : Separate ℙ T Ψ U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
      (∀ a i, ∃ σ ∈ arcShifts t B, Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico a₀ (a₀ + 2*π)},
        (mul (p₀ a) u : ℕ∞) = ∑ σ ∈ arcShifts t B, analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w =>
        ∀ j ∈ T, D j a ε w ∧ Count (Y j a w) (Y' j a w) (Ψ j a w) (R j a w) ε η := by
  obtain ⟨k, p₀, C₀, h1, h2, h3, h4⟩ := H
  exact ⟨k, p₀, h1, h2, h4.count (likely_fst ℙ tendsto_id) (likely_fst ℙ hh) (likely_fst ℙ (X := fun L => h L / L) hh') hD hC₄
    (.of_forall fun a ε h5 h6 w hw hp h7 => hP a ε h5 h6 w hw (fun σ hσ =>
      ne_of_points (Qplane_diff _) (h2 a w (Ioo_subset_Ico_self (hKa w hw))) (fun i => hp (Sum.inl i)) hσ) h7)
    (C₀ := C₀) h3 (hz.mono fun a h5 j hj z hz hz0 => by
      obtain ⟨i, hi⟩ := h5 j hj z hz hz0
      exact ⟨Sum.inr i, hi⟩) hc₃ hsep⟩

theorem mem_arcs {B : Finset (ℂ × ℕ × ℕ)} {q : ℂ × ℕ × ℕ} (hq : q ∈ B) {l : ℕ} (h1 : q.2.1 ≤ l) (h2 : l ≤ q.2.2 + 1) :
    q.1 + sh t l ∈ arcShifts t B := by
  classical
  exact Finset.mem_biUnion.2 ⟨q, hq, Finset.mem_image.2 ⟨l, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩⟩

/-- For Δ < 1 a fused eigenvalue is equal to the sum (2.8) at every point w, Re w ≠ 0, where Q does not vanish at the
vertices of the arc. -/
theorem plane_eq (e : Ends) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (L : ℕ) {F : ℕ → ℕ → ℂ → ℂ} (hF : HolExt
    (e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L) (Qplane r) t {0} F) {i j : ℕ} (hij : i < j) {w : ℂ} (hw : w.re ≠ 0)
    (hQ : ∀ l, i ≤ l → l ≤ j → Qplane r (w + sh t l) ≠ 0) :
    F i j w = fused (e.h Complex.sinh Complex.cosh ((t : ℝ) * Complex.I) L) (Qplane r) t i j w :=
  hol_eq isClosed_singleton hF (Qplane_diff r).continuous (Inv.Qplane_zeros r) (h_cont e Complex.differentiable_sinh
    Complex.differentiable_cosh (Har.sinh_eta _) (fun _ hw => Har.reg_plane hw) L) hij hw hQ

/-- An ordinary row whose four arcs belong to the list B. -/
theorem row_of_arcs {B : Finset (ℂ × ℕ × ℕ)} (e : Ends) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (L : ℕ) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {j : ℕ} (hu : 1 ≤ (row α j).u)
    (hv : 1 ≤ (row α j).v) (hB : rowArcs α j ⊆ B) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 8 * (((row α j).u + 2 * (row α j).v + 1 : ℕ) : ℝ) ≤ C) (h1 : C * ε ≤ 1) {w : ℂ} (hw : w.re ≠ 0)
    (hQ : ∀ σ ∈ arcShifts (π*α) B, Qplane r (w + σ) ≠ 0)
    (H : ∀ q ∈ B, ArcSums (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) ε (w + q.1) q.2.1 q.2.2) :
    Doms (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) (fourArcs (row α j).u (row α j).v)
        ((row α j).u + 2 * (row α j).v + 1) (C * ε) (w + rowTau α j) ∧
      Lead (term (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) (row α j).v (w + rowTau α j))
        (term (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) ((row α j).u + (row α j).v)
          (w + rowTau α j)) (psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) F α j w)
        (F (row α j).v ((row α j).u + (row α j).v + 1) (w + rowTau α j) /
          (Qplane r (w + rowTau α j + sh (π*α) (row α j).v) *
            Qplane r (w + rowTau α j + sh (π*α) ((row α j).u + (row α j).v + 1)))) (C * ε) := by
  have h2 : ∀ q ∈ rowArcs α j, q ∈ B := fun q hq => hB hq
  simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq] at h2
  obtain ⟨b1, b2, b3, b4⟩ := h2
  have hw0 : (w + rowTau α j).re ≠ 0 := by rw [Complex.add_re, rowTau_re, add_zero]; exact hw
  have hQ0 : ∀ l ≤ (row α j).u + 2 * (row α j).v + 1, Qplane r (w + rowTau α j + sh (π*α) l) ≠ 0 := fun l hl => by
    rw [add_assoc]; exact hQ _ (mem_arcs b3 (Nat.zero_le l) hl)
  exact local_ordinary hu hv hε hC h1 (H _ b1) (H _ b2) (H _ b3) (H _ b4) hQ0
    (fun l _ => h_ne e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _) (Har.reg_plane hw0) L l)
    (fun i k hik hk => plane_eq e r L hF hik hw0 fun l _ hl => hQ0 l (hl.trans hk))

/-- A type of the last pair whose two arcs belong to the list B. -/
theorem last_of_arcs {B : Finset (ℂ × ℕ × ℕ)} (e : Ends) {m : ℕ} (r : Fin m → ℂ ⊕ Bool) (L : ℕ) {F : ℕ → ℕ → ℂ → ℂ}
    (hF : HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) {0} F) {τ : ℂ} {u v : ℕ}
    (hτ : τ.re = 0) (hu : 1 ≤ u) (hv : 1 ≤ v) (b1 : (τ, 0, u) ∈ B) (b2 : (τ, u, u+v) ∈ B) {ε C : ℝ} (hε : 0 ≤ ε)
    (hC : 8 * ((u + v + 1 : ℕ) : ℝ) ≤ C) (h1 : C * ε ≤ 1) {w : ℂ} (hw : w.re ≠ 0) {ς : ℂ}
    (hς : ∀ w, Qplane r (w + (2 * (u + v : ℕ) * (π*α) : ℝ) * Complex.I) = ς * Qplane r w)
    (hQ : ∀ σ ∈ arcShifts (π*α) B, Qplane r (w + σ) ≠ 0)
    (H : ∀ q ∈ B, ArcSums (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) ε (w + q.1) q.2.1 q.2.2) :
    Doms (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) (twoArcs u v) (u+v) (C * ε) (w + τ) ∧
      Lead (term (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) 0 (w + τ))
        (term (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane r) (π*α) u (w + τ))
        (PsiT ς F u v (w + τ))
        (F 0 (u+v) (w + τ) / (Qplane r (w + τ + sh (π*α) 0) * Qplane r (w + τ + sh (π*α) (u+v)))) (C * ε) := by
  have hw0 : (w + τ).re ≠ 0 := by rw [Complex.add_re, hτ, add_zero]; exact hw
  have hQ0 : ∀ l ≤ u+v+1, Qplane r (w + τ + sh (π*α) l) ≠ 0 := fun l hl => by
    rw [add_assoc]
    rcases le_total l u with h2 | h2
    · exact hQ _ (mem_arcs b1 (Nat.zero_le l) (by simp only; omega))
    · exact hQ _ (mem_arcs b2 h2 hl)
  exact local_terminal hu hv hε hC h1 (H _ b1) (H _ b2) (by rw [sh_zero_add, hς]) hQ0
    (fun l _ => h_ne e Complex.differentiable_sinh Complex.differentiable_cosh (Har.sinh_eta _) (Har.reg_plane hw0) L l)
    (fun i k hik hk => plane_eq e r L hF hik hw0 fun l _ hl => hQ0 l (by omega))

/-- A common constant for the rows j ≤ N. -/
def lenSum (α : ℝ) (N : ℕ) : ℕ := ∑ j ∈ Finset.range (N+1), ((row α j).u + 2 * (row α j).v + 1)

theorem le_lenSum {j N : ℕ} (h : j ≤ N) : (row α j).u + 2 * (row α j).v + 1 ≤ lenSum α N :=
  Finset.single_le_sum (f := fun j => (row α j).u + 2 * (row α j).v + 1) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le h))

theorem lenSum_pos (α : ℝ) (N : ℕ) : (0:ℝ) < 8 * (lenSum α N : ℝ) := by
  have : 0 < lenSum α N := lt_of_lt_of_le (Nat.succ_pos _) (le_lenSum (α := α) (Nat.zero_le N))
  positivity

/-! ### The contours for the rows of the table -/

/-- On a set of points w with |Im w| < πc_j the imaginary parts lie in one period. -/
theorem im_period {Λ : ℕ∞} (hL : IsLen α Λ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ Λ) {K : Set ℂ}
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α j).c) : ∀ w ∈ K, w.im ∈ Ioo (-π) (-π + 2*π) := fun w hw => by
  obtain ⟨_, h3, h4, h5⟩ := row_data hL h1 h2
  have h6 := (hK0 w hw).2.trans_le (mul_le_of_le_one_right Real.pi_pos.le (by linarith : (row α j).c ≤ 1))
  rw [abs_lt] at h6
  exact ⟨h6.1, by linarith [h6.2]⟩

section Weak
variable (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (hK : IsCompact K)
  (p' : ∀ a : Σ L, Ω L, ι' a → ℂ)
  (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
include hh hh' hK hp'

/-- **The common contours for the rows 1, …, N of a table with more than N rows** (13b_precision.tex:205-250 and 312-350).  Let
the number of the roots divided by rL converge and let the measures of the roots converge weakly to the measure (1.6), both in
probability; h_L → ∞, h_L = o(L); let K be compact in Re w ≠ 0, |Im w| < πc_{N+1}, for an irrational angle and z = 0 also
|Im w| ≠ πd_{j+1}, j ≤ N, on K; let p' be further points, at most C₂L with probability tending to one.  Then `PlaneContours` holds
for the arcs [0,u], [-v,0], [-v,u+v], [u,u+v] of all these rows with some margin γ > 0. -/
theorem contours_rowsN {Λ : ℕ∞} (hα : 0 < α) (hα' : α ≤ 1/2) (hL : IsLen α Λ) (b z : ℝ) (e : Ends) {ν : ℝ}
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0)) {N : ℕ}
    (hN : ((N+1 : ℕ) : ℕ∞) ≤ Λ) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c)
    (hKd : Λ = ⊤ → z = 0 → ∀ w ∈ K, ∀ j, 1 ≤ j → j ≤ N → |w.im| ≠ π * (row α (j+1)).d) :
    ∃ γ > 0, PlaneContours ℙ h e (π*α) (rowsN α N) r K (-π) p' γ := by
  haveI : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := margin_rowsN hα hα' hL b z hN hK hK0 hKd
  exact ⟨e.r * γ, mul_pos (by exact_mod_cast e.r_pos) hγ, common_plane_prob ℙ hh hh' (fun q hq => by
    obtain ⟨j, ⟨h2, h3⟩, h4⟩ := mem_rowsN.1 hq
    exact (rowArcs_spec (hL.adm (Nat.succ_pos N) hN) h2 (by omega) h4).2.1) hK (im_period hL (Nat.succ_pos N) hN hK0) p' hp' e r
      hν hμ g1 g2 g3 g4⟩

/-- **The common contours for all types at a rational angle**, as `contours_rowsN`, for the arcs of the ordinary rows j < J and of
both types of the last pair, and a compact set K in Re w ≠ 0, |Im w| < πc_J = π/s. -/
theorem contours_rowsJ (hJ : Complete α J) (b z : ℝ) (e : Ends) {ν : ℝ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (hμ : ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤
      |∫ y, f (zeta y) ∂(rootM (e.r * L) (cylP ∘ r L ω)) - ∫ y, f (zeta y) ∂(cylE α b z)|}) atTop (𝓝 0))
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α J).c) :
    ∃ γ > 0, PlaneContours ℙ h e (π*α) (rowsJ α J) r K (-π) p' γ := by
  have hL := hJ.isLen
  haveI : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  obtain ⟨U, g1, g2, g3, γ, hγ, g4⟩ := margin_rowsJ hJ b z hK hK0
  exact ⟨e.r * γ, mul_pos (by exact_mod_cast e.r_pos) hγ, common_plane_prob ℙ hh hh' (fun q hq => by
    rcases mem_rowsJ.1 hq with ⟨j, ⟨h2, h3⟩, h4⟩ | h4
    · exact (rowArcs_spec hJ.toAdm h2 h3.le h4).2.1
    · exact (lastArcs_spec hJ h4).2) hK (im_period hL hJ.one_le le_rfl hK0) p' hp' e r hν hμ g1 g2 g3 g4⟩

end Weak

/-! ### The premises of the local count for all types -/

section Types
variable (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) {p' : ∀ a : Σ L, Ω L, ι' a → ℂ} {e : Ends}
  {r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool} {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
  (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
include hh hh' hF

/-- **The premises of Lemma B.1 for the rows 1, …, N** on the common contours of `contours_rowsN`, with probability
tending to one (13b_precision.tex:259-278, 345-347).  The functions F_ij are the fused eigenvalues as holomorphic functions for
Re w ≠ 0; the points p' contain the zeros of 1 + Ψ_j, j ≤ N, in a set U₀; and (6.2) holds on K. -/
theorem PlaneContours.countN {Λ : ℕ∞} (hL : IsLen α Λ) {N : ℕ} (hN : ((N+1 : ℕ) : ℕ∞) ≤ Λ)
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c)
    (H : PlaneContours ℙ h e (π*α) (rowsN α N) r K (-π) p' γ)
    (hz' : ZerosIn ℙ (Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ p') (hc₃ : 0 < c₃)
    (hsep : Separate ℙ (Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w => ∀ j ∈ Icc 1 N,
        LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j) := by
  have hA : Adm α (N+1) := hL.adm (Nat.succ_pos N) hN
  exact H.count ℙ hh hh' (im_period hL (Nat.succ_pos N) hN hK0) (T := Icc 1 N)
    (D := fun j a ε w => Doms (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (π*α)
      (fourArcs (row α j).u (row α j).v) ((row α j).u + 2 * (row α j).v + 1) ε (w + rowTau α j))
    (fun _ _ _ _ _ h1 => Doms.mono h1) (lenSum_pos α N) (fun a ε h0 h1 w hw hQ hS j hj =>
      row_of_arcs e (r a.1 a.2) a.1 (hF a.1 a.2) (u_pos α j hj.1) (hA.inv j (hj.2.trans (Nat.le_succ N))).v_pos
        (fun q hq => mem_rowsN.2 ⟨j, hj, hq⟩) h0 (by
          have := le_lenSum (α := α) hj.2
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by norm_num)) h1 (hK0 w hw).1 hQ hS) hz' hc₃ hsep

/-- **The premises of Lemma B.1 for all types at a rational angle** at the same time, the ordinary rows j < J and both
types of the last pair, on the common contours of `contours_rowsJ`, with probability tending to one (13b_precision.tex:259-286 and
345-347).  Here ς = ω_* is the sign of (3.11), see `exists_omega`; the points p' contain the zeros of 1 + Ψ of all types in a
set U₀, and (6.2) holds on K for all types. -/
theorem PlaneContours.countJ (hJ : Complete α J) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α J).c)
    (H : PlaneContours ℙ h e (π*α) (rowsJ α J) r K (-π) p' γ) {ς : (Σ L, Ω L) → ℂ}
    (hς : ∀ a w, Qplane (r a.1 a.2) (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) =
      ς a * Qplane (r a.1 a.2) w)
    (hz₁ : ZerosIn ℙ (Ico 1 J) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ p')
    (hz₂ : ZerosIn ℙ univ (fun b a => psiL (ς a) (F a.1 a.2) α J b) U₀ p') (hc₃ : 0 < c₃)
    (hs₁ : Separate ℙ (Ico 1 J) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ K c₃)
    (hs₂ : Separate ℙ univ (fun b a => psiL (ς a) (F a.1 a.2) α J b) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ),
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w =>
        (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
        ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (ς a)
          (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1) := by
  have hu := u_pos α J hJ.one_le
  have hv := (hJ.toAdm.inv J le_rfl).v_pos
  have hls := le_lenSum (α := α) (le_refl J)
  -- the arcs of the last pair
  have hB : ∀ b, (lastTy α J b).1.re = 0 ∧ 1 ≤ (lastTy α J b).2.1 ∧ 1 ≤ (lastTy α J b).2.2 ∧
      ((lastTy α J b).1, 0, (lastTy α J b).2.1) ∈ rowsJ α J ∧
      ((lastTy α J b).1, (lastTy α J b).2.1, (lastTy α J b).2.1 + (lastTy α J b).2.2) ∈ rowsJ α J ∧
      (lastTy α J b).2.1 + (lastTy α J b).2.2 = (row α J).u + (row α J).v := by
    rintro (_ | _)
    · exact ⟨by simp [lastTy, lastTau], hu, hv, mem_rowsJ.2 (Or.inr (by simp [lastTy, lastArcs])),
        mem_rowsJ.2 (Or.inr (by simp [lastTy, lastArcs])), rfl⟩
    · exact ⟨by simp [lastTy, lastTauV], hv, hu, mem_rowsJ.2 (Or.inr (by simp [lastTy, lastArcs])),
        mem_rowsJ.2 (Or.inr (by simp [lastTy, lastArcs])), add_comm _ _⟩
  -- all types with one index
  let T : Set (ℕ ⊕ Bool) := {x | ∀ j, x = Sum.inl j → j ∈ Ico 1 J}
  let H₀ := fun a : Σ L, Ω L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1
  let Q₀ := fun a : Σ L, Ω L => Qplane (r a.1 a.2)
  obtain ⟨k, p₀, h1, h2, h3⟩ := H.count ℙ hh hh' (im_period hJ.isLen hJ.one_le le_rfl hK0) (T := T)
    (D := fun x a ε w => Sum.elim (fun j => Doms (H₀ a) (Q₀ a) (π*α) (fourArcs (row α j).u (row α j).v)
        ((row α j).u + 2 * (row α j).v + 1) ε (w + rowTau α j))
      (fun b => Doms (H₀ a) (Q₀ a) (π*α) (twoArcs (lastTy α J b).2.1 (lastTy α J b).2.2)
        ((lastTy α J b).2.1 + (lastTy α J b).2.2) ε (w + (lastTy α J b).1)) x)
    (Y := fun x a w => Sum.elim (fun j => term (H₀ a) (Q₀ a) (π*α) (row α j).v (w + rowTau α j))
      (fun b => term (H₀ a) (Q₀ a) (π*α) 0 (w + (lastTy α J b).1)) x)
    (Y' := fun x a w => Sum.elim (fun j => term (H₀ a) (Q₀ a) (π*α) ((row α j).u + (row α j).v) (w + rowTau α j))
      (fun b => term (H₀ a) (Q₀ a) (π*α) (lastTy α J b).2.1 (w + (lastTy α J b).1)) x)
    (Ψ := fun x a w => Sum.elim (fun j => psiP (H₀ a) (F a.1 a.2) α j w) (fun b => psiL (ς a) (F a.1 a.2) α J b w) x)
    (R := fun x a w => Sum.elim (fun j => F a.1 a.2 (row α j).v ((row α j).u + (row α j).v + 1)
        (w + rowTau α j) / (Q₀ a (w + rowTau α j + sh (π*α) (row α j).v) *
          Q₀ a (w + rowTau α j + sh (π*α) ((row α j).u + (row α j).v + 1))))
      (fun b => F a.1 a.2 0 ((lastTy α J b).2.1 + (lastTy α J b).2.2) (w + (lastTy α J b).1) /
        (Q₀ a (w + (lastTy α J b).1 + sh (π*α) 0) *
          Q₀ a (w + (lastTy α J b).1 + sh (π*α) ((lastTy α J b).2.1 + (lastTy α J b).2.2)))) x)
    (by rintro (j | b) a ε ε' w h1 h2 <;> exact Doms.mono h1 h2) (lenSum_pos α J) (fun a ε h0 h1 w hw hQ hS x hx => by
      rcases x with j | b
      · have hj := hx j rfl
        exact row_of_arcs e (r a.1 a.2) a.1 (hF a.1 a.2) (u_pos α j hj.1) (hJ.toAdm.inv j hj.2.le).v_pos
          (fun q hq => mem_rowsJ.2 (Or.inl ⟨j, hj, hq⟩)) h0 (by
            have := le_lenSum (α := α) hj.2.le
            exact mul_le_mul_of_nonneg_left (by exact_mod_cast this) (by norm_num)) h1 (hK0 w hw).1 hQ hS
      · obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB b
        exact last_of_arcs e (r a.1 a.2) a.1 (hF a.1 a.2) b1 b2 b3 b4 b5 h0 (by
          rw [b6]
          exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega :
            (row α J).u + (row α J).v + 1 ≤ lenSum α J)) (by norm_num)) h1 (hK0 w hw).1 (by rw [b6]; exact hς a) hQ hS)
    (by
      filter_upwards [hz₁, hz₂] with a g1 g2 x hx
      rcases x with j | b
      · exact g1 j (hx j rfl)
      · exact g2 b trivial) hc₃ (by
      filter_upwards [hs₁, hs₂] with a g1 g2 x hx
      rcases x with j | b
      · exact g1 j (hx j rfl)
      · exact g2 b trivial)
  exact ⟨k, p₀, h1, h2, h3.mono fun a ε η w h4 =>
    ⟨fun j hj => h4 (Sum.inl j) fun i hi => by rw [← Sum.inl.inj hi]; exact hj,
      fun b => h4 (Sum.inr b) fun i hi => absurd hi Sum.inr_ne_inl⟩⟩

end Types

/-! ### From the premises of Theorem A(i) -/

section Angles
variable [∀ L, DiscreteMeasurableSpace (Ω L)] [∀ L, IsProbabilityMeasure (ℙ L)]
variable (hh : Tendsto h atTop atTop) (hh' : Tendsto (fun L => h L / L) atTop (𝓝 0)) (hK : IsCompact K)
  (p' : ∀ a : Σ L, Ω L, ι' a → ℂ)
  (hp' : Tendsto (fun L => ℙ L {ω | ¬ (Fintype.card (ι' ⟨L, ω⟩) : ℝ) ≤ C₂ * L}) atTop (𝓝 0))
include hh hh' hK hp'

/-- **The premises of Lemma B.1 at an irrational angle** for the rows j ≤ N on the common contours, with probability
tending to one (13b_precision.tex:205-250, 259-278, 312-350).  The hypotheses are those of `Ang.thmA_irrational`; h_L → ∞,
h_L = o(L); K is compact in Re w ≠ 0, |Im w| < πc_{N+1}, and for z = 0 also |Im w| ≠ πd_{j+1}, j ≤ N, on K; p' are further points,
at most C₂L with probability tending to one, that contain the zeros of 1 + Ψ_j, j ≤ N, in a set U₀; and (6.2) holds on
K. -/
theorem count_irrational_prob (hα : 0 < α) (hα' : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω)) (N : ℕ)
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c)
    (hKd : z = 0 → ∀ w ∈ K, ∀ j, 1 ≤ j → j ≤ N → |w.im| ≠ π * (row α (j+1)).d)
    (hz' : ZerosIn ℙ (Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ p') (hc₃ : 0 < c₃)
    (hsep : Separate ℙ (Icc 1 N) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsN α N), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsN α N), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w => ∀ j ∈ Icc 1 N,
        LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j) := by
  have hL := inf_of_irrational hα hα' hi
  obtain ⟨γ, hγ, H⟩ := contours_rowsN ℙ hh hh' hK p' hp' hα hα' hL b z e r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (thmA_irrational ℙ hα hα' hi hz hd hI hI0 hId e r hr hν h315).2.2.2 f hε) (N := N) le_top hK0 fun _ => hKd
  obtain ⟨k, p₀, h1⟩ := H.countN ℙ hh hh' hF hL le_top hK0 hz' hc₃ hsep
  exact ⟨k, p₀, γ, hγ, h1⟩

/-- **The premises of Lemma B.1 at a rational angle** for all types at the same time, with probability tending to one, as
`count_irrational_prob`, with the hypotheses of `Ang.thmA_rational` and of `PlaneContours.countJ`, for a compact set K in
Re w ≠ 0, |Im w| < πc_J = π/s. -/
theorem count_rational_prob (hJ : Complete α J) {b z ν : ℝ} (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) →
      InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ (J:ℕ∞) → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp J α I ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (h523 : LimitDp α (π * (row α J).c) (calP ((row α J).u + (row α J).v : ℕ) (I J) fun x => TE α b z J x - rhoE J α b z J x -
      tauE J α b z x) ℙ (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω => Qplane (r L ω)) {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ}
    (hF : ∀ L ω, HolExt (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α) {0} (F L ω))
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α J).c) {ς : (Σ L, Ω L) → ℂ}
    (hς : ∀ a w, Qplane (r a.1 a.2) (w + (2 * ((row α J).u + (row α J).v : ℕ) * (π*α) : ℝ) * Complex.I) =
      ς a * Qplane (r a.1 a.2) w)
    (hz₁ : ZerosIn ℙ (Ico 1 J) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ p')
    (hz₂ : ZerosIn ℙ univ (fun b a => psiL (ς a) (F a.1 a.2) α J b) U₀ p') (hc₃ : 0 < c₃)
    (hs₁ : Separate ℙ (Ico 1 J) (fun j a => psiP (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1)
      (F a.1 a.2) α j) U₀ K c₃)
    (hs₂ : Separate ℙ univ (fun b a => psiL (ς a) (F a.1 a.2) α J b) U₀ K c₃) :
    ∃ (k : (Σ L, Ω L) → ℕ) (p₀ : ∀ a, Fin (k a) → ℂ) (γ : ℝ), 0 < γ ∧
      (∀ a i, ∃ σ ∈ arcShifts (π*α) (rowsJ α J), Qplane (r a.1 a.2) (p₀ a i + σ) = 0) ∧
      (∀ a, ∀ u ∈ {u : ℂ | u.im ∈ Ico (-π) (-π + 2*π)}, (mul (p₀ a) u : ℕ∞) =
        ∑ σ ∈ arcShifts (π*α) (rowsJ α J), analyticOrderAt (fun z => Qplane (r a.1 a.2) (z + σ)) u) ∧
      Contours (likely ℙ) (fun a => a.1) (fun a => h a.1) (fun a => Sum.elim (p₀ a) (p' a)) K γ fun a ε η w =>
        (∀ j ∈ Ico 1 J, LocalO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α)
          (row α j).u (row α j).v ε η (w + rowTau α j)) ∧
        ∀ b, LocalT (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) a.1) (Qplane (r a.1 a.2)) (F a.1 a.2) (π*α) (ς a)
          (lastTy α J b).2.1 (lastTy α J b).2.2 ε η (w + (lastTy α J b).1) := by
  have hL := hJ.isLen
  obtain ⟨γ, hγ, H⟩ := contours_rowsJ ℙ hh hh' hK p' hp' hJ b z e r hν (fun f ε hε => by
    rw [cylE_eq hL]
    exact (thmA_rational ℙ hJ hd hI hI0 hId e r hr hν h315 h523).2.2.2 f hε) hK0
  obtain ⟨k, p₀, h1⟩ := H.countJ ℙ hh hh' hF hJ hK0 hς hz₁ hz₂ hc₃ hs₁ hs₂
  exact ⟨k, p₀, γ, hγ, h1⟩

end Angles

#print axioms contours_rowsN
#print axioms contours_rowsJ
#print axioms PlaneContours.countN
#print axioms PlaneContours.countJ
#print axioms count_irrational_prob
#print axioms count_rational_prob
#print axioms PlaneContours.count
#print axioms row_of_arcs
#print axioms last_of_arcs
#print axioms psiL_true
#print axioms exists_omega
end XXZ.AnnalsGibbs.TBA.Trunc
end
