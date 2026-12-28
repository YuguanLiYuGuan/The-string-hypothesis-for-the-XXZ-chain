import Original56.TieBetween

/-!
All strict inequalities at a tie for Δ = cos πα, 0 < α ≤ 1/2 (13b_precision.tex:168-187).

The edges of row r come after k = 0, ..., n shifts, n = u_r+2v_r; the ends are ∓g', the two strongest interior edges come after
v_r and u_r+v_r shifts.

* `OffArc`: the strict comparisons at every small y ≠ 0 near a real point.  They are a hypothesis of the theorems of this file
  and say nothing at y = 0.  The module `EdgeOffB` proves them by the insertion argument (13b_precision.tex:103-119).
* `DV_rebase`, `DV_neg`: change of the base point of the differences, and reflection.
* `arc_dom`: at y = 0 every interior edge is strictly below both ends.  The edges beyond ±t' are compared with ±t' by
  `between_pos` and reflection, those between ±t' by the comparison for an earlier row (`run_back`), and ±t' with ±g' by
  `tie_pos`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter InnerProductSpace
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)

variable {α : ℝ} {Λ : ℕ∞}

/-! ### Change of the base point -/

/-- Two functions that agree almost everywhere and are continuous off zero agree off zero. -/
theorem eq_of_ae_ne {f g : ℝ → ℝ} (hf : ∀ x, x ≠ 0 → ContinuousAt f x) (hg : ∀ x, x ≠ 0 → ContinuousAt g x)
    (h : ∀ᵐ x : ℝ, f x = g x) {x : ℝ} (hx : x ≠ 0) : f x = g x := by
  by_contra hne
  have h1 : ∀ᶠ y in 𝓝 x, f y - g y ≠ 0 := ((hf x hx).sub (hg x hx)).eventually_ne (sub_ne_zero.2 hne)
  have h2 : {y | ¬ f y = g y} ∈ 𝓝 x := h1.mono fun y hy => sub_ne_zero.1 hy
  exact (Measure.measure_pos_of_mem_nhds volume h2).ne' (ae_iff.1 h)

theorem DV_slice {μ : Measure Cyl} {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D) {p : ℝ}
    (hp : p ∈ U) {k : ℕ} (hk : k ≤ n) (x : ℝ) (hx : x ≠ 0) : ContinuousAt (D p k) x :=
  ContinuousAt.comp (g := fun z : ℝ × ℝ => D z.1 k z.2) (f := fun t : ℝ => (p, t))
    (hD.cont p hp k hk x (hD.good _ _ (good_of_ne hx _)) (good_of_ne hx _)) (by fun_prop)

/-- Change of the base point of the differences. -/
theorem DV_rebase {μ : Measure Cyl} {U U' : Set ℝ} {G : ℝ → ℝ → Prop} {n n' : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D)
    (hD' : DV α μ U' G n' D) {p p' : ℝ} (hp : p ∈ U) (hp' : p' ∈ U') {i k : ℕ} (hik : i + k ≤ n) (hk : k ≤ n')
    (h : ∃ m : ℤ, p + 2 * i * α = p' + 2 * m) {x : ℝ} (hx : x ≠ 0) : D p (i + k) x - D p i x = D p' k x - D p' 0 x := by
  obtain ⟨m, hm⟩ := h
  have hi : i ≤ n := by omega
  refine eq_of_ae_ne (f := fun x => D p (i + k) x - D p i x) (g := fun x => D p' k x - D p' 0 x)
    (fun x hx => (DV_slice hD hp hik x hx).sub (DV_slice hD hp hi x hx))
    (fun x hx => (DV_slice hD' hp' hk x hx).sub (DV_slice hD' hp' (Nat.zero_le _) x hx)) ?_ hx
  obtain ⟨c, hc⟩ := hD.ae p hp
  obtain ⟨c', hc'⟩ := hD'.ae p' hp'
  filter_upwards [hc _ hik, hc _ hi, hc' _ hk, hc' 0 (Nat.zero_le _)] with t h1 h2 h3 h4
  have e1 : LP α μ (π * (p + 2 * (i + k : ℕ) * α)) t = LP α μ (π * (p' + 2 * k * α)) t := by
    rw [← LP_per μ (π * (p' + 2 * k * α)) m]; congr 1; push_cast; linear_combination π * hm
  have e2 : LP α μ (π * (p + 2 * i * α)) t = LP α μ (π * (p' + 2 * (0:ℕ) * α)) t := by
    rw [← LP_per μ (π * (p' + 2 * (0:ℕ) * α)) m]; congr 1; push_cast; linear_combination π * hm
  rw [h1, h2, h3, h4, e1, e2]; ring

/-- 13b_precision.tex:184-185: reflection. -/
theorem DV_neg {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ}
    (hD : DV α μ U G n D) {p : ℝ} (hp : p ∈ U) {k k' : ℕ} (hk : k ≤ n) (hk' : k' ≤ n)
    (h : ∃ m : ℤ, p + 2 * k * α = -(p + 2 * k' * α) + 2 * m) {x : ℝ} (hx : x ≠ 0) : D p k x = D p k' x := by
  obtain ⟨m, hm⟩ := h
  refine eq_of_ae_ne (DV_slice hD hp hk) (DV_slice hD hp hk') ?_ hx
  obtain ⟨c, hc⟩ := hD.ae p hp
  filter_upwards [hc _ hk, hc _ hk'] with t h1 h2
  rw [h1, h2, ← LP_neg hμ (π * (p + 2 * k' * α)), ← LP_per μ (-(π * (p + 2 * k' * α))) m]
  congr 2; linear_combination π * hm

/-! ### The comparisons near the ties -/

/-- The strict comparisons near the tie of every row at every small y ≠ 0: on the arc of row r (height -g'+y after no shift, g'+y
after u_r+2v_r shifts) every interior edge is below both ends, and an edge between t' and g' is below t'. -/
def OffArc (α : ℝ) (Λ : ℕ∞) (D : ℝ → ℕ → ℝ → ℝ) (x₀ : ℝ) : Prop :=
  (∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ k : ℕ, 0 < k → k < (row α r).u + 2 * (row α r).v → ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
    edgeW D (offG α r) k w < min (edgeW D (offG α r) 0 w) (edgeW D (offG α r) ((row α r).u + 2 * (row α r).v) w)) ∧
  ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → ∀ k : ℕ, 0 < k → k < (row α r).v → ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
    edgeW D (-((row α r).σ * (row α r).A)) k w < edgeW D (-((row α r).σ * (row α r).A)) 0 w

/-! ### The distances of the ends -/

theorem next_d_lt (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : (row α (r+1)).d < (row α r).A := by
  obtain ⟨c0, -, hA, -⟩ := row_data hL (show 1 ≤ r+1 by omega) h
  linarith [(next_data hL.le_half r).1]

theorem A_le_one (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : (row α r).A ≤ 1 := by
  rcases Nat.eq_zero_or_pos r with rfl | h1
  · exact le_of_eq rfl
  · exact (row_data hL h1 (lt_of_succ h).le).2.2.2.le

theorem nd_dG (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (n : ℤ) : nd (dG α r + 2 * n) = (row α (r+1)).d := by
  have e := abs_dG hL.le_half r
  rw [nd_of (by rw [e]; linarith [next_d_lt hL h, A_le_one hL h]), e]

theorem nd_offA (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) : nd (-((row α r).σ * (row α r).A)) = (row α r).A := by
  have e := nd_of (w := (row α r).σ * (row α r).A) (by rw [abs_offA hL h]; exact A_le_one hL h) 0
  rw [Int.cast_zero, mul_zero, add_zero, abs_offA hL h] at e
  rw [nd_neg, e]

theorem shift_ne (hL : IsLen α Λ) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (k : ℕ) (h0 : 0 < k)
    (hk : k < (row α r).u + 2 * (row α r).v) (m : ℤ) : (k:ℝ) * α ≠ m := by
  have h1 := len_succ hL.le_half r
  have := multiple_ne (inv_of_le hL h) (m := (k:ℤ)) (by omega) (by rw [abs_of_nonneg (by omega)]; omega) m
  simpa using this

section Arcs
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ (U n) G n D)
  (hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → offG α r ∈ U ((row α r).u + 2 * (row α r).v))
  (hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ U (row α r).v)
include hL hμ hR hD hU hU'

/-- **All strict inequalities at the tie of row r** (13b_precision.tex:184-187). -/
theorem arc_dom {x₀ : ℝ} (hx : x₀ ≠ 0) (hoff : OffArc α Λ D x₀) {r : ℕ} (h : ((r+1:ℕ):ℕ∞) ≤ Λ) {k : ℕ} (hk : 0 < k)
    (hk' : k < (row α r).u + 2 * (row α r).v) :
    D (offG α r) k x₀ < min (D (offG α r) 0 x₀) (D (offG α r) ((row α r).u + 2 * (row α r).v) x₀) := by
  induction r using Nat.strong_induction_on generalizing k with
  | _ r ih =>
  obtain ⟨n₀, n₁, n₂, n₃, e0, e1, e2, e3⟩ := steps_tie hL h
  have hv := (inv_of_le hL (lt_of_succ h).le).v_pos
  -- the two strongest interior edges
  have top : max (D (offG α r) ((row α r).u + (row α r).v) x₀) (D (offG α r) (row α r).v x₀) <
      min (D (offG α r) 0 x₀) (D (offG α r) ((row α r).u + 2 * (row α r).v) x₀) := by
    have t := tie_pos hL b z hμ hR (hD _) h le_rfl (hU r h) hx (by
      filter_upwards [hoff.1 r h ((row α r).u + (row α r).v) (by omega) (by omega), hoff.1 r h (row α r).v (by omega) (by omega)]
        with w h1 h2 h0
      unfold tieW
      rw [min_comm]
      exact sub_pos.2 (max_lt (h1 h0) (h2 h0)))
    unfold tieW at t
    rw [min_comm]
    simpa [edgeW] using sub_pos.1 t
  -- the edges between t' and g'
  have right : ∀ j : ℕ, (row α r).u + (row α r).v < j → j < (row α r).u + 2 * (row α r).v →
      D (offG α r) j x₀ < D (offG α r) ((row α r).u + (row α r).v) x₀ := fun j h1 h2 => by
    obtain ⟨i, rfl⟩ : ∃ i, j = (row α r).u + (row α r).v + i := ⟨j - ((row α r).u + (row α r).v), by omega⟩
    have h3 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h3
      · have a1 : (row α 0).u = 0 := rfl
        have a2 : (row α 0).v = 1 := rfl
        omega
      · exact h3
    have a := between_pos hL b z hμ hR (hD _) h3 h (by omega) (by omega) (show i ≤ (row α r).v by omega) (hU' r h3 h) hx
      (hoff.2 r h3 h i (by omega) (by omega))
    have c := DV_rebase (hD _) (hD _) (hU r h) (hU' r h3 h) (i := (row α r).u + (row α r).v) (k := i) h2.le (by omega)
      ⟨n₂, e2⟩ hx
    linarith
  -- their reflections
  have left : ∀ j : ℕ, 0 < j → j < (row α r).v → D (offG α r) j x₀ < D (offG α r) ((row α r).u + (row α r).v) x₀ :=
      fun j h1 h2 => by
    rw [DV_neg hμ (hD _) (hU r h) (k := j) (k' := (row α r).u + 2 * (row α r).v - j) (by omega) (by omega) ⟨n₀ + n₃, by
      rw [Nat.cast_sub (by omega)]; push_cast at e3 ⊢; linear_combination e0 + e3⟩ hx]
    exact right _ (by omega) (by omega)
  -- the edges between ±t'
  have mid : ∀ j : ℕ, (row α r).v < j → j < (row α r).u + (row α r).v → D (offG α r) j x₀ < D (offG α r) (row α r).v x₀ :=
      fun j h1 h2 => by
    obtain ⟨i, rfl⟩ : ∃ i, j = (row α r).v + i := ⟨j - (row α r).v, by omega⟩
    have h3 : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | h3
      · have a1 : (row α 0).u = 0 := rfl
        omega
      · exact h3
    rcases run_back hL h3 (lt_of_succ h).le with h4 | ⟨q, hq, hσ, hu⟩
    · omega
    · have h5 := hq.lt
      have h6 : ((q+1:ℕ):ℕ∞) ≤ Λ := (Nat.cast_le.2 h5.le).trans (lt_of_succ h).le
      have a := (lt_min_iff.1 (ih q (by omega) h6 (k := i) (by omega) (by omega))).1
      obtain ⟨m₀, -, -, -, g0, -⟩ := steps_tie hL h6
      have c := DV_rebase (hD _) (hD _) (hU r h) (hU q h6) (i := (row α r).v) (k := i) (by omega) (by omega)
        ⟨n₁ - m₀, by rw [e1, g0, dG_next, hσ, hq.A_eq]; push_cast; ring⟩ hx
      linarith
  have hm : D (offG α r) k x₀ ≤ max (D (offG α r) ((row α r).u + (row α r).v) x₀) (D (offG α r) (row α r).v x₀) := by
    rcases lt_trichotomy k (row α r).v with h1 | rfl | h1
    · exact (left k hk h1).le.trans (le_max_left _ _)
    · exact le_max_right _ _
    · rcases lt_trichotomy k ((row α r).u + (row α r).v) with h2 | rfl | h2
      · exact (mid k h1 h2).le.trans (le_max_right _ _)
      · exact le_max_left _ _
      · exact (right k h2 hk').le.trans (le_max_left _ _)
  exact hm.trans_lt top
end Arcs

end XXZ.AnnalsGibbs.TBA.Original

#print axioms XXZ.AnnalsGibbs.TBA.Original.arc_dom
