import Original56.Super

/-! Section 6.2. The same minimum principle for the two differences in the
proof of strict dominance. The subdivision below follows Original56.TieArc. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Original.AF
open Lim Seg Plane Ang Ang.Tie Har
open Axis (Cyl VC mC)
variable {α : ℝ} {Λ : ℕ∞}

section Between
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : Set ℝ} {G : ℝ → ℝ → Prop} {n : ℕ} {D : ℝ → ℕ → ℝ → ℝ} (hD : DV α μ U G n D)
include hL hμ hR hD

/-- The intervening edge in lines 276–290. Its normal derivative jump
is nonpositive at every nearby point on the line. -/
theorem between_super {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ)
    (hk : 0 < k) (hkv : k < (row α r).v) (hn : k ≤ n)
    (hU : -((row α r).σ * (row α r).A) ∈ U) {x₀ : ℝ} (hx : x₀ ≠ 0) :
    SuperAt (fun w => edgeW D (-((row α r).σ * (row α r).A)) 0 w -
      edgeW D (-((row α r).σ * (row α r).A)) k w) x₀ := by
  obtain ⟨P, M, c, -⟩ := between_jump hL b z hμ hR hD h1 h hk hkv hn hU hx
  apply c.super
  filter_upwards [isOpen_ne.mem_nhds hx] with x hx'
  obtain ⟨p, m, c', hj⟩ := between_jump hL b z hμ hR hD h1 h hk hkv hn hU hx'
  refine ⟨p, m, c', ?_⟩
  have hρ := (eq_pos hL b z r h1 (lt_of_succ h).le x).2
  have hpm : (p - m) / (2*π) ≤ 0 := by rw [hj]; linarith
  have := (div_le_iff₀ (by positivity : 0 < 2*π)).mp hpm
  linarith

theorem between_pos {r k : ℕ} (h1 : 1 ≤ r) (h : ((r+1:ℕ):ℕ∞) ≤ Λ) (hk : 0 < k)
    (hkv : k < (row α r).v) (hn : k ≤ n) (hU : -((row α r).σ * (row α r).A) ∈ U)
    {x₀ : ℝ} (hx : x₀ ≠ 0)
    (hoff : ∀ᶠ w in 𝓝 (x₀ : ℂ), w.im ≠ 0 →
      edgeW D (-((row α r).σ * (row α r).A)) k w < edgeW D (-((row α r).σ * (row α r).A)) 0 w) :
    D (-((row α r).σ * (row α r).A)) k x₀ < D (-((row α r).σ * (row α r).A)) 0 x₀ := by
  have hs := between_super hL b z hμ hR hD h1 h hk hkv hn hU hx
  simpa [edgeW, sub_pos] using hs.pos (hoff.mono fun w hw h0 => sub_pos.2 (hw h0))
end Between

section Arcs
variable (hL : IsLen α Λ) (b z : ℝ) {μ : Measure Cyl} (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ (U n) G n D)
  (hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → offG α r ∈ U ((row α r).u + 2 * (row α r).v))
  (hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ U (row α r).v)
include hL hμ hR hD hU hU'

/-- **All strict inequalities at the tie of row r** (13b_precision.tex:290-295). -/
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
    have t := (super_plane hL b z hμ hR (hD _) h le_rfl (hU r h) hx).pos (by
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
    have a := AF.between_pos hL b z hμ hR (hD _) h3 h (by omega) (by omega) (show i ≤ (row α r).v by omega) (hU' r h3 h) hx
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


#print axioms between_super
#print axioms AF.between_pos
#print axioms AF.arc_dom
end XXZ.AnnalsGibbs.TBA.Original.AF
