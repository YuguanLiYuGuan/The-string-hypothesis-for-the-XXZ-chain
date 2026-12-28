import AFOSixSuper
import Original56.TieMargin
import AnnalsGibbs.ClaudeTBATruncF

/-! The actual four comparison intervals, and the two complementary
intervals in either order at a rational angle, in the indexing of Trunc. -/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal
namespace XXZ.AnnalsGibbs.TBA.Original.AF
open Lim Seg Plane Ang Ang.Tie Har Trunc
open Axis (Cyl VC mC)
variable {α : ℝ} {Λ : ℕ∞}

/-- Both ends dominate each strict interior edge of this interval.
The first height is expressed relative to π, in units of π. -/
def StrictOnArc (U : ℕ → Set ℝ) (D : ℝ → ℕ → ℝ → ℝ) (q : ℂ × ℕ × ℕ) : Prop :=
  q.1.re = 0 ∧ ∃ p : ℝ, q.1.im = π * (p+1) ∧ ∃ n : ℕ, p ∈ U n ∧ q.2.2 ≤ n ∧
    ∀ x : ℝ, x ≠ 0 → ∀ k : ℕ, q.2.1 < k → k < q.2.2 →
      D p k x < min (D p q.2.1 x) (D p q.2.2 x)

section Rows
variable (hL : IsLen α Λ) (b : ℝ) {z : ℝ} (z0 : z ≤ 0) {μ : Measure Cyl} [IsFiniteMeasure μ]
  (hμ : μ.map reflCyl = μ)
  (hR : ∀ r : ℕ, 1 ≤ r → (r:ℕ∞) ≤ Λ → DRow α (Ang.hE Λ α b z) μ r)
  {U : ℕ → Set ℝ} {G : ℝ → ℝ → Prop} {D : ℝ → ℕ → ℝ → ℝ} (hD : ∀ n, DV α μ (U n) G n D)
  (hU : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ → offG α r ∈ U ((row α r).u + 2 * (row α r).v))
  (hU' : ∀ r : ℕ, 1 ≤ r → ((r+1:ℕ):ℕ∞) ≤ Λ → -((row α r).σ * (row α r).A) ∈ U (row α r).v)
include hL z0 hμ hR hD hU hU'

/-- Reindex a previously compared arc after a translation and full periods. -/
theorem reindex {p x : ℝ} {i d n : ℕ} (hp : p ∈ U n) (hd : i+d ≤ n) (hx : x ≠ 0)
    (h : d = 1 ∨ ∃ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ Λ ∧ d = (row α r).u + 2*(row α r).v ∧
      ∃ m : ℤ, p + 2*i*α = offG α r + 2*m) :
    ∀ k : ℕ, i < k → k < i+d → D p k x < min (D p i x) (D p (i+d) x) := by
  intro k hk hk'
  rcases h with rfl | ⟨r, hr, rfl, h⟩
  · omega
  obtain ⟨j, rfl⟩ : ∃ j, k = i+j := ⟨k-i, by omega⟩
  have hoff := offArc_DV hL b z0 hμ hR hD hU hU' hx
  have h₁ := AF.arc_dom hL b z hμ hR hD hU hU' hx hoff hr (k := j) (by omega) (by omega)
  have h₂ := DV_rebase (hD _) (hD _) hp (hU r hr) (i := i) (k := j) (by omega) (by omega) h hx
  have h₃ := DV_rebase (hD _) (hD _) hp (hU r hr) hd le_rfl h hx
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp h₁
  exact lt_min (by linarith) (by linarith)

theorem middle {p x : ℝ} {i j n : ℕ} (hp : p ∈ U n) (hd : i+(row α j).u ≤ n)
    (hj : 1 ≤ j) (hj' : (j:ℕ∞) ≤ Λ) (hx : x ≠ 0)
    (he : ∃ m : ℤ, p + 2*i*α = (row α j).σ * (row α j).A + 2*m) :
    ∀ k : ℕ, i < k → k < i+(row α j).u → D p k x < min (D p i x) (D p (i+(row α j).u) x) := by
  apply reindex hL b z0 hμ hR hD hU hU' hp hd hx
  rcases run_back hL hj hj' with h | ⟨r, hr, hσ, hu⟩
  · exact .inl h
  have h : ((r+1:ℕ):ℕ∞) ≤ Λ := (Nat.cast_le.2 hr.lt.le).trans hj'
  obtain ⟨m, hm⟩ := he
  obtain ⟨m₀, -, -, -, g₀, -⟩ := steps_tie hL h
  exact .inr ⟨r, h, hu, m - m₀, by rw [hm, g₀, dG_next, hσ, hr.A_eq]; push_cast; ring⟩

/-- All four intervals in the ordinary row. -/
theorem ordinary {j : ℕ} (hj : 1 ≤ j) (h : ((j+1:ℕ):ℕ∞) ≤ Λ) {q : ℂ × ℕ × ℕ}
    (hq : q ∈ rowArcs α j) : StrictOnArc U D q := by
  have hj' := (lt_of_succ h).le
  obtain ⟨h₁, -, h₂⟩ := rowArcs_spec (hL.adm hj hj') hj le_rfl hq
  refine ⟨by rw [h₁, rowTau_re], offG α j, ?_, _, hU j h, h₂, ?_⟩
  · rw [h₁]; simp [rowTau, offG, tU]; ring
  intro x hx
  obtain ⟨n₀, n₁, n₂, n₃, e0, e1, e2, e3⟩ := steps_tie hL h
  have hoff := offArc_DV hL b z0 hμ hR hD hU hU' hx
  have full := fun k => AF.arc_dom hL b z hμ hR hD hU hU' hx hoff h (k := k)
  have right : ∀ i : ℕ, (row α j).u + (row α j).v < i → i < (row α j).u + 2 * (row α j).v →
      D (offG α j) i x < D (offG α j) ((row α j).u + (row α j).v) x := by
    intro i h1 h2
    obtain ⟨k, rfl⟩ : ∃ k, i = (row α j).u + (row α j).v + k := ⟨i - ((row α j).u + (row α j).v), by omega⟩
    have a := AF.between_pos hL b z hμ hR (hD _) hj h (by omega) (by omega) (show k ≤ (row α j).v by omega)
      (hU' j hj h) hx (hoff.2 j hj h k (by omega) (by omega))
    have c := DV_rebase (hD _) (hD _) (hU j h) (hU' j hj h) (i := (row α j).u + (row α j).v) (k := k) h2.le
      (by omega) ⟨n₂, e2⟩ hx
    linarith
  simp only [rowArcs, Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only
  · rw [add_comm (row α j).u (row α j).v]
    exact middle hL b z0 hμ hR hD hU hU' (hU j h) (by omega) hj hj' hx ⟨n₁, e1⟩
  · intro k hk hk'
    refine lt_min (lt_min_iff.mp (full k hk (by omega))).1 ?_
    rw [DV_neg hμ (hD _) (hU j h) (k := k) (k' := (row α j).u + 2*(row α j).v - k)
      (by omega) (by omega) ⟨n₀+n₃, by rw [Nat.cast_sub (by omega)]; push_cast at e3 ⊢; linear_combination e0 + e3⟩ hx,
      DV_neg hμ (hD _) (hU j h) (k := (row α j).v) (k' := (row α j).u + (row α j).v)
      (by omega) (by omega) ⟨n₁+n₂, by rw [e1,e2]; push_cast; ring⟩ hx]
    exact right _ (by omega) (by omega)
  · exact full
  · exact fun k hk hk' => lt_min (right k hk hk') (lt_min_iff.mp (full k (by omega) hk')).2
end Rows

#print axioms AF.reindex
#print axioms AF.middle
#print axioms AF.ordinary
end XXZ.AnnalsGibbs.TBA.Original.AF
