import AnnalsGibbs.ClaudeTBATruncF
import AnnalsGibbs.ClaudeTBATieP

/-!
The common margin for the rows of the table, Δ < 1 (13b_precision.tex:90-188 and 259-263; Lemma 4.4).

The strict comparison of the edges for the potential of the measure (1.6), `Ang.tie_easyPlane` and `Ang.tie_irrational`, gives one
margin γ > 0 for all arcs of the rows 1, …, N, and for all arcs of a finite table with both types of the last pair, on a
neighbourhood of a compact set of points w with Re w ≠ 0.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Trunc
open Seg Lim Axis Raw Ang Plane Smooth

variable {α : ℝ} {J : ℕ} {Λ : ℕ∞}

/-! ### The common margin at equilibrium -/

/-- **The common margin for the potential of the measure (1.6)** (13b_precision.tex:90-188).  Let B be a finite list of arcs
whose end edges are strictly closer to π than the edges between them at every point of the compact set K, x ≠ 0 on K.  If α is
irrational and z = 0, let moreover none of the edges of the arcs have the height π on K.  Then there are a neighbourhood U of K
and a γ > 0 such that both end edges exceed the edges between them by γ almost everywhere on U. -/
theorem margin_equilibrium (h0 : 0 < α) (h1 : α ≤ 1/2) (hL : IsLen α Λ) (b z : ℝ) {B : Finset (ℂ × ℕ × ℕ)}
    (hB : ∀ q ∈ B, q.2.1 < q.2.2) {K : Set ℂ} (hK : IsCompact K) (hK0 : ∀ q ∈ B, ∀ w ∈ K, (w + q.1).re ≠ 0)
    (hc : ∀ q ∈ B, ∀ w ∈ K, Closer (π*α) q w) (ha : Λ = ⊤ → z = 0 → ∀ q ∈ B, ∀ w ∈ K, ∀ l, q.2.1 ≤ l → l ≤ q.2.2 →
      dpi ((w + q.1).im + 2*l*(π*α)) ≠ 0) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ (∀ q ∈ B, ∀ w ∈ U, (w + q.1).re ≠ 0) ∧ ∃ γ > 0, ∀ q ∈ B, ∀ l, q.2.1 < l → l < q.2.2 →
      ∀ᵐ w : ℂ, w ∈ U → γ ≤ min (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
          (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
        edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*l*(π*α)) := by
  haveI : IsFiniteMeasure (cylE α b z) := by rw [cylE_eq hL]; exact cylT_fin hL (eqComp hL b z)
  have hV := VC_meas (cylE α b z)
  by_cases h : Λ ≠ ⊤ ∨ z ≠ 0
  · exact margin_uniform (adm := fun _ _ => True) (F := fun θ k x => edgePlane (π*α) (VC (cylE α b z)) x (θ + 2*k*(π*α)))
      (c := fun _ _ => 0) hV (fun θ n _ S => (tie_easyPlane hL b z h rfl).2.2.1 θ n S)
      (fun θ => ae_of_all _ fun x k => (sub_zero _).symm) hB hK hK0 hc fun _ _ _ _ => ⟨trivial, trivial⟩
  · push Not at h
    obtain ⟨hΛ, hz⟩ := h
    have hi : Irrational α := (len_eq_top_iff h0 h1).1 (by rw [← hL.eq_len, hΛ])
    obtain ⟨⟨g1, _⟩, _, _, g2, _⟩ := tie_irrational h0 h1 hi b z rfl rfl
    refine margin_uniform (adm := fun θ n => ∀ j ≤ n, dpi (θ + 2*j*(π*α)) ≠ 0) (F := edgeDiff α (rhoE ⊤ α b z))
      (c := fun θ x => edgePlane (π*α) (VC (cylE α b z)) x θ) hV (fun θ n h S => g2 θ n h S) g1 hB hK hK0 hc fun q hq w hw => ?_
    have h3 := ha hΛ hz q hq w hw
    have h4 := hB q hq
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · have := h3 (q.2.1 + j) (by omega) (by omega)
      rwa [show (w + q.1).im + 2 * ((q.2.1 + j : ℕ) : ℝ) * (π*α) = (w + q.1).im + 2*q.2.1*(π*α) + 2*j*(π*α) by
        push_cast; ring] at this
    · have := h3 (q.2.1 + 1 + j) (by omega) (by omega)
      rwa [show (w + q.1).im + 2 * ((q.2.1 + 1 + j : ℕ) : ℝ) * (π*α) = (w + q.1).im + 2*(q.2.1+1 : ℕ)*(π*α) + 2*j*(π*α) by
        push_cast; ring] at this

theorem c_mono (hL : IsLen α Λ) {i j : ℕ} (h : i ≤ j) : (row α j).c ≤ (row α i).c :=
  Nat.le_induction le_rfl (fun k _ ih => (next_c_le hL k).1.trans ih) j h

theorem next_dist (h : α ≤ 1/2) (j : ℕ) : (row α (j+1)).d = |(row α j).A - 2 * (row α j).c| := by
  rw [row_succ h j, Step.next_d, abs_sub_comm]
  congr 1
  unfold Step.d
  ring

/-- **The rows 1, …, N of a table with more than N rows**: the common margin for all their arcs, for a compact set K in
Re w ≠ 0, |Im w| < πc_{N+1}; at irrational angles with z = 0 also |Im w| ≠ πd_{j+1}, j ≤ N, on K. -/
theorem margin_rowsN (h0 : 0 < α) (h1 : α ≤ 1/2) (hL : IsLen α Λ) (b z : ℝ) {N : ℕ} (hN : ((N+1 : ℕ) : ℕ∞) ≤ Λ) {K : Set ℂ}
    (hK : IsCompact K) (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α (N+1)).c)
    (hKd : Λ = ⊤ → z = 0 → ∀ w ∈ K, ∀ j, 1 ≤ j → j ≤ N → |w.im| ≠ π * (row α (j+1)).d) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ (∀ q ∈ rowsN α N, ∀ w ∈ U, (w + q.1).re ≠ 0) ∧ ∃ γ > 0, ∀ q ∈ rowsN α N, ∀ l, q.2.1 < l → l < q.2.2 →
      ∀ᵐ w : ℂ, w ∈ U → γ ≤ min (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
          (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
        edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*l*(π*α)) := by
  have hπ := Real.pi_pos
  have hA : Adm α (N+1) := hL.adm (by omega) hN
  -- the strip of each row
  have hs : ∀ j, 1 ≤ j → j ≤ N → 0 < (row α j).d ∧ ∀ w ∈ K, |w.im| < π * min (row α j).c (row α j).d := fun j h2 h3 => by
    have hd : (row α (j+1)).c = min (row α j).c (row α j).d := by rw [row_succ h1, Step.next_c]
    refine ⟨hA.d_pos j h2 (by omega), fun w hw => ?_⟩
    rw [← hd]
    exact (hK0 w hw).2.trans_le (mul_le_mul_of_nonneg_left (c_mono hL (by omega)) hπ.le)
  refine margin_equilibrium h0 h1 hL b z (fun q hq => ?_) hK (fun q hq w hw => ?_) (fun q hq w hw => ?_)
    fun hΛ hz q hq w hw l _ hl => ?_
  all_goals obtain ⟨j, ⟨h2, h3⟩, h4⟩ := mem_rowsN.1 hq
  · exact (rowArcs_spec hA h2 (by omega) h4).2.1
  · rw [(rowArcs_spec hA h2 (by omega) h4).1, Complex.add_re, rowTau_re, add_zero]; exact (hK0 w hw).1
  · exact closer_row hA h2 (by omega) (hs j h2 h3).1 ((hs j h2 h3).2 w hw) q h4
  · obtain ⟨h5, _, h6⟩ := rowArcs_spec hA h2 (by omega) h4
    rw [h5]
    refine off_row hA h2 (by omega) (hs j h2 h3).1 ((hs j h2 h3).2 w hw) ?_ (hl.trans h6)
    have h7 := hKd hΛ hz w hw j h2 h3
    rwa [next_dist h1 j] at h7

/-- **All rows of a finite table**: the common margin for the arcs of the ordinary rows and of both types of the last pair, for a
compact set K in Re w ≠ 0, |Im w| < πc_J = π/s. -/
theorem margin_rowsJ (hJ : Complete α J) (b z : ℝ) {K : Set ℂ} (hK : IsCompact K)
    (hK0 : ∀ w ∈ K, w.re ≠ 0 ∧ |w.im| < π * (row α J).c) :
    ∃ U, IsOpen U ∧ K ⊆ U ∧ (∀ q ∈ rowsJ α J, ∀ w ∈ U, (w + q.1).re ≠ 0) ∧ ∃ γ > 0, ∀ q ∈ rowsJ α J, ∀ l, q.2.1 < l → l < q.2.2 →
      ∀ᵐ w : ℂ, w ∈ U → γ ≤ min (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.1*(π*α)))
          (edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*q.2.2*(π*α))) -
        edgePlane (π*α) (VC (cylE α b z)) (w + q.1).re ((w + q.1).im + 2*l*(π*α)) := by
  have hπ := Real.pi_pos
  have hs : ∀ j, 1 ≤ j → j < J → ∀ w ∈ K, |w.im| < π * min (row α j).c (row α j).d := fun j h2 h3 w hw => by
    have hd : (row α (j+1)).c = min (row α j).c (row α j).d := by rw [row_succ hJ.le_half, Step.next_c]
    rw [← hd]
    exact (hK0 w hw).2.trans_le (mul_le_mul_of_nonneg_left (c_mono hJ.isLen (by omega)) hπ.le)
  refine margin_equilibrium hJ.pos hJ.le_half hJ.isLen b z (fun q hq => ?_) hK (fun q hq w hw => ?_) (fun q hq w hw => ?_)
    fun hΛ => absurd hΛ (ENat.natCast_ne_top J)
  all_goals rcases mem_rowsJ.1 hq with ⟨j, ⟨h2, h3⟩, h4⟩ | h4
  · exact (rowArcs_spec hJ.toAdm h2 h3.le h4).2.1
  · exact (lastArcs_spec hJ h4).2
  · rw [(rowArcs_spec hJ.toAdm h2 h3.le h4).1, Complex.add_re, rowTau_re, add_zero]; exact (hK0 w hw).1
  · rw [Complex.add_re, (lastArcs_spec hJ h4).1, add_zero]; exact (hK0 w hw).1
  · exact closer_row hJ.toAdm h2 h3.le (hJ.d_pos j h2 h3) (hs j h2 h3 w hw) q h4
  · exact closer_last hJ (hK0 w hw).2 q h4

#print axioms margin_equilibrium
#print axioms margin_rowsN
#print axioms margin_rowsJ
end XXZ.AnnalsGibbs.TBA.Trunc
end
