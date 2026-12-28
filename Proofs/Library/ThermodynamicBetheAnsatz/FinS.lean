import AnnalsGibbs.ClaudeTBAJumpS
import AnnalsGibbs.ClaudeTBARel

/-!
The recursion (4.35) summed along a finite table and closed by the terminal equations (4.36).  With F = Ĥ the transforms of the
holes, gF(k,s) = sinh(k(π-s)) X_{D_1} + 2 Σ_{πA_i > s} σ_i ρ̂_i sinh(k(s-πA_i)), the sum over all species, + and - included.
It equals the combination of the three X of row r for πA_r < s < π(A_r+c_r), and sinh(ks) X_{D_J} for s < πc_J.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {J : ℕ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem Complete.c_eq (h : Complete α J) : (row α J).c = (row α J).A := (sub_eq_zero.1 h.d_last).symm

theorem ft_holes_last (h : Complete α J) (C : Competitor α J T ρ τ) (k : ℝ) :
    ft (holes J T ρ τ J) k = ft (T J) k - ft (ρ J) k + ft τ k := by
  have i1 := ft_int (C.int_T J h.one_le le_rfl) k
  have i2 := ft_int (C.int_ρ J h.one_le le_rfl) k
  have i3 := ft_int (C.int_τ J rfl) k
  have h1 := integral_add (i1.sub i2) i3
  have h2 := integral_sub i1 i2
  simp only [Pi.sub_apply] at h1
  unfold ft
  rw [← h2, ← h1]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  unfold holes
  rw [ite_eq_left rfl]
  push_cast; ring

/-- The difference of the two equations (4.36). -/
theorem Competitor.jump_last (h : Complete α J) (C : Competitor α J T ρ τ) (k : ℝ) :
    2 * Ch (row α J).c k * XD α k (Fh J T ρ τ k) J - XU α k (Fh J T ρ τ k) J - XV α k (Fh J T ρ τ k) J =
      2 * (row α J).σ * (ft (ρ J) k - ft τ k) := by
  obtain ⟨j1, j2⟩ := C.jump_terminal h rfl k
  have j3 := ft_holes_last h C k
  linear_combination j1 - j2 - 2 * ((row α J).σ : ℂ) * j3

/-- The combination of the last row. -/
theorem Competitor.comb_last (h : Complete α J) (C : Competitor α J T ρ τ) (k s : ℝ) :
    comb α (Fh J T ρ τ k) k s J = Real.sinh (k * s) * XD α k (Fh J T ρ τ k) J -
      2 * (((row α J).σ * Real.sinh (k * (s - π * (row α J).A)) : ℝ) : ℂ) * (ft (ρ J) k - ft τ k) := by
  have j := C.jump_last h k
  have e : Real.sinh (k * s) + Real.sinh (k * (s - π * ((row α J).A + (row α J).A))) =
      2 * Ch (row α J).A k * Real.sinh (k * (s - π * (row α J).A)) := by
    unfold Ch
    rw [show k * s = k * (s - π * (row α J).A) + π * (row α J).A * k by ring,
      show k * (s - π * ((row α J).A + (row α J).A)) = k * (s - π * (row α J).A) - π * (row α J).A * k by ring,
      Real.sinh_add, Real.sinh_sub]
    ring
  have e' := congrArg (fun y : ℝ => (y : ℂ)) e
  beta_reduce at e'
  unfold comb
  rw [h.c_eq] at j ⊢
  push_cast at e' j ⊢
  linear_combination -XD α k (Fh J T ρ τ k) J * e' - Complex.sinh (k * (s - π * (row α J).A)) * j

/-- X_{D_1} = 2 Σ_i σ_i S_{A_i} ρ̂_i over the species of a finite table. -/
theorem Competitor.first_row_fin (h : Complete α J) (C : Competitor α J T ρ τ) (k : ℝ) :
    Real.sinh (k * π) * XD α k (Fh J T ρ τ k) 1 =
      2 * ∑ j ∈ Finset.range J, (((row α (j+1)).σ * Real.sinh (k * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k -
        2 * (((row α J).σ * Real.sinh (k * (π * (row α J).A)) : ℝ) : ℂ) * ft τ k := by
  obtain ⟨t, ht⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  have h1 := C.comb_eq h.isLen k 0 t (by rw [ht])
  have h2 := C.comb_last h k 0
  rw [← ht] at h1
  rw [h2] at h1
  have e : ∀ A : ℝ, Real.sinh (k * (0 - π * A)) = -Real.sinh (k * (π * A)) := fun A => by
    rw [← Real.sinh_neg]; congr 1; ring
  simp only [e] at h1
  rw [mul_zero, Real.sinh_zero, Complex.ofReal_zero, zero_mul, zero_sub, sub_zero] at h1
  have e2 : ∑ j ∈ Finset.range J, (((row α (j+1)).σ * Real.sinh (k * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k =
      ∑ j ∈ Finset.range t, (((row α (j+1)).σ * Real.sinh (k * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k +
        (((row α J).σ * Real.sinh (k * (π * (row α J).A)) : ℝ) : ℂ) * ft (ρ J) k := by
    conv_lhs => rw [ht, Finset.sum_range_succ, ← ht]
  have e3 : ∑ j ∈ Finset.range t, (((row α (j+1)).σ * -Real.sinh (k * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k =
      -∑ j ∈ Finset.range t, (((row α (j+1)).σ * Real.sinh (k * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast; ring
  rw [e3] at h1
  rw [e2]
  push_cast at h1 ⊢
  linear_combination -h1

/-- sinh(k(π-s)) X_{D_1} + 2 Σ_{πA_i > s} σ_i ρ̂_i sinh(k(s-πA_i)). -/
def gF (α : ℝ) (J : ℕ) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (k s : ℝ) : ℂ :=
  Real.sinh (k * (π - s)) * XD α k (Fh J T ρ τ k) 1 + 2 * ∑ j ∈ Finset.range J, tailT α ρ k s j -
    if s < π * (row α J).A then 2 * (((row α J).σ * Real.sinh (k * (s - π * (row α J).A)) : ℝ) : ℂ) * ft τ k else 0

/-- The rows up to r+1 when s lies in the interval of row r+1. -/
theorem sum_tail (h : Complete α J) (k : ℝ) {s : ℝ} {r : ℕ} (hr : r + 1 ≤ J) (h1 : π * (row α (r+1)).A < s)
    (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c)) : ∑ j ∈ Finset.range J, tailT α ρ k s j =
      ∑ j ∈ Finset.range r, (((row α (j+1)).σ * Real.sinh (k * (s - π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
  have hπ := Real.pi_pos
  have hL := h.isLen
  symm
  refine Finset.sum_subset_zero_on_sdiff (Finset.range_mono (by omega)) (fun j hj => ?_) fun j hj => ?_
  · rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hj
    unfold tailT
    rw [ite_eq_right]
    rw [not_lt]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hπ.le) h1.le
    rcases (show r ≤ j by omega).eq_or_lt with h3 | h3
    · rw [h3]
    · exact (hL.A_strict (by omega) (show r + 1 < j + 1 by omega) (by exact_mod_cast (show j + 1 ≤ J by omega))).le
  · have hj' := Finset.mem_range.1 hj
    unfold tailT
    rw [ite_eq_left]
    refine h2.trans_le (mul_le_mul_of_nonneg_left ?_ hπ.le)
    rw [A_pred α (show 1 ≤ r by omega)]
    rcases (show j + 1 ≤ r by omega).eq_or_lt with h3 | h3
    · rw [h3]
    · exact (hL.A_strict (by omega) h3 (by exact_mod_cast (show r ≤ J by omega))).le

theorem Competitor.comb_gF (h : Complete α J) (C : Competitor α J T ρ τ) (k : ℝ) {s : ℝ} {r : ℕ} (hr : r + 1 ≤ J)
    (h1 : π * (row α (r+1)).A < s) (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c)) :
    comb α (Fh J T ρ τ k) k s (r+1) = gF α J T ρ τ k s := by
  have hπ := Real.pi_pos
  have hL := h.isLen
  have hn : ¬ s < π * (row α J).A := by
    rw [not_lt]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hπ.le) h1.le
    rcases hr.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (hL.A_strict (by omega) h3 le_rfl).le
  unfold gF
  rw [C.comb_eq hL k s r (by exact_mod_cast hr), sum_tail h k hr h1 h2, ite_eq_right hn, sub_zero]

theorem Competitor.last_gF (h : Complete α J) (C : Competitor α J T ρ τ) (k : ℝ) {s : ℝ} (hs : s < π * (row α J).A) :
    Real.sinh (k * s) * XD α k (Fh J T ρ τ k) J = gF α J T ρ τ k s := by
  have hπ := Real.pi_pos
  have hL := h.isLen
  obtain ⟨t, ht⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
  have h1 := C.comb_eq hL k s t (by rw [ht])
  have h2 := C.comb_last h k s
  rw [← ht, h2] at h1
  have e : ∑ j ∈ Finset.range J, tailT α ρ k s j =
      ∑ j ∈ Finset.range t, (((row α (j+1)).σ * Real.sinh (k * (s - π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k +
        (((row α J).σ * Real.sinh (k * (s - π * (row α J).A)) : ℝ) : ℂ) * ft (ρ J) k := by
    have e1 : ∀ j ∈ Finset.range J, tailT α ρ k s j =
        (((row α (j+1)).σ * Real.sinh (k * (s - π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k := fun j hj => by
      have hj' := Finset.mem_range.1 hj
      unfold tailT
      rw [ite_eq_left]
      refine hs.trans_le (mul_le_mul_of_nonneg_left ?_ hπ.le)
      rcases (show j + 1 ≤ J by omega).eq_or_lt with h3 | h3
      · rw [h3]
      · exact (hL.A_strict (by omega) h3 le_rfl).le
    rw [Finset.sum_congr rfl e1]
    conv_lhs => rw [ht, Finset.sum_range_succ, ← ht]
  unfold gF
  rw [ite_eq_left hs, e]
  linear_combination h1

#print axioms Competitor.first_row_fin
#print axioms Competitor.comb_gF
#print axioms Competitor.last_gF
end XXZ.AnnalsGibbs.TBA.Plane
end
