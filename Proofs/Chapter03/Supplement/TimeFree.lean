import AFXRec
import Bridge.StepsLocalLaw

/-! 03_gibbs.tex 425. Free XXZ intervals, with both left insertions
supported inside the active interval. -/
noncomputable section
open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace XXZ.AnnalsGibbs.TBA.Bridge.Clu
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Centered
variable {N : ℕ} {J : ℝ} {h : ℕ → Physical N} {l : ℕ}

/-- All free intervals [a,n), with a gap of at least l sites. -/
def freeGapValues (b z Δ J : ℝ) (l : ℕ) : Set ℝ :=
  {v | ∃ (n a p : ℕ) (X X' Y : Physical n), a ≤ p ∧ p + l ≤ n ∧
    Supp {k | a ≤ k ∧ k < p} X ∧ Supp {k | a ≤ k ∧ k < p} X' ∧
    Supp {k | p + l ≤ k} Y ∧ 0 ≤ X ∧ 0 ≤ X' ∧
    mean (segment b z Δ n a (n-a)) X = 1 ∧ mean (segment b z Δ n a (n-a)) X' = 1 ∧
    ‖X‖ ≤ capT J ∧ ‖X'‖ ≤ capT J ∧ ‖Y‖ ≤ 1 ∧
    v = ‖mean (segment b z Δ n a (n-a)) ((X-X') * Y)‖}

def freeGapSup (b z Δ J : ℝ) (l : ℕ) := sSup (freeGapValues b z Δ J l)

theorem free_ham_segment (b z Δ : ℝ) (n a : ℕ) :
    ham (fun i => masked b z Δ n 0 i) a n = segment b z Δ n a (n-a) := by
  unfold ham Gibbs.Bond.segment
  rw [sum_Ico_eq_sum_range]
  refine sum_congr rfl fun i _ => ?_
  unfold masked
  split_ifs <;> first | rfl | omega

variable {b z Δ : ℝ} (hj : Gibbs.Bond.size b z Δ ≤ J)
include hj

/-- Tracing out the unused prefix preserves each mean and mixed mean exactly.
Therefore it gives equality of the two sets of correlation values. -/
theorem freeGapValues_eq (l : ℕ) :
    freeGapValues b z Δ J l = gapValues (fun n i => masked b z Δ n 0 i) J l := by
  ext v
  constructor
  · rintro ⟨n,a,p,X,X',Y,hap,hN,hs,hs',hy,hx,hx',hm,hm',hx1,hx2,hy1,rfl⟩
    have hsub : {k : ℕ | a ≤ k ∧ k < p} ⊆ {k | k < p} := by intro i hi; exact hi.2
    refine ⟨n,a,p,X,X',Y,hap,hN,hs.mono hsub,hs'.mono hsub,
      hy,hx,hx',?_,?_,hx1,hx2,hy1,?_⟩
    · rwa [free_ham_segment]
    · rwa [free_ham_segment]
    · rw [free_ham_segment, Matrix.sub_mul, mean_sub]
  · rintro ⟨n,a,p,X,X',Y,hap,hN,hs,hs',hy,hx,hx',hm,hm',hx1,hx2,hy1,rfl⟩
    let K := ham (fun i => masked b z Δ n 0 i) a n
    have hh := Steps.free_links b z Δ hj n
    have h0 : IsSelfAdjoint (0 : Physical n) := IsSelfAdjoint.zero _
    have hs0 : Supp {k | k < a} (0 : Physical n) := Supp.zero
    have han : a ≤ n := by omega
    have ec (W : Physical n) : mean K W = mean K (cond 0 a W) := by
      have he := mean_cond h0 hs0 han (ham_self hh a n) (ham_right hh a n) W
      rwa [zero_add] at he
    have em (W : Physical n) : mean K (W * Y) = mean K (cond 0 a W * Y) := by
      rw [ec (W * Y), cond_mul h0 hs0 (hy.right (by omega))]
    refine ⟨n,a,p,cond 0 a X,cond 0 a X',Y,hap,hN,
      cond_supp h0 hs0 han hap hs,cond_supp h0 hs0 han hap hs',hy,
      cond_nonneg h0 hx,cond_nonneg h0 hx',?_,?_,
      (cond_norm h0 hs0 han (IsSelfAdjoint.of_nonneg hx)).trans hx1,
      (cond_norm h0 hs0 han (IsSelfAdjoint.of_nonneg hx')).trans hx2,hy1,?_⟩
    · rw [← free_ham_segment]; exact (ec X).symm.trans hm
    · rw [← free_ham_segment]; exact (ec X').symm.trans hm'
    · rw [← free_ham_segment, Matrix.sub_mul, mean_sub]
      exact congrArg norm (congrArg₂ (· - ·) (em X) (em X'))

theorem free_gap_bounds (l : ℕ) : 0 ≤ freeGapSup b z Δ J l ∧ freeGapSup b z Δ J l ≤ 2 := by
  unfold freeGapSup
  rw [freeGapValues_eq hj]
  exact gapSup_mem (Steps.free_links b z Δ hj) l

/-- The exact finite recurrence, with ε = gain J and C = 12 errC J. -/
theorem free_gap_recurrence {r : ℕ} (hr : errC J * (2:ℝ)⁻¹ ^ r ≤ gain J / 2)
    (hl : 2*r+2 ≤ l) :
    freeGapSup b z Δ J l ≤ (1 - gain J / 2) * freeGapSup b z Δ J (l - 2*r - 2) +
      12 * errC J * (∑ s ∈ Ico r (l-r-2), (2:ℝ)⁻¹ ^ s * freeGapSup b z Δ J (l-r-s-3)) +
      12 * errC J * (2:ℝ)⁻¹ ^ (l-r-2) := by
  simp_rw [freeGapSup, freeGapValues_eq hj]
  exact gapSup_recurrence (Steps.free_links b z Δ hj) hr hl

#print axioms free_ham_segment
#print axioms freeGapValues_eq
#print axioms free_gap_bounds
#print axioms free_gap_recurrence
end XXZ.AnnalsGibbs.TBA.Bridge.Clu

