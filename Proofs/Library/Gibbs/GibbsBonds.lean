import AnnalsGibbs.GibbsLocality
import Mathlib.Data.Int.Interval

/-! The perturbation may couple the two ends. Only the number of bonds
which fail to commute with it is used. Mathlib4 v4.36.0 (Apache 2.0):
Int.card_Icc and Finset.card_biUnion_le_card_mul. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs
open Product Finset
open scoped Matrix.Norms.L2Operator Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {a b : Finset ℤ} {J : ℝ} {V : Physical n}

def bonds (a b : Finset ℤ) (d : ℕ) :=
  a.filter fun i => ∃ j ∈ b, |i-j| < (d:ℤ)

theorem count_inner (a b : Finset ℤ) (d : ℕ) :
    (bonds a b d).card ≤ b.card * (2*d) := by
  let F := fun j : ℤ => Icc (j-d+1) (j+d-1)
  have hs : bonds a b d ⊆ b.biUnion F := by
    intro i hi
    obtain ⟨_,j,hj,h⟩ := mem_filter.mp hi
    rw [abs_lt] at h
    exact mem_biUnion.mpr ⟨j,hj,mem_Icc.mpr (by omega)⟩
  refine (card_le_card hs).trans (card_biUnion_le_card_mul b F _ ?_)
  intro j _
  simp only [F,Int.card_Icc]
  omega

theorem count_edge (a b : Finset ℤ) (d : ℕ) :
    (bonds a b (d+1) \ bonds a b d).card ≤ b.card * 2 := by
  let F := fun j : ℤ => ({j-d,j+d} : Finset ℤ)
  have hs : bonds a b (d+1) \ bonds a b d ⊆ b.biUnion F := by
    intro i hi
    obtain ⟨hp,hn⟩ := mem_sdiff.mp hi
    obtain ⟨ha,j,hj,h⟩ := mem_filter.mp hp
    have h' : ¬ |i-j| < (d:ℤ) := fun he => hn (mem_filter.mpr ⟨ha,j,hj,he⟩)
    rw [abs_lt] at h h'
    refine mem_biUnion.mpr ⟨j,hj,?_⟩
    simp only [F,mem_insert,mem_singleton]
    omega
  refine (card_le_card hs).trans (card_biUnion_le_card_mul b F _ ?_)
  intro j _
  exact (card_insert_le _ _).trans (by simp)

def supported (a b : Finset ℤ) (T : ℤ → Physical n) (d : ℕ) : Set (Physical n) :=
  {V | ∀ i ∈ a, i ∉ bonds a b d → Commute V (T i)}

def bracket (T : ℤ → Physical n) (V : Physical n) (j : ℤ) := V * T j - T j * V

theorem support_step {d e : ℕ} {T : ℤ → Physical n}
    (hT : ∀ i ∈ a, ∀ j ∈ a, 1 < |i-j| → Commute (T i) (T j))
    (hV : V ∈ supported a b T d) {s : Finset ℤ} (hs : s ⊆ bonds a b e)
    (hd : d ≤ e+1) : (∑ j ∈ s, bracket T V j) ∈ supported a b T (e+1) := by
  intro i hi hfar
  have hdist : ∀ x ∈ b, ¬ |i-x| < ↑(e+1:ℕ) :=
    fun x hx h => hfar (mem_filter.mpr ⟨hi,x,hx,h⟩)
  have hv := hV i hi (by
    intro h
    obtain ⟨_,x,hx,h⟩ := mem_filter.mp h
    exact hdist x hx (by omega))
  apply Commute.sum_left
  intro j hj
  obtain ⟨ha,x,hx,hn⟩ := mem_filter.mp (hs hj)
  have ht : Commute (T j) (T i) := hT j ha i hi (by
    have h := hdist x hx
    rw [abs_lt] at h hn
    by_contra! he
    rw [abs_le] at he
    omega)
  exact (hv.mul_left ht).sub_left (ht.mul_left hv)

theorem sum_bracket_bound {s : Finset ℤ} {T : ℤ → Physical n}
    (hT : ∀ j ∈ s, ‖T j‖ ≤ J) (V : Physical n) :
    ‖∑ j ∈ s, bracket T V j‖ ≤ s.card * (2 * J * ‖V‖) := by
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun j hj => (norm_sub_le _ _).trans ?_
  refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right (hT j hj) (norm_nonneg V)]

#print axioms count_inner
#print axioms count_edge
#print axioms support_step
#print axioms sum_bracket_bound
end XXZ.AnnalsGibbs.Gibbs
end
