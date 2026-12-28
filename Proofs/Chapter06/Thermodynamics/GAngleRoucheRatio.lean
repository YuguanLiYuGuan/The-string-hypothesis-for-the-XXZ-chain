import XXZ.PhaseFourGAngleRouche
import XXZ.PhaseFourGAngleAssignmentCounts
import Mathlib.Tactic.FieldSimp

/-! Step 70, step70_assignment.md §4. Vertices L,…,R+1 and
edges L,…,R of a fixed finite segment. A fusion function T[b,d]
is analytic on a neighborhood of the compact set. Its formula
as a sum of rational expressions is used only on the boundary. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour

structure Segment (K : Set ℂ) (L R : ℕ) where
  Q : ℕ → ℂ → ℂ
  h : ℕ → ℂ → ℂ
  T : ℕ → ℕ → ℂ → ℂ
  compact : IsCompact K
  vertex : ∀ i, L ≤ i → i ≤ R+1 → AnalyticOnNhd ℂ (Q i) K
  vertex_ne : ∀ i, L ≤ i → i ≤ R+1 → ∀ z ∈ frontier K, Q i z ≠ 0
  site : ∀ i, L ≤ i → i ≤ R → AnalyticOnNhd ℂ (h i) K
  site_ne : ∀ i, L ≤ i → i ≤ R → ∀ z ∈ K, h i z ≠ 0
  analytic : ∀ b d, L ≤ b → b < d → d ≤ R+1 → AnalyticOnNhd ℂ (T b d) K
  formula : ∀ b d, L ≤ b → b < d → d ≤ R+1 → ∀ z ∈ frontier K,
    T b d z = Q b z * Q d z * ∑ i ∈ Finset.Ico b d, h i z / (Q i z * Q (i+1) z)

/-- Edge j is strictly larger than each other edge on the segment from i to j. -/
def Higher (H : ℕ → ℝ) (i j : ℕ) : Prop :=
  i ≠ j ∧ ∀ k ∈ uIcc i j, k ≠ j → H k < H j

namespace Segment

variable {K : Set ℂ} {L R b d j e : ℕ} {H : ℕ → ℝ} {ε δ : ℝ} {z : ℂ}
  (D : Segment K L R)

def Y (i : ℕ) (z : ℂ) := D.h i z / (D.Q i z * D.Q (i+1) z)

def ratio (b d j : ℕ) (z : ℂ) := D.T b d z / (D.Q b z * D.Q d z * D.Y j z)

def psi (b e : ℕ) (z : ℂ) :=
  D.T b e z * D.T L R z * D.T (e+1) (R+1) z /
    (D.h e z * D.h R z * D.T L b z)

def q (i : ℕ) := (Rouche.count (D.Q i) K).toNat

def Dominates (H : ℕ → ℝ) (ε : ℝ) : Prop :=
  ∀ i j, L ≤ i → i ≤ R → L ≤ j → j ≤ R → Higher H i j →
    ∀ z ∈ frontier K, ‖D.Y i z / D.Y j z‖ ≤ ε

theorem h_ne (hj : L ≤ j) (hj' : j ≤ R) (hz : z ∈ frontier K) : D.h j z ≠ 0 :=
  D.site_ne j hj hj' z (D.compact.isClosed.frontier_subset hz)

theorem Y_ne (hj : L ≤ j) (hj' : j ≤ R) (hz : z ∈ frontier K) : D.Y j z ≠ 0 :=
  div_ne_zero (D.h_ne hj hj' hz)
    (mul_ne_zero (D.vertex_ne j hj (by omega) z hz) (D.vertex_ne _ (by omega) (by omega) z hz))

theorem ratio_eq (hb : L ≤ b) (hd : d ≤ R+1) (hj : b ≤ j) (hj' : j < d)
    (hz : z ∈ frontier K) :
    D.ratio b d j z = ∑ i ∈ Finset.Ico b d, D.Y i z / D.Y j z := by
  have h0 := mul_ne_zero (D.vertex_ne b hb (by omega) z hz)
    (D.vertex_ne d (by omega) hd z hz)
  rw [ratio,D.formula b d hb (by omega) hd z hz,mul_div_mul_left _ _ h0,
    ← Finset.sum_div]
  rfl

theorem sum_bound {s : Finset ℕ} (hu : D.Dominates H ε) (he : 0 ≤ ε)
    (hs : ∀ i ∈ s, L ≤ i ∧ i ≤ R ∧ Higher H i j)
    (hj : L ≤ j) (hj' : j ≤ R) (hz : z ∈ frontier K) :
    ‖∑ i ∈ s, D.Y i z / D.Y j z‖ ≤ ((R:ℝ)+1)*ε := by
  have hsub : s ⊆ Finset.range (R+1) :=
    fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hs i hi).2.1)
  have hcard : (s.card:ℝ) ≤ (R:ℝ)+1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
  calc
    _ ≤ ∑ _i ∈ s, ε := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi =>
        hu i j (hs i hi).1 (hs i hi).2.1 hj hj' (hs i hi).2.2 z hz)
    _ = (s.card:ℝ)*ε := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hcard he

theorem unique_bound (hu : D.Dominates H ε) (he : 0 ≤ ε)
    (hb : L ≤ b) (hd : d ≤ R+1) (hj : b ≤ j) (hj' : j < d)
    (hmax : ∀ i, b ≤ i → i < d → i ≠ j → H i < H j) (hz : z ∈ frontier K) :
    ‖D.ratio b d j z-1‖ ≤ ((R:ℝ)+1)*ε := by
  rw [D.ratio_eq hb hd hj hj' hz,
    ← Finset.add_sum_erase _ _ (Finset.mem_Ico.mpr ⟨hj,hj'⟩),
    div_self (D.Y_ne (by omega : L ≤ j) (by omega) hz),add_sub_cancel_left]
  refine D.sum_bound hu he ?_ (by omega) (by omega) hz
  intro i hi
  obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hi
  obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp hin
  refine ⟨by omega,by omega,hne,?_⟩
  intro k hk hn
  have hh : k ∈ Icc b (d-1) := uIcc_subset_Icc
    (show i ∈ Icc b (d-1) from ⟨h1,by omega⟩)
    (show j ∈ Icc b (d-1) from ⟨hj,by omega⟩) hk
  exact hmax k hh.1 (by have := hh.2; omega) hn

theorem double_bound (hu : D.Dominates H ε) (he : 0 ≤ ε)
    (hb : L ≤ b) (he' : e ≤ R) (ht : Endpoints H b e) (hz : z ∈ frontier K) :
    ‖D.ratio b (e+1) e z-1-D.Y b z/D.Y e z‖ ≤ ((R:ℝ)+1)*ε := by
  have hbe := ht.ordered
  rw [D.ratio_eq hb (by omega) hbe.le (by omega) hz,
    ← Finset.add_sum_erase _ _ (show e ∈ Finset.Ico b (e+1) by simp [hbe.le]),
    div_self (D.Y_ne (by omega : L ≤ e) he' hz),add_sub_cancel_left,
    ← Finset.add_sum_erase _ _
      (show b ∈ (Finset.Ico b (e+1)).erase e by simp [hbe.ne,hbe.le]),
    add_sub_cancel_left]
  refine D.sum_bound hu he ?_ (by omega) he' hz
  intro i hi
  obtain ⟨h1,hin⟩ := Finset.mem_erase.mp hi
  obtain ⟨h2,hin'⟩ := Finset.mem_erase.mp hin
  obtain ⟨h3,h4⟩ := Finset.mem_Ico.mp hin'
  refine ⟨by omega,by omega,h2,?_⟩
  intro k hk hn
  rw [uIcc_of_le (by omega : i ≤ e)] at hk
  exact (ht.dominates k (by have := hk.1; omega) (by have := hk.2; omega)).2

end Segment
end XXZ.Step70.Angles.Contour
end

/-! Step 70, step70_assignment.md §4. On the boundary, keep the
relative error of each of the four fusion sums in (3). Then the
two leading terms can be compared even when Ψ is close to −1. -/
noncomputable section
open Real Set
namespace XXZ.Step70.Angles.Contour

variable {δ : ℝ}

private theorem product_error {u v : ℂ} {A B : ℝ}
    (hu : ‖u-1‖ ≤ A) (hv : ‖v-1‖ ≤ B) :
    ‖u*v-1‖ ≤ A*(B+1)+B := by
  have hh : ‖v‖ ≤ B+1 := by
    have he := norm_add_le (v-1) 1
    rw [sub_add_cancel,norm_one] at he
    linarith
  rw [show u*v-1 = (u-1)*v+(v-1) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  exact add_le_add (mul_le_mul hu hh (norm_nonneg _) ((norm_nonneg _).trans hu)) hv

theorem four_ratio {u v w d y P : ℂ}
    (hδ : δ ≤ 1/14) (hu : ‖u-1‖ ≤ δ) (hv : ‖v-1‖ ≤ δ)
    (hw : ‖w-1‖ ≤ δ) (hd : ‖d-1‖ ≤ δ)
    (he : P*d = y*(u*v*w)) :
    ‖y-P‖ ≤ 16*δ*‖P‖ := by
  have hp := (norm_nonneg _).trans hu
  have hs : δ^2 ≤ δ := by nlinarith
  have h1 : ‖u*v-1‖ ≤ 3*δ := (product_error hu hv).trans (by nlinarith)
  have h2 : ‖u*v*w-1‖ ≤ 7*δ := (product_error h1 hw).trans (by nlinarith)
  have h3 : 1/2 ≤ ‖u*v*w‖ := by
    have hh := (abs_norm_sub_norm_le _ _).trans h2
    rw [norm_one,abs_le] at hh
    linarith
  have h4 : ‖d-u*v*w‖ ≤ 8*δ := by
    rw [show d-u*v*w = (d-1)-(u*v*w-1) by ring]
    exact (norm_sub_le _ _).trans (by linarith)
  have h5 : (y-P)*(u*v*w) = P*(d-u*v*w) := by rw [sub_mul,← he,mul_sub]
  have h6 := congrArg norm h5
  rw [norm_mul,norm_mul P] at h6
  linarith [mul_le_mul_of_nonneg_left h3 (norm_nonneg (y-P)),
    mul_le_mul_of_nonneg_left h4 (norm_nonneg P)]

namespace Segment

variable {K : Set ℂ} {L R b d e : ℕ} {H : ℕ → ℝ} {ε : ℝ} {z : ℂ}
  (D : Segment K L R)

theorem left_ratio (hb : L ≤ b) (hd : d ≤ R+1) (hbd : b < d) (hz : z ∈ frontier K) :
    D.ratio b d b z = D.T b d z * D.Q (b+1) z / (D.h b z * D.Q d z) := by
  have h1 := D.vertex_ne b hb (by omega) z hz
  have h2 := D.vertex_ne (b+1) (by omega) (by omega) z hz
  have h3 := D.vertex_ne d (by omega) hd z hz
  have h4 := D.h_ne hb (by omega) hz
  unfold ratio Y
  field_simp

theorem right_ratio (hb : L ≤ b) (hd : d ≤ R) (hbd : b ≤ d) (hz : z ∈ frontier K) :
    D.ratio b (d+1) d z = D.T b (d+1) z * D.Q d z / (D.h d z * D.Q b z) := by
  have h1 := D.vertex_ne b hb (by omega) z hz
  have h2 := D.vertex_ne (d+1) (by omega) (by omega) z hz
  have h3 := D.vertex_ne d (by omega) (by omega) z hz
  have h4 := D.h_ne (by omega : L ≤ d) hd hz
  unfold ratio Y
  field_simp

theorem phase_eq (hL : L < b) (hb : b < e) (he : e < R) (hz : z ∈ frontier K)
    (hw : D.ratio L b L z ≠ 0) :
    D.psi b e z * D.ratio L b L z = D.Y b z / D.Y e z *
      (D.ratio b e b z * D.ratio L R L z * D.ratio (e+1) (R+1) R z) := by
  rw [D.left_ratio le_rfl (by omega) hL hz] at hw ⊢
  have ht : D.T L b z ≠ 0 := by
    intro hn
    simp [hn] at hw
  rw [D.left_ratio hL.le (by omega) hb hz,D.left_ratio le_rfl (by omega) (by omega) hz,
    D.right_ratio (by omega) le_rfl he hz]
  have h1 := D.vertex_ne b hL.le (by omega) z hz
  have h2 := D.vertex_ne (b+1) (by omega) (by omega) z hz
  have h3 := D.vertex_ne e (by omega) (by omega) z hz
  have h4 := D.vertex_ne (e+1) (by omega) (by omega) z hz
  have h5 := D.vertex_ne R (by omega) (by omega) z hz
  have h6 := D.h_ne hL.le (by omega) hz
  have h7 := D.h_ne (by omega : L ≤ e) he.le hz
  have h8 := D.h_ne (by omega : L ≤ R) le_rfl hz
  have h9 := D.h_ne le_rfl (by omega) hz
  unfold psi Y
  field_simp

theorem phase_close (g : Geometry H L b e R) (hu : D.Dominates H ε) (he : 0 ≤ ε)
    (hd : ((R:ℝ)+1)*ε ≤ δ) (hδ : δ ≤ 1/14) (hz : z ∈ frontier K) :
    ‖D.Y b z/D.Y e z - D.psi b e z‖ ≤ 16*δ*‖D.psi b e z‖ := by
  have hl := g.left.ordered
  have hb := g.inner.ordered
  have hr := g.right.ordered
  have hU := (D.unique_bound hu he hl.le (by omega) le_rfl hb
    (fun i hi hi' hn => (g.inner.dominates i (by omega) hi').1) hz).trans hd
  have hZ := (D.unique_bound hu he le_rfl (by omega) le_rfl g.whole.ordered
    (fun i hi hi' hn => (g.whole.dominates i (by omega) hi').1) hz).trans hd
  have hw := (D.unique_bound hu he (by omega : L ≤ e+1) le_rfl hr (by omega : R < R+1)
    (fun i hi hi' hn => (g.right.dominates i hi (by omega)).2) hz).trans hd
  have hW := (D.unique_bound hu he le_rfl (by omega) le_rfl hl
    (fun i hi hi' hn => (g.left.dominates i (by omega) hi').1) hz).trans hd
  refine four_ratio hδ hU hZ hw hW (D.phase_eq hl hb hr hz ?_)
  intro hn
  rw [hn,zero_sub,norm_neg,norm_one] at hW
  linarith

theorem two_terms (g : Geometry H L b e R) (hu : D.Dominates H ε) (he : 0 ≤ ε)
    (hd : ((R:ℝ)+1)*ε ≤ δ) (hδ : δ ≤ 1/14) (hz : z ∈ frontier K) :
    ‖D.ratio b (e+1) e z-(1+D.psi b e z)‖ ≤ 17*δ*max 1 ‖D.psi b e z‖ := by
  have h1 := (D.double_bound hu he g.left.ordered.le g.right.ordered.le g.inner hz).trans hd
  have h2 := D.phase_close g hu he hd hδ hz
  have h3 := (norm_nonneg _).trans h1
  let q := D.Y b z / D.Y e z
  let P := D.psi b e z
  let T := D.ratio b (e+1) e z
  change ‖T-(1+P)‖ ≤ 17*δ*max 1 ‖P‖
  rw [show T-(1+P) = (T-1-q)+(q-P) by ring]
  refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
  change δ+16*δ*‖P‖ ≤ 17*δ*max 1 ‖P‖
  linarith [mul_le_mul_of_nonneg_left (le_max_left (1:ℝ) ‖P‖) h3,
    mul_le_mul_of_nonneg_left (le_max_right (1:ℝ) ‖P‖) h3]

end Segment
end XXZ.Step70.Angles.Contour
end
