import XXZ.PhaseFourGAngleRoucheCounts
import StringsIX.LastLimit

/-! §6.1, two terminal arcs. Exactly factor out 1 + Ψ on the
contour BEFORE making the dominant-term estimate. This avoids dividing
by the small sum. Keep the periodic multiplier ω including its sign. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open XXZ.Step70.Angles XXZ.Step70.Angles.Contour Set Rouche
variable {K : Set ℂ} {u s : ℕ} {z ω : ℂ} {P : ℂ → ℂ} {H : ℕ → ℝ} {ε : ℝ}
  (D : Segment K 0 s)
set_option maxHeartbeats 1400000

theorem factor (hu : 0 < u) (hv : u < s) (hz : z ∈ frontier K)
    (hp : D.Q s z = ω * D.Q 0 z)
    (hP : P z * D.T u s z = ω * D.T 0 u z) :
    D.ratio 0 s u z = (1+P z)*D.ratio u s u z := by
  have he : P z * (∑ i ∈ Finset.Ico u s, D.Y i z) =
      ∑ i ∈ Finset.Ico 0 u, D.Y i z := by
    apply mul_left_cancel₀ (mul_ne_zero (D.vertex_ne u (by omega) (by omega) z hz)
      (D.vertex_ne s (by omega) (by omega) z hz))
    rw [D.formula u s (by omega) hv (by omega) z hz,
      D.formula 0 u le_rfl hu (by omega) z hz] at hP
    unfold Segment.Y
    rw [mul_left_comm,hP]
    rw [hp]
    ring
  rw [D.ratio_eq le_rfl (by omega) hu.le hv hz,
    D.ratio_eq (by omega) (by omega) le_rfl hv hz,
    ← Finset.sum_div,← Finset.sum_div,
    ← Finset.sum_Ico_consecutive _ hu.le hv.le,← he,← mul_div_assoc]
  ring

theorem comparison (left : Endpoints H 0 u) (right : Endpoints H u s)
    (h : D.Dominates H ε) (he : 0 ≤ ε) (hε : ((s:ℝ)+1)*ε < 1)
    (hz : z ∈ frontier K) (hp : D.Q s z = ω * D.Q 0 z)
    (hP : P z * D.T u s z = ω * D.T 0 u z) (hn : 1+P z ≠ 0) :
    ‖D.ratio 0 s u z - (1+P z)‖ < ‖1+P z‖ := by
  have hu := left.ordered
  have hv := right.ordered
  have hb := D.unique_bound h he (by omega : 0 ≤ u) (by omega : s ≤ s+1)
    le_rfl hv (fun i hi hi' hne => (right.dominates i (lt_of_le_of_ne hi (Ne.symm hne)) hi').1) hz
  rw [factor D hu hv hz hp hP,← mul_sub_one,norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) (hb.trans_lt hε)

theorem terminal (left : Endpoints H 0 u) (right : Endpoints H u s)
    (h : D.Dominates H ε) (he : 0 ≤ ε) (hε : ((s:ℝ)+1)*ε < 1)
    (ha : AnalyticOnNhd ℂ P K)
    (hp : ∀ z ∈ frontier K, D.Q s z = ω * D.Q 0 z)
    (hP : ∀ z ∈ frontier K, P z * D.T u s z = ω * D.T 0 u z)
    (hn : ∀ z ∈ frontier K, 1+P z ≠ 0)
    (hdiv : count (D.Q 0) K ≤ count (D.T 0 s) K) :
    D.q 1 = D.q u ∧ D.q (u+1) = D.q s ∧
    (∀ i, 0 < i → i ≤ u → D.q u ≤ D.q i) ∧
    (∀ i, u < i → i ≤ s → D.q s ≤ D.q i) ∧
    (D.q u:ℤ) ≤ count (fun z => 1+P z) K := by
  have hu := left.ordered
  have hv := right.ordered
  have hcount := D.countInequality h he hε
  have hj := right.neighbors hcount (Nat.zero_le _) (Nat.lt_succ_self s)
  refine ⟨left.neighbors hcount le_rfl (by omega),hj,
    fun i hi hi' => (left.lower hcount le_rfl (by omega) hi hi').2,
    fun i hi hi' => (right.lower hcount (Nat.zero_le _) (by omega) hi hi').2,?_⟩
  have ha' : AnalyticOnNhd ℂ (fun z => 1+P z) K := fun z hz => analyticAt_const.add (ha z hz)
  have hm := D.count_formula le_rfl (by omega : s ≤ s+1) hu.le hv ha'
    (fun z hz => comparison D left right h he hε hz (hp z hz) (hP z hz) (hn z hz))
  have h0 : (D.q 0:ℤ) = count (D.Q 0) K :=
    Int.toNat_of_nonneg (count_nonneg (D.vertex 0 le_rfl (by omega)))
  omega

#print axioms factor
#print axioms comparison
#print axioms terminal
end XXZ.StringsIX.LastPair
end
