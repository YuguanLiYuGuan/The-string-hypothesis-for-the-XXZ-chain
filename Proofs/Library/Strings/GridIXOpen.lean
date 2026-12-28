import StringsIX.GridIXTwists

/-! Reversal for a double-row transfer matrix with two end fields.
The products defining the boundary ratios are evaluated before
reflection, keeping their common phase. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Q.Generic
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped ComplexConjugate


variable {t j : ℕ} {A B C D : ℕ → ℂ} {δ : ℂ}

def prefixRatio (A B : ℕ → ℂ) (j : ℕ) := ∏ k ∈ Finset.range j, A k / B k

def withEnds (A B C D : ℕ → ℂ) (n j : ℕ) :=
  prefixRatio A B j * C j / B j * D j ^ (2*n)

theorem prefix_succ (A B : ℕ → ℂ) (j : ℕ) :
    prefixRatio A B (j+1) = prefixRatio A B j * (A j / B j) :=
  Finset.prod_range_succ _ _

structure EndReversal (A B : ℕ → ℂ) (t : ℕ) : Prop where
  ne : ∀ j ≤ t, B j ≠ 0
  swap : ∀ j ≤ t, conj (A j) = B (t-j)

variable (h : EndReversal A B t)
include h

theorem EndReversal.left_ne (hj : j ≤ t) : A j ≠ 0 := by
  intro he
  have ht := h.swap j hj
  rw [he,map_zero] at ht
  exact h.ne _ (Nat.sub_le _ _) ht.symm

theorem EndReversal.symm (hj : j ≤ t) : conj (B j) = A (t-j) := by
  have he := h.swap (t-j) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hj] at he
  rw [← he,starRingEnd_self_apply]

theorem EndReversal.prefix (hj : j ≤ t+1) :
    conj (prefixRatio A B j) * prefixRatio A B (t+1) = prefixRatio A B (t+1-j) := by
  induction j with
  | zero => simp [prefixRatio]
  | succ i ih =>
    have hi : i ≤ t := by omega
    rw [prefix_succ _ _ i,map_mul,map_div₀,h.swap i hi,h.symm hi,
      mul_right_comm,ih (by omega),show t+1-i = t-i+1 by omega,
      show t+1-(i+1) = t-i by omega,prefix_succ]
    have hA := h.left_ne (Nat.sub_le t i)
    have hB := h.ne _ (Nat.sub_le t i)
    field_simp

theorem EndReversal.norm : ‖prefixRatio A B (t+1)‖ = 1 := by
  have ht := congrArg (fun z : ℂ => ‖z‖) (h.prefix (j:=t+1) le_rfl)
  have h₀ : prefixRatio A B 0 = 1 := by simp [prefixRatio]
  rw [norm_mul,norm_conj,Nat.sub_self,h₀,norm_one] at ht
  nlinarith only [ht,norm_nonneg (prefixRatio A B (t+1))]

theorem EndReversal.edge (n : ℕ) (hδ : ‖δ‖ = 1) (hp : δ^2 = 1)
    (hc : ∀ j ≤ t, conj (C j) = δ*C (t-j)) (hd : ∀ j ≤ t, conj (D j) = δ*D (t-j)) :
    Edge (withEnds A B C D n) t := by
  refine ⟨δ / prefixRatio A B (t+1),by rw [norm_div,hδ,h.norm,div_one],?_⟩
  intro i hi
  have hn : prefixRatio A B (t+1) ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [h.norm]; exact one_ne_zero)
  have hr := (eq_div_iff hn).mpr (h.prefix (j:=i) (by omega))
  rw [show t+1-i = t-i+1 by omega,prefix_succ] at hr
  have hD : conj (D i) ^ (2*n) = D (t-i) ^ (2*n) := by
    rw [hd i hi,mul_pow,pow_mul,hp,one_pow,one_mul]
  rw [withEnds,withEnds,map_mul,map_pow,hD,map_div₀,map_mul,hc i hi,h.symm hi,hr]
  have hA := h.left_ne (Nat.sub_le t i)
  have hB := h.ne _ (Nat.sub_le t i)
  field_simp

#print axioms XXZ.StringsIX.GridIX.prefix_succ
#print axioms XXZ.StringsIX.GridIX.EndReversal.left_ne
#print axioms XXZ.StringsIX.GridIX.EndReversal.symm
#print axioms XXZ.StringsIX.GridIX.EndReversal.prefix
#print axioms XXZ.StringsIX.GridIX.EndReversal.norm
#print axioms XXZ.StringsIX.GridIX.EndReversal.edge
end XXZ.StringsIX.GridIX
end
