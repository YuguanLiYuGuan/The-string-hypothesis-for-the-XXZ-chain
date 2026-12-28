import StringsIX.WardIXDiagonal

noncomputable section
namespace XXZ.StringsIX.EndSpin
open Complex Matrix Finset
open Filter hiding join
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Product
open XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open Centered Centered.Cluster
open scoped Matrix.Norms.L2Operator Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000
variable {n k : ℕ} {b z Δ : ℝ}


def level (n k i : ℕ) : ℝ := ↑(min (n-2*k) (n-k-i))

def fieldD (n k : ℕ) : Physical n :=
  ∑ i ∈ range n, level n k i • Sz n i

theorem change (n k i : ℕ) : |level n k i-level n k (i+1)| ≤ 1 := by
  have h : min (n-2*k) (n-k-(i+1)) ≤ min (n-2*k) (n-k-i) := by omega
  have e : min (n-2*k) (n-k-i) ≤ min (n-2*k) (n-k-(i+1)) + 1 := by omega
  rw [level,level,abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h)),sub_le_iff_le_add']
  exact_mod_cast e

theorem adjoint (n k : ℕ) : IsSelfAdjoint (fieldD n k) := by
  simp only [IsSelfAdjoint,fieldD,star_sum,star_smul,star_trivial,Sz_star]

theorem comm_site (n k i : ℕ) : Commute (fieldD n k) (Sz n i) := by
  apply Commute.sum_left
  intro j _
  apply Commute.smul_left
  by_cases h : j=i
  · rw [h]
    exact Commute.refl _
  exact (Sz_away h).Sz_comm

theorem sub_global (n k : ℕ) (r : ℝ) :
    fieldD n k - r • totalSz n =
      ∑ i ∈ range n, (level n k i-r) • Sz n i := by
  simp only [fieldD,totalSz_eq,sub_smul,Finset.sum_sub_distrib,Finset.smul_sum]

theorem local_bond (k i : ℕ) (hi : i+1 < n) (b Δ : ℝ) :
    let H := Gibbs.Bond.pair b Δ 0 n i (i+1)
    ad (fieldD n k) H = (level n k i - level n k (i+1)) • ad (Sz n i) H := by
  intro H
  have hh : Commute (totalSz n) H := totalSz_pair b Δ 0 (by omega) hi
  let r := level n k (i+1)
  have h : Commute ((fieldD n k-r • totalSz n)-(level n k i-r) • Sz n i) H := by
    rw [sub_global,← Finset.sum_erase_eq_sub (f:=fun j => (level n k j-r) • Sz n j)
      (mem_range.mpr (show i < n by omega))]
    apply Commute.sum_left
    intro j hj
    by_cases e : j=i+1
    · simp only [e,r,sub_self,zero_smul]
      exact Commute.zero_left _
    exact ((pair_away (Ne.symm (mem_erase.mp hj).1) (Ne.symm e) b Δ 0).Sz_comm.symm).smul_left _
  have he := h.eq
  rw [sub_mul,sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    mul_smul_comm,hh.eq] at he
  change ad _ _ = (level n k i-r) • _
  rw [ad,ad,smul_sub]
  apply sub_eq_zero.mp
  calc
    _ = (fieldD n k*H-r • (H*totalSz n)-(level n k i-r) • (Sz n i*H)) -
      (H*fieldD n k-r • (H*totalSz n)-(level n k i-r) • (H*Sz n i)) := by abel
    _ = 0 := sub_eq_zero.mpr he

#print axioms adjoint
#print axioms local_bond
end XXZ.StringsIX.EndSpin
end
