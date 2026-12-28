import StringsIX.WardIXField
import StringsIX.CoreJoin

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


variable {P Q : ChainOp} {r : ℝ}

theorem plateau_left {A : Physical n} (h : ∀ i, k ≤ i → i < n → Away A i) :
    ad (fieldD n k) A = ((n-2*k:ℕ):ℝ) • ad (totalSz n) A := by
  let c := ((n-2*k:ℕ):ℝ)
  have hc : Commute (fieldD n k - c • totalSz n) A := by
    rw [sub_global]
    apply Commute.sum_left
    intro i hi
    by_cases he : k ≤ i
    · exact ((h i he (mem_range.mp hi)).Sz_comm.symm).smul_left _
    rw [show level n k i = c by unfold c level; congr 1; omega,sub_self,zero_smul]
    exact Commute.zero_left _
  have e := hc.eq
  rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm] at e
  change ad _ _ = c • _
  rw [ad,ad,smul_sub]
  apply sub_eq_zero.mp
  convert sub_eq_zero.mpr e using 1
  abel

theorem plateau_right {A : Physical n} (h : ∀ i, i < n-k → Away A i) :
    Commute (fieldD n k) A := by
  apply Commute.sum_left
  intro i _
  by_cases he : i < n-k
  · exact ((h i he).Sz_comm.symm).smul_left _
  rw [show level n k i = 0 by simp [level,Nat.sub_eq_zero_of_le (le_of_not_gt he)],zero_smul]
  exact Commute.zero_left _

theorem ends (hp : Side false P) (hq : Side true Q) (hg : Seam.Grade P r) :
    ∃ k : ℕ, ∀ᶠ n in atTop,
      ad (fieldD n k) (P n * Q n) = ((n-2*k:ℕ):ℝ) • ((r:ℂ) • (P n * Q n)) ∧
      ‖P n * Q n‖ ≤ ‖P k‖*‖Q k‖ := by
  unfold Side at hp
  obtain ⟨k,hp,hq⟩ := (hp.and (right_eq hq)).exists
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop k,hg] with n hn h
  have hl : (∀ i, k ≤ i → i < n → Away (P n) i) ∧ ‖P n‖ ≤ ‖P k‖ := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [hp]
    exact ⟨fun _ hi hj => left_away hi hj,
      (XXZ.StringsIX.Resonance.Model.norm_join false (P k) (1:Physical m)).trans_eq (by rw [norm_one,mul_one])⟩
  have hr : (∀ i, i < n-k → Away (Q n) i) ∧ ‖Q n‖ ≤ ‖Q k‖ := by
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [hq,Nat.add_sub_cancel]
    exact ⟨fun _ hi => right_away hi,
      (XXZ.StringsIX.Resonance.Model.norm_join false (1:Physical m) (Q k)).trans_eq (by rw [norm_one,one_mul])⟩
  refine ⟨?_,(norm_mul_le ..).trans (mul_le_mul hl.2 hr.2 (norm_nonneg _) (norm_nonneg _))⟩
  have hl' := plateau_left hl.1
  have hr' := plateau_right hr.1
  rw [ad,ad,h] at hl'
  rw [ad,←Matrix.mul_assoc,Matrix.mul_assoc (P n) (Q n),hr'.symm.eq,←Matrix.mul_assoc,← Matrix.sub_mul,hl',
    smul_mul_assoc,smul_mul_assoc]

#print axioms plateau_left
#print axioms plateau_right
#print axioms ends
end XXZ.StringsIX.EndSpin
end
