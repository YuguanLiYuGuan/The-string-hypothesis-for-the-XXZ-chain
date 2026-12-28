import XXZ.PhaseThreeWeightGram
import XXZ.PhaseThreeGreedyTop
import XXZ.PhaseThreeBounds

/-! Step 14 degree bound, also used at the start of step 40 §4.
Only the estimate before subtracting the order of vanishing at infinity
is asserted here. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step37
open Step33 Reduce Reduce.Greedy

theorem degree_upper_half (n : ℕ) (hn : 2 ≤ n) :
    2 * M n ≤ (2*n).choose n * (2*n * (2*n-1)) := by
  let η := (1:ℝ)
  have hp : 0 < η := by norm_num [η]
  let x := 2*Complex.cosh (η:ℂ)
  have hd := specialized_rank_of_physical hp (paired_physical n hp)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh] at hd
  obtain ⟨B,hi,he⟩ := exists_inversion (2*n) n hp
  have hm : Matches n η B := he
  have R : Rules (2*n) x B :=
    ⟨hi,hm.first hp (by omega),hm.last hp,fun i hi j hj =>
      commute_shortSpan (hm.commute hp) (mem_shortSpan_forwardCoeff x B hi)
        (mem_shortSpan_forwardCoeff x B hj)⟩
  have hlo := R.lower
  rw [hm.coeff_eq hp] at hlo
  let S := good (2*n) B
  let A := fun k => (transferCoeff n k).map (eval₂RingHom (algebraMap ℚ ℂ) x)
  let y (s : ↥S) := word A (indices s.val)
  have hlin : LinearIndependent ℂ y := by
    have h := chosen_independent (2*n) B x
    unfold x at h
    rw [hm.coeff_eq hp] at h
    exact h
  have hspan : Submodule.span ℂ (Set.range y) ≤ (fcAlgebra n x).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s,rfl⟩
    suffices ∀ l, word A l ∈ fcAlgebra n x from this (indices s.val)
    intro l
    induction l with
    | nil => exact Subalgebra.one_mem _
    | cons i l ih =>
      rw [word_cons]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) ih
  have hcard : S.card = (2*n).choose n := by
    refine le_antisymm ?_ (hd.trans hlo)
    have ht := (Submodule.finrank_mono hspan).trans ((fc_specialization_le n x).trans
      (joint_finrank_le n))
    rw [finrank_span_eq_card hlin,Fintype.card_coe] at ht
    exact ht
  have ho : (orderBasis n).1 = (2*n).choose n := by
    simpa only [Fintype.card_fin,Word,sector_card] using rb_card n (fullRank_all n)
  let e : Fin (orderBasis n).1 ≃ ↥S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hcard,ho])
  let l (j : Fin (orderBasis n).1) := indices (e j).val
  have hu := Upper.M_le_family_sum n l (eval₂RingHom (algebraMap ℚ ℂ) x)
    (hlin.comp e e.injective)
  have hw (j : Fin (orderBasis n).1) : (l j).sum = valence (e j).val := by
    have eq := List.sum_toFinset (fun i : ℕ => i) ((e j).val.sort_nodup (· ≤ ·))
    simpa [l,indices,valence] using eq.symm
  simp_rw [hw] at hu
  rw [Equiv.sum_comp e (fun s => valence s.val)] at hu
  have hg := R.valence_bound
  change 4 * ∑ s : ↥S, valence s.val ≤ S.card * _ at hg
  rw [hcard] at hg
  exact (Nat.mul_le_mul_left 2 hu).trans (by rw [← mul_assoc];exact hg)

end XXZ.Step37

