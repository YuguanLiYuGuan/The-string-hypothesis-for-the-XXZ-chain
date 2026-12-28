import AnnalsGibbs.CovNumber
import AnnalsGibbs.CovCharge
import AnnalsGibbs.TailMatrix
import AnnalsGibbs.TailBonds

/-! The exchange moves one spin between the sites. Hence each bond,
including an endpoint term with the exchange removed, commutes with
totalSz. A matrix unit on an interval has a definite spin change for
either ordering of the tensor factors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Gibbs.Bond
open Matrix Finset Product Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1100000

variable {n d : ℕ}

theorem totalSz_exchange (i j : Fin n) (a b : Bool) :
    Commute (totalSz n) (E n i.val a b * E n j.val b a) := by
  let N := totalSz n
  let U := E n i.val a b
  let V := E n j.val b a
  have he : (N * U - U * N) * V = U * (V * N - N * V) := by
    unfold N U V
    rw [← neg_sub (totalSz n * E n j.val b a), E_charge, E_charge,
      ← neg_smul, ← Complex.ofReal_neg, neg_sub, smul_mul_assoc, mul_smul_comm]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc U N, sub_left_inj,
    Matrix.mul_assoc N, ← Matrix.mul_assoc U] at he
  exact he

theorem totalSz_Sz (n i : ℕ) : Commute (totalSz n) (Sz n i) := by
  rw [totalSz_eq]
  refine Commute.sum_left _ _ _ ?_
  intro j _
  by_cases hj : j = i
  · subst j; exact Commute.refl _
  · exact (Sz_away hj).Sz_comm

theorem totalSz_pair (b Δ φ : ℝ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    Commute (totalSz n) (pair b Δ φ n i j) := by
  have hp := totalSz_exchange (⟨i,hi⟩ : Fin n) ⟨j,hj⟩
  exact ((((hp false true).smul_right _).add_right ((hp true false).smul_right _)).add_right
    ((((totalSz_Sz n i).mul_right (totalSz_Sz n j)).sub_right
      ((Commute.one_right _).smul_right _)).smul_right _)).smul_right _

theorem totalSz_masked (b z Δ : ℝ) (n c i : ℕ) :
    Commute (totalSz n) (masked b z Δ n c i) := by
  unfold masked
  refine ((totalSz_Sz n i).smul_right (-z)).add_right ?_
  split
  next h => exact totalSz_pair b Δ 0 (by omega) h.1
  next => exact Commute.zero_right _

theorem totalSz_cutExponent (b z Δ : ℝ) (n c : ℕ) :
    Commute (totalSz n) (cutExponent b z Δ n c) :=
  Commute.sum_right _ _ _ fun i _ => totalSz_masked b z Δ n c i

theorem unitBlock_charge (r : Bool) (l d k : ℕ) (i j : Bits d) :
    totalSz (l+d+k) * unitBlock r l d k i j - unitBlock r l d k i j * totalSz (l+d+k) =
      ((spinSum i - spinSum j : ℝ):ℂ) • unitBlock r l d k i j := by
  apply charge_of_entries
  intro x y h
  simp only [unitBlock,join,Matrix.of_apply,Matrix.one_apply,Matrix.single_apply] at h
  split_ifs at h with hl hm hr <;> simp at h
  rw [spinSum_join r x,spinSum_join r y,spinSum_join r (first r (l+d) k x),
    spinSum_join r (first r (l+d) k y),hl,← hm.1,← hm.2,hr]
  abel

theorem totalSz_replacement (r : Bool) (l d k : ℕ) {K : Physical (l+d+k)}
    (hk : Commute (totalSz (l+d+k)) K) :
    Commute (totalSz (l+d+k)) (replacement r l d k K) := by
  unfold replacement
  refine (Commute.one_right _).sub_right (Commute.smul_right ?_ _)
  refine Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => ?_
  exact conjugate_mul_adjoint_commute (totalSz_selfAdjoint _) hk
    (unitBlock_charge r l d k i j) (2:ℝ)⁻¹

theorem totalSz_cutAt (b z Δ : ℝ) (n c : ℕ) (s t : Finset ℤ) (R : ℕ) :
    Commute (totalSz n) (cutAt s t (fun i => masked b z Δ n c i.toNat) R) :=
  Commute.sum_right _ _ _ fun i _ => totalSz_masked b z Δ n c i.toNat

/-- A supported observable commuting with the total spin also commutes
with the spin on its own support. This is the interval condition used
in the clustering estimate. -/
theorem totalSz_local {A : Physical n} {s : Finset ℕ} (hs : s ⊆ range n)
    (ha : Commute (totalSz n) A) (hout : ∀ i ∈ range n, i ∉ s → Away A i) :
    Commute (∑ i ∈ s, Sz n i) A := by
  have he : Commute (∑ i ∈ range n \ s, Sz n i) A := by
    refine Commute.sum_left _ _ _ fun i hi => ?_
    exact (hout i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2).Sz_comm.symm
  have h := ha.sub_left he
  rw [totalSz_eq, ← sum_sdiff hs, add_sub_cancel_left] at h
  exact h

theorem totalSz_numberDown {A : Physical n} (ha : Commute (totalSz n) A) :
    Commute (diagonal fun x : Bits n => (Bethe.numberDown x : ℂ)) A := by
  unfold Commute SemiconjBy
  ext x y
  have h := congrArg (fun X : Physical n => X x y) ha.eq
  simp only [totalSz, diagonal_mul, mul_diagonal, spinSum_count, Complex.ofReal_sub,
    Complex.ofReal_natCast, sub_mul, mul_sub] at h
  rw [mul_comm (A x y), sub_right_inj] at h
  rw [diagonal_mul,mul_diagonal]
  exact h

#print axioms totalSz_local
#print axioms totalSz_numberDown
#print axioms totalSz_cutAt
#print axioms totalSz_exchange
#print axioms totalSz_Sz
#print axioms totalSz_pair
#print axioms totalSz_masked
#print axioms totalSz_cutExponent
#print axioms unitBlock_charge
#print axioms totalSz_replacement
end XXZ.AnnalsGibbs.Gibbs.Bond
end
