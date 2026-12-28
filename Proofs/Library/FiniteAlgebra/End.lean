import XXZ.Step37Transfer
import XXZ.Step37FirstOrder

/-! The no-exchange point of the normalized transfer polynomial
(step14_degree.md and measure.tex, A complementary upper bound).
In the gate convention the auxiliary spin moves by one bond with
each factor when c = 0. It contributes b exactly at sites of opposite
spin. Reversing the sweep restores the configuration. -/

noncomputable section
open Finset
namespace XXZ.Step37.Reduce

variable {L m : ℕ}

private def localFactor (b : ℂ) (j : Fin L) (S : Conf L) : ℂ :=
  if j.castSucc ∈ S ↔ j.succ ∈ S then 1 else b

private theorem gate_entry (b : ℂ) (j : Fin L) (S T : Conf L) :
    gate 1 b 0 j S T = if T = bondFlip j S then localFactor b j S else 0 := by
  have ht : gate 1 b 0 j S T = gate 1 b 0 j T S :=
    congrFun (congrFun (gate_transpose (1 : ℂ) b 0 j) T) S
  rw [ht, tr_gate_apply]
  unfold localFactor
  by_cases h : j.castSucc ∈ S ↔ j.succ ∈ S
  · rw [ite_eq_left h, (bondFlip_eq_self j S).mpr h]
    by_cases e : T = S <;> simp [e, h]
  · have hn := mt (bondFlip_eq_self j S).mp h
    by_cases he : T = S
    · rw [he, ite_eq_left rfl, ite_eq_right h, ite_eq_right (Ne.symm hn)]
    · rw [ite_eq_right he, ite_eq_right h]

private theorem gate_left (b : ℂ) (j : Fin L) (R : Matrix (Conf L) (Conf L) ℂ)
    (S T : Conf L) :
    (gate 1 b 0 j * R) S T = localFactor b j S * R (bondFlip j S) T := by
  simp [Matrix.mul_apply, gate_entry, ite_mul]

private theorem add_bond (b : ℂ) (j : Fin L) (R : Matrix (Conf L) (Conf L) ℂ)
    (S T : Conf L) :
    ((gate 1 b 0 j * R) * (gate 1 b 0 j * R).transpose) S T =
      (localFactor b j S * localFactor b j T) *
        (R * R.transpose) (bondFlip j S) (bondFlip j T) := by
  rw [Matrix.mul_apply, Matrix.mul_apply (M := R) (N := R.transpose), Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Matrix.transpose_apply, Matrix.transpose_apply, gate_left, gate_left]
  ring

private def sweep (b : ℂ) (f : Fin m → Fin L) :=
  (List.ofFn fun i => gate 1 b 0 (f i)).prod

private theorem sweep_succ (b : ℂ) (f : Fin (m+1) → Fin L) :
    sweep b f = gate 1 b 0 (f 0) * sweep b (fun i : Fin m => f i.succ) := by
  unfold sweep
  rw [List.ofFn_succ, List.prod_cons]

private theorem sweep_pair (b : ℂ) (f : Fin m → Fin L) (r : Fin (L+1))
    (hf : ∀ i, (f i).val = r.val + i.val) (S T : Conf L) :
    (sweep b f * (sweep b f).transpose) S T =
      if S = T then
        (∏ i, if r ∈ S ↔ (f i).succ ∈ S then (1 : ℂ) else b)^2
      else 0 := by
  induction m generalizing r S T with
  | zero => simp [sweep, Matrix.one_apply]
  | succ m ih =>
    have hr : (f 0).castSucc = r := Fin.ext (by simpa using hf 0)
    have ht (i : Fin m) : (f i.succ).val = (f 0).succ.val + i.val := by
      rw [hf, Fin.val_succ, Fin.val_succ, hf]
      simp; omega
    rw [sweep_succ, add_bond, ih _ _ ht]
    simp only [(tr_bondFlip_injective (f 0)).eq_iff]
    by_cases he : S = T
    · subst T
      have htail (i : Fin m) : (f i.succ).succ ∈ bondFlip (f 0) S ↔ (f i.succ).succ ∈ S := by
        have ha : (f i.succ).succ ≠ (f 0).castSucc := by
          intro e
          have hval := congrArg Fin.val e
          rw [Fin.val_succ, ht, Fin.val_castSucc, Fin.val_succ] at hval
          omega
        have hb : (f i.succ).succ ≠ (f 0).succ := by
          intro e
          have hval := congrArg Fin.val e
          rw [Fin.val_succ, ht] at hval
          omega
        rw [mem_bondFlip, Equiv.swap_apply_of_ne_of_ne ha hb]
      have hm : (f 0).succ ∈ bondFlip (f 0) S ↔ r ∈ S := by
        rw [mem_bondFlip, Equiv.swap_apply_right, hr]
      simp only [ite_true, hm, htail, localFactor, hr]
      rw [Fin.prod_univ_succ, mul_pow, ← sq]
    · simp [he]

private theorem double_entry (b : ℂ) (S T : Conf L) :
    doubleRow 1 b 0 S T =
      if S = T then (∏ j : Fin L, if 0 ∈ S ↔ j.succ ∈ S then (1 : ℂ) else b)^2
      else 0 :=
  sweep_pair b (fun j : Fin L => j) 0 (by simp) S T

theorem transfer_no_flip (n : ℕ) (b : ℂ) :
    transfer (L := 2*n) (M := n) (1 : ℂ) b 0 = (2 * b^(2*n)) • 1 := by
  ext s t
  simp only [tr_transfer_apply, double_entry, fo_lift_inj, fo_insert_lift_inj,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases he : s = t
  · have h₁ :
        (∏ j : Fin (2*n), if 0 ∈ lift s ↔ j.succ ∈ lift s then (1 : ℂ) else b) = b^n := by
      calc
        _ = ∏ j ∈ s.val, b := by
          rw [← Fintype.prod_ite_mem s.val (fun _ => b)]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [tr_zero_notMem_lift, tr_succ_mem_lift, ite_not]
        _ = b^n := by rw [Finset.prod_const, s.property]
    have h₂ :
        (∏ j : Fin (2*n), if 0 ∈ insert 0 (lift s) ↔ j.succ ∈ insert 0 (lift s)
          then (1 : ℂ) else b) = b^n := by
      calc
        _ = ∏ j ∈ s.valᶜ, b := by
          rw [← Fintype.prod_ite_mem s.valᶜ (fun _ => b)]
          refine Finset.prod_congr rfl fun j _ => ?_
          simp [Fin.succ_ne_zero, tr_succ_mem_lift, ite_not]
        _ = b^n := by
          rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, s.property]
          congr 1
          omega
    simp only [ite_eq_left he, h₁, h₂, mul_one]
    rw [← two_mul, ← pow_mul, Nat.mul_comm n 2]
  · simp [he]

end XXZ.Step37.Reduce
