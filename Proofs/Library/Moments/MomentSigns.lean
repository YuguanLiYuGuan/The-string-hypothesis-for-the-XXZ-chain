import Mathlib
import XXZ.Step33Real

/-! The sign of a singly occupied mode pair can be reversed without
changing the other contributions or the total occupation. Averaging over
that involution gives the second and fourth moments directly on words. -/
noncomputable section
open Finset
namespace XXZ.Step34
open Step33

abbrev Pairing (n : ℕ) := (Fin n × Bool) ≃ Fin (2*n)
variable {n : ℕ}

private def permute (p : Equiv.Perm (Fin (2*n))) : Equiv.Perm (Word n) where
  toFun w := ⟨w.val.map p.toEmbedding, by simp [w.property]⟩
  invFun w := ⟨w.val.map p.symm.toEmbedding, by simp [w.property]⟩
  left_inv w := by ext i; simp [Finset.mem_map_equiv]
  right_inv w := by ext i; simp [Finset.mem_map_equiv]

def signTerm (e : Pairing n) (x : Fin n → ℝ) (j : Fin n) (w : Word n) : ℝ :=
  (if e (j,true) ∈ w.val then x j else 0) -
  (if e (j,false) ∈ w.val then x j else 0)

def signedSum (e : Pairing n) (x : Fin n → ℝ) (s : Finset (Fin n)) (w : Word n) : ℝ :=
  ∑ j ∈ s, signTerm e x j w

private def flip (e : Pairing n) (i : Fin n) : Equiv.Perm (Word n) :=
  permute (Equiv.swap (e (i,true)) (e (i,false)))

private lemma reversed (e : Pairing n) (x : Fin n → ℝ) (i : Fin n) (w : Word n) :
    signTerm e x i (flip e i w) = - signTerm e x i w := by
  simp [signTerm,flip,permute,Finset.mem_map_equiv]

private lemma unchanged (e : Pairing n) (x : Fin n → ℝ) (i j : Fin n)
    (h : j ≠ i) (w : Word n) : signTerm e x j (flip e i w) = signTerm e x j w := by
  have eq (b : Bool) :
      Equiv.swap (e (i,true)) (e (i,false)) (e (j,b)) = e (j,b) :=
    Equiv.swap_apply_of_ne_of_ne (by simp [h]) (by simp [h])
  simp [signTerm,flip,permute,Finset.mem_map_equiv,eq]

private lemma sq_le (e : Pairing n) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (i : Fin n) (w : Word n) : (signTerm e x i w)^2 ≤ 1 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
  rw [sq_abs, one_pow] at h
  unfold signTerm
  split_ifs <;> simp [h]

lemma word_sum_const (c : ℝ) : ∑ _w : Word n, c = dimR n * c := by
  rw [sum_const,card_univ,nsmul_eq_mul]
  simp [Word, sector_card, dimR]

private lemma add_pair {α : Type} [Fintype α] (p : Equiv.Perm α)
    (F G : α → ℝ) (h : ∀ i, F i + F (p i) ≤ 2 * G i) :
    ∑ i, F i ≤ ∑ i, G i := by
  have ht := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_add_distrib,Equiv.sum_comp p F,← mul_sum] at ht
  linarith

theorem signed_moments (e : Pairing n) (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (s : Finset (Fin n)) :
    (∑ w, signedSum e x s w ^ 2) ≤ (s.card : ℝ) * dimR n ∧
    (∑ w, signedSum e x s w ^ 4) ≤ 3 * (s.card : ℝ)^2 * dimR n := by
  induction s using Finset.induction_on with
  | empty => simp [signedSum]
  | @insert i s hi ih =>
    have plus (w : Word n) :
        signedSum e x (insert i s) w = signTerm e x i w + signedSum e x s w :=
      sum_insert hi
    have minus (w : Word n) :
        signedSum e x (insert i s) (flip e i w) = -signTerm e x i w + signedSum e x s w := by
      rw [plus,reversed]
      congr 1
      exact sum_congr rfl (fun j hj =>
        unchanged e x i j (fun h => hi (h ▸ hj)) w)
    rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    constructor
    · apply le_trans (add_pair (flip e i) _ (fun w => signedSum e x s w ^ 2 + 1) ?_)
      · rw [sum_add_distrib,word_sum_const]
        linarith [ih.1]
      · intro w
        rw [plus,minus]
        try dsimp only
        linarith [sq_le e x hx i w]
    · apply le_trans (add_pair (flip e i) _
        (fun w => signedSum e x s w ^ 4 + 6 * signedSum e x s w ^ 2 + 1) ?_)
      · have hd : 0 ≤ dimR n := by unfold dimR; positivity
        rw [sum_add_distrib,sum_add_distrib,← mul_sum,word_sum_const]
        linarith [ih.1,ih.2]
      · intro w
        rw [plus,minus]
        try dsimp only
        have h := sq_le e x hx i w
        have h2 := pow_le_pow_left₀ (sq_nonneg _) h 2
        linarith [mul_le_mul_of_nonneg_left h (sq_nonneg (signedSum e x s w))]

end XXZ.Step34
