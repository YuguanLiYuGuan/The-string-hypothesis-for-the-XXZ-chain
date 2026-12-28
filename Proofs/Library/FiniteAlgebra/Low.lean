import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Step 61, count §§2 and 4.2. The ordinary Wronskian and the
multiplicative difference Wronskian have the same lowest-term test. -/
noncomputable section
open Finset
namespace XXZ.Step61.Auxiliary

abbrev Seq := ℕ → ℂ

def mixed (a : ℕ → ℕ → ℂ) (u v : Seq) (l : ℕ) :=
  ∑ i ∈ range (l+1), a i (l-i) * u i * v (l-i)

theorem low (a : ℕ → ℕ → ℂ) {u v : Seq} {i j : ℕ}
    (hu : ∀ l < i, u l = 0) (hv : ∀ l < j, v l = 0) :
    mixed a u v (i+j) = a i j * u i * v j := by
  unfold mixed
  rw [sum_eq_single_of_mem i (mem_range.mpr (by omega)),Nat.add_sub_cancel_left]
  intro m hm' hm
  rw [mem_range] at hm'
  rcases lt_or_gt_of_ne hm with h|h
  · rw [hu m h,mul_zero,zero_mul]
  · rw [hv _ (by omega),mul_zero]

structure Skew (c : ℕ → ℕ → ℂ) : Prop where
  flip : ∀ i j, c i j = -c j i
  zero : ∀ i j, c i j = 0 ↔ i = j

variable {a c : ℕ → ℕ → ℂ} {p b : ℕ} {P S : Seq} {A : ℂ}

theorem Skew.self (hc : Skew c) (P : Seq) (k : ℕ) : mixed c P P k = 0 := by
  have he : mixed c P P k = -mixed c P P k := by
    unfold mixed
    conv_lhs => rw [← sum_range_reflect]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    rw [show k+1-1-i = k-i by omega, Nat.sub_sub_self (by omega : i ≤ k)]
    rw [hc.flip (k-i) i]
    ring
  linear_combination he/2

theorem Skew.eliminate (hc : Skew c) {j : ℕ} (hj : P j ≠ 0)
    (hl : ∀ i < j, P i = 0) (hs : S j = 0)
    (h : ∀ l ≤ j+b, mixed c S P l = 0) :
    ∀ i ≤ b, S i = 0 := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    by_cases he : i = j
    · rwa [he]
    have hh := h (i+j) (by omega)
    rw [low c (fun l hl' => ih l hl' (by omega)) hl] at hh
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hj)).resolve_left
      (fun h' => he ((hc.zero _ _).mp h'))

theorem zero_fibre (hpb : p ≤ b) (ha : ∀ i, a i i = 1) (hc : Skew c)
    (hp : P p = 1) (hp' : ∀ j, p < j → P j = 0)
    (hs : S p = 0) (hb : p < b → S b ≠ 0) (hA : p = b → A = 1)
    (hz : ∀ k < p+b, A * mixed a P P k + mixed c S P k = 0) :
    (∀ i < p, P i = 0) ∧ (∀ i < b, S i = 0) ∧ (p < b → A = 0) := by
  classical
  have hex : ∃ j, P j ≠ 0 := ⟨p,by simp [hp]⟩
  let j := Nat.find hex
  have hj : P j ≠ 0 := Nat.find_spec hex
  have hjp : j ≤ p := Nat.find_min' hex (by simp [hp])
  have hl (l : ℕ) (h : l < j) : P l = 0 := not_not.mp (Nat.find_min hex h)
  have hS : ∀ i < j, S i = 0 := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hh := hz (i+j) (by omega)
      rw [low a (fun l h => hl l (by omega)) hl,hl i hi,mul_zero,zero_mul,
        mul_zero,zero_add, low c (fun l h => ih l h (by omega)) hl] at hh
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right hj)).resolve_left
        (fun h' => hi.ne ((hc.zero _ _).mp h'))
  have ha0 (h : j+j < p+b) : A = 0 := by
    have hh := hz (j+j) h
    rw [low a hl hl, low c hS hl, ha, (hc.zero j j).mpr rfl,zero_mul,zero_mul,
      add_zero,one_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_right (mul_ne_zero hj hj)
  have ha' (h : p < b) := ha0 (by omega : j+j < p+b)
  have heq : j = p := by
    by_contra hne
    have a0 := ha0 (by omega)
    have hlt : p < b := lt_of_le_of_ne hpb (by
      intro e
      exact zero_ne_one (a0.symm.trans (hA e)))
    let W := fun i => S i * P j - S j * P i
    have hW (l : ℕ) (he : l ≤ j+b) : mixed c W P l = 0 := by
      have hs0 := hz l (by omega)
      rw [a0,zero_mul,zero_add] at hs0
      calc
        _ = mixed c S P l * P j - S j * mixed c P P l := by
          unfold mixed W
          rw [sum_mul,mul_sum,← sum_sub_distrib]
          exact sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [hs0,hc.self,zero_mul,mul_zero,sub_zero]
    have hw := hc.eliminate hj hl (show W j = 0 by simp [W]) hW b le_rfl
    simp only [W,hp' _ hlt,mul_zero,sub_zero] at hw
    exact mul_ne_zero (hb hlt) hj hw
  have hp0 : ∀ i < p, P i = 0 := heq ▸ hl
  refine ⟨hp0,?_,ha'⟩
  intro i hi
  by_cases e : p = b
  · exact hS i (by omega)
  have h0 (l : ℕ) (he : l ≤ p+i) : mixed c S P l = 0 := by
    have hh := hz l (by omega)
    rwa [ha' (by omega),zero_mul,zero_add] at hh
  exact hc.eliminate (by rw [hp];exact one_ne_zero) hp0 hs h0 i le_rfl

end XXZ.Step61.Auxiliary

