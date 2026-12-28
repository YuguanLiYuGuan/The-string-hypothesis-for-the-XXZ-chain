import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-! Koszul differential on subsets. We need exactness when the ideal
contains a regular sequence of the right length, before proving regularity
of its given generators. No library hypothesis of regularity of those
generators is used here. -/
noncomputable section
namespace XXZ.Step37.WeightedMap.Koszul
open Finset
variable {σ R : Type*} [LinearOrder σ] [CommRing R]

def sign (s : Finset σ) (i : σ) : R :=
  ∏ j ∈ s, if j < i then -1 else 1

theorem sign_sq (s : Finset σ) (i : σ) :
    (sign s i : R) * sign s i = 1 := by
  unfold sign
  rw [← prod_mul_distrib]
  exact prod_eq_one fun j _ => by split <;> simp

theorem ins {s : Finset σ} {i : σ} (hi : i ∉ s) (j : σ) :
    (sign (insert i s) j : R) = (if i < j then -1 else 1) * sign s j :=
  prod_insert hi

abbrev Chains (σ R : Type*) := Finset σ → R

def face (q : σ → R) (i : σ) (c : Chains σ R) (s : Finset σ) :=
  if i ∈ s then 0 else q i * sign s i * c (insert i s)

def raise (i : σ) (c : Chains σ R) (s : Finset σ) :=
  if i ∈ s then sign s i * c (s.erase i) else 0

theorem face_pair (q : σ → R) (c : Chains σ R) (s : Finset σ) (i j : σ) :
    face q i (face q j c) s = -face q j (face q i c) s := by
  by_cases hi : i ∈ s
  · simp [face,hi]
  by_cases hj : j ∈ s
  · simp [face,hj]
  rcases lt_trichotomy i j with h | h | h
  · simp [face,hi,hj,h.ne,h.ne',ins hi,ins hj,h,h.not_gt,insert_comm i j]
    ring
  · subst j; simp [face]
  · simp [face,hi,hj,h.ne,h.ne',ins hi,ins hj,h,h.not_gt,insert_comm i j]
    ring

theorem homotopy_point (q : σ → R) (c : Chains σ R) (s : Finset σ) (i j : σ) :
    face q j (raise i c) s + raise i (face q j c) s =
      if i = j then q i * c s else 0 := by
  by_cases he : i = j
  · subst j
    by_cases hi : i ∈ s
    · simp only [face,raise,hi,ite_true,mem_erase,ne_eq,not_true_eq_false,false_and,
        ite_false,insert_erase hi,zero_add]
      have h : (sign (s.erase i) i : R) = sign s i := by
        simpa only [insert_erase hi,lt_self_iff_false,ite_false,one_mul] using
          (ins (R := R) (notMem_erase i s) i).symm
      rw [h]
      calc
        _ = q i * c s * (sign s i * sign s i) := by ring
        _ = _ := by rw [sign_sq,mul_one]
    · simp only [face,raise,hi,ite_false,ite_true,mem_insert_self,erase_insert hi,
        ins hi,lt_self_iff_false,one_mul,add_zero]
      calc
        _ = q i * c s * (sign s i * sign s i) := by ring
        _ = _ := by rw [sign_sq,mul_one]
  by_cases hi : i ∈ s
  · by_cases hj : j ∈ s
    · simp [raise,face,hi,hj,he,Ne.symm he]
    have h : (sign s j : R) =
        (if i < j then -1 else 1) * sign (s.erase i) j := by
      simpa only [insert_erase hi] using (ins (R := R) (notMem_erase i s) j)
    rcases lt_or_gt_of_ne he with hl|hl <;>
      simp [raise,face,hi,hj,he,Ne.symm he,ins hj,h,hl,hl.not_gt,
        erase_insert_of_ne (Ne.symm he)] <;> ring
  · simp [raise,face,hi,he]

variable [Fintype σ]

def d (q : σ → R) (c : Chains σ R) (s : Finset σ) :=
  ∑ i, face q i c s

theorem d_raise (q : σ → R) (i : σ) (c : Chains σ R) (s : Finset σ) :
    d q (raise i c) s + raise i (d q c) s = q i * c s := by
  have he : raise i (d q c) s = ∑ j, raise i (face q j c) s := by
    by_cases hi : i ∈ s <;> simp [raise,d,hi,mul_sum]
  rw [he,d,← sum_add_distrib]
  simp [homotopy_point]

theorem dd (q : σ → R) (c : Chains σ R) (s : Finset σ) :
    d q (d q c) s = 0 := by
  have he (i : σ) : face q i (d q c) s = ∑ j, face q i (face q j c) s := by
    by_cases hi : i ∈ s <;> simp [face,d,hi,mul_sum]
  unfold d at *
  simp_rw [he]
  rw [← Fintype.sum_prod_type' (fun i j => face q i (face q j c) s)]
  exact sum_involution (fun p _ => (p.2,p.1)) (fun p _ =>
    add_eq_zero_iff_eq_neg.mpr (face_pair q c s p.1 p.2)) (by
      rintro ⟨i,j⟩ _ hn h
      have : i = j := (congrArg Prod.fst h).symm
      subst j;simp [face] at hn) (fun _ _ => mem_univ _) (fun _ _ => rfl)

end XXZ.Step37.WeightedMap.Koszul
