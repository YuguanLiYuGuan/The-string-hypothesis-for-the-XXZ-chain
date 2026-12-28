import AnnalsGibbs.Fusion

/-! Ordered segments for the finite sums of §5. A split is valid at
every interior index. The choice of the largest interior term is used
later in estimates and is unnecessary for these equalities.

The sums are the same Inversion.F as in the transfer-matrix proofs.
Finset.sum_Ico_consecutive is from mathlib v4.36.0 (Apache 2.0). -/
noncomputable section
namespace XXZ.StringsIX.Segment
open AnnalsGibbs.Inversion Finset
set_option maxHeartbeats 950000

variable (q h : ℕ → ℂ)

def Y (i : ℕ) := h i / (q i * q (i+1))
def interior (i j : ℕ) := ∑ n ∈ Ico (i+1) j, Y q h n
def A (i j : ℕ) := F q h i j
def B (i j : ℕ) := F q h (i+1) (j+1)
def C (i j : ℕ) := F q h (i+1) j
def p (i j : ℕ) := A q h i j * B q h i j / (h i * h j)
def Z (i j : ℕ) := A q h i j * q (i+1) / (h i * q j)
def W (i j : ℕ) := B q h i j * q j / (h j * q (i+1))
def xi (i k j : ℕ) := C q h i k * C q h k j / (B q h i k * A q h k j)
def aL (i k j : ℕ) := C q h i k * A q h i j / (A q h k j * h i)
def aR (i k j : ℕ) := C q h k j * B q h i j / (B q h i k * h j)

variable {q h} {i k j l : ℕ}

theorem p_zero (q h : ℕ → ℂ) (j : ℕ) : p q h 0 j = normalized q h j := rfl

theorem F_add (q h : ℕ → ℂ) (hik : i ≤ k) (hkj : k ≤ j) :
    F q h i k * q j + q i * F q h k j = q k * F q h i j := by
  unfold F
  rw [← sum_Ico_consecutive _ hik hkj]
  ring

theorem ordered_four (q h : ℕ → ℂ) (hik : i ≤ k) (hkj : k ≤ j) (hjl : j ≤ l) :
    F q h i j * F q h k l = F q h i k * F q h j l + F q h k j * F q h i l := by
  unfold F
  rw [← sum_Ico_consecutive _ hik (hkj.trans hjl),
    ← sum_Ico_consecutive _ hkj hjl,← sum_Ico_consecutive _ hik hkj]
  ring

theorem F_edge (h : ℕ → ℂ) (hi : q i ≠ 0) (hi' : q (i+1) ≠ 0) :
    F q h i (i+1) = h i := by
  rw [F,sum_Ico_succ_top le_rfl,Ico_self,sum_empty,zero_add]
  field_simp

theorem finite (h : ℕ → ℂ) (hij : i < j)
    (hi : q i ≠ 0) (hi' : q (i+1) ≠ 0) (hj : q j ≠ 0) (hj' : q (j+1) ≠ 0) :
    A q h i j * B q h i j = h i * h j + C q h i j * F q h i (j+1) := by
  rw [A,B,C,ordered_four q h (Nat.le_succ i) (show i+1 ≤ j from hij) (Nat.le_succ j),
    F_edge h hi hi',F_edge h hj hj']

theorem ZW (h : ℕ → ℂ) (hi' : q (i+1) ≠ 0) (hj : q j ≠ 0) :
    Z q h i j * W q h i j = p q h i j := by
  rw [Z,W,p]
  simp only [div_eq_mul_inv,mul_inv]
  field_simp

theorem interior_split (q h : ℕ → ℂ) (hik : i < k) (hkj : k < j) :
    interior q h i j = interior q h i k + Y q h k + interior q h k j := by
  unfold interior
  rw [← sum_Ico_consecutive _ (show i+1 ≤ k+1 by omega) (show k+1 ≤ j from hkj),
    sum_Ico_succ_top (show i+1 ≤ k from hik)]

theorem edge_sums (q h : ℕ → ℂ) (hij : i < j) :
    A q h i j = q i * q j * (Y q h i + interior q h i j) ∧
    B q h i j = q (i+1) * q (j+1) * (interior q h i j + Y q h j) ∧
    C q h i j = q (i+1) * q j * interior q h i j := by
  simp only [A,B,C,F,interior,Y,sum_Ico_succ_top (show i+1 ≤ j from hij),
    sum_eq_sum_Ico_succ_bot hij,and_self]

theorem single_C (q h : ℕ → ℂ) (i : ℕ) : C q h i (i+1) = 0 := by simp [C,F]

theorem single_xi (q h : ℕ → ℂ) (hs : k = i+1 ∨ j = k+1) : xi q h i k j = 0 := by
  rcases hs with rfl | rfl <;> simp [xi,single_C]

theorem crossing (h : ℕ → ℂ) (hik : i < k) (hkj : k < j)
    (hk : q k ≠ 0) (hk' : q (k+1) ≠ 0) :
    B q h i k * A q h k j = h k * C q h i j + C q h i k * C q h k j := by
  have e := ordered_four q h (show i+1 ≤ k from hik) (Nat.le_succ k) (show k+1 ≤ j from hkj)
  rw [F_edge h hk hk'] at e
  rw [B,A,C,C,C,e,add_comm]

theorem left_product (h : ℕ → ℂ) (hik : i < k) (hkj : k < j)
    (hi : q i ≠ 0) (hi' : q (i+1) ≠ 0) :
    A q h i k * C q h i j = h i * A q h k j + C q h i k * A q h i j := by
  have e := ordered_four q h (Nat.le_succ i) (show i+1 ≤ k from hik) hkj.le
  rw [F_edge h hi hi'] at e
  exact e

theorem right_product (h : ℕ → ℂ) (hik : i < k) (hkj : k < j)
    (hj : q j ≠ 0) (hj' : q (j+1) ≠ 0) :
    C q h i j * B q h k j = B q h i k * h j + C q h k j * B q h i j := by
  have e := ordered_four q h (Nat.succ_le_succ hik.le) (show k+1 ≤ j from hkj) (Nat.le_succ j)
  rw [F_edge h hj hj'] at e
  exact e

#print axioms XXZ.StringsIX.Segment.ordered_four
#print axioms XXZ.StringsIX.Segment.finite
#print axioms XXZ.StringsIX.Segment.ZW
#print axioms XXZ.StringsIX.Segment.crossing
#print axioms XXZ.StringsIX.Segment.left_product
#print axioms XXZ.StringsIX.Segment.right_product
end XXZ.StringsIX.Segment
end
