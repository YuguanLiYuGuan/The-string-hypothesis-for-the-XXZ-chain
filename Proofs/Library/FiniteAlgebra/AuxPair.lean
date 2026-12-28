import XXZ.PhaseThreeAuxLucas

/-! Step 61 (5) on a multiplicative parameter with distinct shifted
powers, including the punctured radial approach to a root of unity. -/
noncomputable section
open Polynomial
namespace XXZ.Step61.Auxiliary
open Step37.FcWronskian
variable {k l z : ℂ}

def average (k l : ℂ) (j : ℕ) := (k^j + l^j)/2
def delta (k l : ℂ) (j : ℕ) := (k^j - l^j)/(k-l)

theorem recurrence (h : 2*z = k+l) (h' : k*l=1) (j : ℕ) :
    k^(j+2) = k^(j+1)*(2*z)-k^j := by
  rw [h]
  linear_combination -k^j * h'

theorem head_pos (h : 2*z = k+l) (h' : k*l=1) (j : ℕ) :
    (pos z j).natDegree ≤ j ∧ (pos z j).coeff j = average k l j := by
  apply lucas_head
  · simp
  · exact (natDegree_C_mul_le _ _).trans (argSum_head _).1
  · simp [average]
  · rw [coeff_C_mul,(argSum_head z).2,average,pow_one,pow_one,h]
    ring
  intro i
  unfold average
  rw [recurrence h h',recurrence (h.trans (add_comm _ _)) ((mul_comm _ _).trans h')]
  ring

theorem head_neg (h : 2*z = k+l) (h' : k*l=1) (hne : k ≠ l) (j : ℕ) :
    (neg z j).natDegree ≤ j ∧ (neg z j).coeff j = delta k l j := by
  apply lucas_head
  · simp
  · exact natDegree_add_le_of_degree_le (by simp) natDegree_X_le
  · simp [delta]
  · rw [coeff_add,Polynomial.coeff_one,coeff_X_one];simp [delta,sub_ne_zero.mpr hne]
  intro i
  unfold delta
  rw [recurrence h h',recurrence (h.trans (add_comm _ _)) ((mul_comm _ _).trans h')]
  ring

def prodK (z : ℂ) : Kernel := fun i j =>
  if i ≤ j then argProd z ^ i * pos z (j-i) else argProd z ^ j * pos z (i-j)

def diffK (z : ℂ) : Kernel := fun i j =>
  if i ≤ j then -(argProd z ^ i * neg z (j-i)) else argProd z ^ j * neg z (i-j)

theorem shift_head {f : ℕ → ℂ[X]} {a : Seq}
    (hf : ∀ j, (f j).natDegree ≤ j ∧ (f j).coeff j = a j)
    (z : ℂ) {i j : ℕ} (h : i ≤ j) :
    (argProd z ^ i * f (j-i)).natDegree ≤ i+j ∧
      (argProd z ^ i * f (j-i)).coeff (i+j) = a (j-i) := by
  obtain ⟨hp,he⟩ := argProd_head z i
  obtain ⟨hq,hd⟩ := hf (j-i)
  have eq : i+j = 2*i+(j-i) := by omega
  exact ⟨(natDegree_mul_le_of_le hp hq).trans_eq eq.symm,
    by rw [eq,coeff_mul_add_eq_of_natDegree_le hp hq,he,hd,one_mul]⟩

theorem prodK_head (h : 2*z = k+l) (h' : k*l=1) (i j : ℕ) :
    (prodK z i j).natDegree ≤ i+j ∧ diag (prodK z) i j =
      average k l (if i ≤ j then j-i else i-j) := by
  unfold diag prodK
  split_ifs with hij
  · exact shift_head (head_pos h h') _ hij
  · rw [add_comm]
    exact shift_head (head_pos h h') _ (le_of_not_ge hij)

theorem diffK_head (h : 2*z = k+l) (h' : k*l=1) (hne : k ≠ l) (i j : ℕ) :
    (diffK z i j).natDegree ≤ i+j ∧ diag (diffK z) i j =
      if i ≤ j then -delta k l (j-i) else delta k l (i-j) := by
  unfold diag diffK
  split_ifs with hij
  · rw [natDegree_neg,coeff_neg,neg_inj]
    exact shift_head (head_neg h h' hne) _ hij
  · rw [add_comm]
    exact shift_head (head_neg h h' hne) _ (le_of_not_ge hij)

theorem diffK_skew (h : 2*z = k+l) (h' : k*l=1) (hne : k ≠ l)
    (hpow : ∀ m : ℕ, 0 < m → k^m ≠ l^m) : Skew (diag (diffK z)) := by
  have ev (i j : ℕ) := (diffK_head h h' hne i j).2
  constructor
  · intro i j
    rw [ev,ev]
    rcases lt_trichotomy i j with hi|rfl|hi
    · simp [hi.le,hi.not_ge]
    · simp [delta]
    · simp [hi.le,hi.not_ge]
  · intro i j
    rw [ev]
    rcases lt_trichotomy i j with hi|rfl|hi
    · simp [hi.le,hi.ne,delta,sub_ne_zero.mpr hne,
        sub_ne_zero.mpr (hpow (j-i) (by omega))]
    · simp [delta]
    · simp [hi.not_ge,hi.ne',delta,sub_ne_zero.mpr hne,
        sub_ne_zero.mpr (hpow (i-j) (by omega))]

theorem q_general {p b : ℕ} (hpb : p ≤ b) (h : 2*z = k+l) (h' : k*l=1) (hne : k ≠ l)
    (hpow : ∀ m : ℕ, 0 < m → k^m ≠ l^m) :
    Module.Finite (Step37.WeightedMap.ring (@site p b (prodK z) (diffK z)))
      (MvPolynomial (Idx p b) ℂ) ∧
    Step37.WeightedMap.General (@site p b (prodK z) (diffK z)) ((p+b).choose p) := by
  refine site_general _ _ hpb ?_ (diffK_skew h h' hne hpow)
  intro i
  rw [(prodK_head h h' i i).2]
  simp [average]

end XXZ.Step61.Auxiliary

