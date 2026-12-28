import XXZ.FcWronskianExpr
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! The discarded coefficient of (F) is 1, and the low coefficients
determine the entire site polynomial. -/
noncomputable section
open Polynomial
namespace XXZ.Step37.FcWronskian

private theorem argSum_le (z : ℂ) : (argSum z).natDegree ≤ 1 :=
  natDegree_add_le_of_degree_le ((natDegree_C_mul_le ..).trans natDegree_X_le)
    (by rw [natDegree_C]; exact Nat.zero_le 1)

private theorem argProd_monic (z : ℂ) : (argProd z).Monic :=
  (monic_X_sub_C _).pow _

private theorem argProd_degree (z : ℂ) : (argProd z).natDegree = 2 := by
  rw [argProd, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C]

private theorem argProd_le (z : ℂ) : (argProd z).natDegree ≤ 2 := (argProd_degree z).le

private theorem reduce_bounds (z : ℂ) (n : ℕ) (a : ℂ) (u : Fin (n+1) → ℂ) :
    (reduce z (n+1) a u).1.natDegree ≤ n ∧
    (reduce z (n+1) a u).2.natDegree ≤ n+1 := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun i => u i.succ)
    rw [reduce]
    constructor
    · exact natDegree_add_le_of_degree_le
        ((natDegree_mul_le_of_le (argSum_le z) h).trans (by omega)) k
    · exact (natDegree_sub_le_of_le (natDegree_C _).le
        (natDegree_mul_le_of_le (argProd_le z) h)).trans (by omega)

private theorem reduce_T_bounds (z : ℂ) (n : ℕ) (u : Fin (n+2) → ℂ) :
    (reduce z (n+2) 0 u).1.natDegree ≤ n ∧
    (reduce z (n+2) 0 u).2.natDegree ≤ n+1 := by
  induction n with
  | zero => simp [reduce]
  | succ n ih =>
    obtain ⟨h,k⟩ := ih (fun i => u i.succ)
    rw [reduce]
    constructor
    · exact natDegree_add_le_of_degree_le
        ((natDegree_mul_le_of_le (argSum_le z) h).trans (by omega)) k
    · exact (natDegree_sub_le_of_le (natDegree_C _).le
        (natDegree_mul_le_of_le (argProd_le z) h)).trans (by omega)

private theorem product_leading (n : ℕ) (z : ℂ) (u : Fin n → ℂ) :
    (product z (reduce z n 1 u)).Monic ∧
    (product z (reduce z n 1 u)).natDegree = n+n := by
  induction n with
  | zero => simp [product, reduce]
  | succ n ih =>
    let p := reduce z n 1 (fun i => u i.succ)
    let e := C (u 0) *
      (argSum z * (argSum z * p.1 + p.2) - argProd z * p.1 - argProd z * p.1 + C (u 0))
    have hstep : product z (reduce z (n+1) 1 u) = argProd z * product z p + e := by
      rw [reduce]
      unfold e p product
      ring
    have he : e.natDegree ≤ n+1 := by
      apply (natDegree_C_mul_le ..).trans
      have h : (argSum z * p.1 + p.2).natDegree ≤ n := (reduce_bounds z n 1 u).1
      have k : (argProd z * p.1).natDegree ≤ n+1 := by
        cases n with
        | zero => simp [p, reduce]
        | succ n =>
          exact (natDegree_mul_le_of_le (argProd_le z)
            (reduce_bounds z n 1 (fun i => u i.succ)).1).trans (by omega)
      have a := (natDegree_mul_le_of_le (argSum_le z) h).trans
        (show 1+n ≤ n+1 by omega)
      exact natDegree_add_le_of_degree_le
        ((natDegree_sub_le_of_le ((natDegree_sub_le_of_le a k).trans (le_of_eq (max_self _))) k).trans
          (by simp)) (by simp)
    obtain ⟨hm,hd⟩ := ih (fun i => u i.succ)
    have hprod : (argProd z * product z p).natDegree = n+1+(n+1) := by
      rw [(argProd_monic z).natDegree_mul hm, argProd_degree, hd]
      omega
    have hlt : e.natDegree < (argProd z * product z p).natDegree := by omega
    rw [hstep]
    exact ⟨((argProd_monic z).mul hm).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans hprod⟩

private theorem correction_lt (n : ℕ) (z : ℂ) (x : Index n → ℂ) (hn : 0 < n) :
    ((1+X) * divided (reduce z n 0 (x ∘ Sum.inr))
      (reduce z n 1 (x ∘ Sum.inl))).natDegree < n+n := by
  match n with
  | 0 => omega
  | 1 =>
    simp only [divided, reduce, mul_zero, add_zero, zero_add, sub_zero, map_zero, map_one,
      zero_mul, mul_one, zero_sub]
    apply lt_of_le_of_lt natDegree_mul_le
    have h : (1 + (X : ℂ[X])).natDegree ≤ 1 :=
      natDegree_add_le_of_degree_le (by simp) (by simp)
    simp only [natDegree_neg, natDegree_C, add_zero]
    exact lt_of_le_of_lt h (by decide)
  | n+2 =>
    obtain ⟨hA,hB⟩ := reduce_bounds z (n+1) 1 (x ∘ Sum.inl)
    obtain ⟨hT,hU⟩ := reduce_T_bounds z n (x ∘ Sum.inr)
    have hc := natDegree_sub_le_of_le (natDegree_mul_le_of_le hT hB)
      (natDegree_mul_le_of_le hU hA)
    have h1 : (1+(X:ℂ[X])).natDegree ≤ 1 := natDegree_add_le_of_degree_le (by simp) (by simp)
    exact lt_of_le_of_lt (natDegree_mul_le_of_le h1 hc) (by omega)

theorem site_leading (n : ℕ) (z : ℂ) (x : Index n → ℂ) :
    (site n z x).Monic ∧ (site n z x).natDegree = n+n := by
  by_cases hn : n = 0
  · subst n
    simp [site, product, reduce, divided]
  obtain ⟨hm,hd⟩ := product_leading n z (x ∘ Sum.inl)
  have hlt := (correction_lt n z x (Nat.pos_of_ne_zero hn)).trans_eq hd.symm
  exact ⟨hm.add_of_left (degree_lt_degree hlt),
    (natDegree_add_eq_left_of_natDegree_lt hlt).trans hd⟩

theorem input_low (n : ℕ) (a : ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (input n a v).coeff i.val = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [input]
    · simp only [input, Fin.val_succ, coeff_add, coeff_X_mul,
        coeff_C_of_ne_zero (Nat.succ_ne_zero _), add_zero, ih]

theorem input_top (n : ℕ) (a : ℂ) (v : Fin n → ℂ) :
    (input n a v).coeff n = a := by
  induction n with
  | zero => simp [input]
  | succ n ih =>
    simp only [input, coeff_add, coeff_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _),
      add_zero, ih]

theorem input_high (n : ℕ) (a : ℂ) (v : Fin n → ℂ) (i : ℕ) (hi : n < i) :
    (input n a v).coeff i = 0 := by
  induction n generalizing i with
  | zero => rw [input, coeff_C_of_ne_zero hi.ne']
  | succ n ih =>
    cases i with
    | zero => omega
    | succ i =>
      rw [input, coeff_add, coeff_X_mul, coeff_C_of_ne_zero (Nat.succ_ne_zero _), add_zero]
      exact ih _ _ (by omega)

theorem Q_leading (n : ℕ) (x : Index n → ℂ) : (Q n x).Monic ∧ (Q n x).natDegree = n := by
  have h : (Q n x).natDegree ≤ n :=
    natDegree_le_iff_coeff_eq_zero.mpr (fun i h => input_high n 1 _ i h)
  have h1 : (Q n x).coeff n = 1 := input_top n 1 _
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one n h h1,
    h.antisymm (le_of_not_gt fun ht => one_ne_zero (h1.symm.trans (coeff_eq_zero_of_natDegree_lt ht)))⟩

theorem T_degree_lt (n : ℕ) (x : Index n → ℂ) : (T n x).degree < n := by
  apply (degree_lt_iff_coeff_zero _ _).mpr
  intro i hi
  rcases eq_or_lt_of_le hi with rfl | h
  · exact input_top _ 0 _
  · exact input_high _ 0 _ i h

theorem site_reconstruct (n : ℕ) (z : ℂ) (x : Index n → ℂ) :
    site n z x = input (n+n) 1 (mapCoeff n z x ∘ finSumFinEquiv.symm) := by
  obtain ⟨hm,hd⟩ := site_leading n z x
  ext i
  rcases lt_trichotomy i (n+n) with h | rfl | h
  · let j : Fin (n+n) := ⟨i,h⟩
    change _ = (input (n+n) 1 _).coeff j.val
    rw [input_low, Function.comp_apply, mapCoeff, Equiv.apply_symm_apply]
  · rw [input_top]
    exact hd ▸ hm.coeff_natDegree
  · rw [input_high _ _ _ i h, coeff_eq_zero_of_natDegree_lt (hd.trans_lt h)]

end XXZ.Step37.FcWronskian
