import XXZ.PhaseFourGAngleFourier

/-! Steps 68 (7), (8) and 69 (1). The real-angle series evaluated at p/s
is a finite rational linear combination of H(ℓ/s) for 0 < ℓ < s. Each
subtraction contributes zero to the first moment of the coefficients. -/
noncomputable section
open Finset Real
namespace XXZ.Step70.Angles

def rationalWeight (u v : ℕ) : ℚ :=
  (1 / (u:ℚ) - 1 / ((u:ℚ)+v))^2 - max (1 / (u:ℚ) - 1 / v) 0 ^ 2

theorem cast_rationalWeight (u v : ℕ) : (rationalWeight u v : ℝ) = w u v := by
  simp only [rationalWeight,w,Rat.cast_sub,Rat.cast_pow,Rat.cast_div,Rat.cast_one,
    Rat.cast_add,Rat.cast_natCast,Rat.cast_max,Rat.cast_zero]

def subtractionCoeff (u v A B l : ℕ) : ℚ :=
  (if l = A then rationalWeight u v else 0) -
    (if l = B then rationalWeight u v else 0) -
    (if l = A-B then rationalWeight u v else 0)

/-- The first argument limits the number of subtractions. The recursion
stops earlier if the two current integer remainders coincide. -/
def coefficients : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℚ
  | 0, _, _, _, _, _ => 0
  | k+1, u, v, A, B, l =>
    if B < A then subtractionCoeff u v A B l + coefficients k (u+v) v (A-B) B l
    else if A < B then subtractionCoeff v u B A l + coefficients k (v+u) u (B-A) A l
    else 0

def bCoeff (p s : ℕ) : ℕ → ℚ := coefficients (s-2) 1 1 (s-p) p

theorem coefficients_swap (k u v A B l : ℕ) :
    coefficients k u v A B l = coefficients k v u B A l := by
  cases k with
  | zero => rfl
  | succ k =>
    rcases lt_trichotomy B A with h | h | h
    · simp only [coefficients, h, not_lt.mpr h.le, ite_true, ite_false]
    · simp only [coefficients,h,lt_self_iff_false,ite_false]
    · simp only [coefficients, h, not_lt.mpr h.le, ite_true, ite_false]

private theorem subtraction_sum {s A B : ℕ} (hA : A < s) (hB : 0 < B) (h : B < A)
    (u v : ℕ) :
    (∑ l ∈ Ioo 0 s, (subtractionCoeff u v A B l : ℝ) * H ((l:ℝ)/s)) =
      w u v * D ((A:ℝ)/s) ((B:ℝ)/s) := by
  have ha : A ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,hA⟩
  have hb : B ∈ Ioo 0 s := mem_Ioo.mpr ⟨hB,by omega⟩
  have hc : A-B ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,by omega⟩
  simp only [subtractionCoeff,Rat.cast_sub,apply_ite (fun q : ℚ => (q:ℝ)),
    Rat.cast_zero,cast_rationalWeight,sub_mul,ite_mul,zero_mul,sum_sub_distrib,
    sum_ite_eq',ha,hb,hc,ite_true]
  rw [D,Nat.cast_sub h.le,sub_div]
  ring

private theorem subtraction_moment {s A B : ℕ} (hA : A < s) (hB : 0 < B) (h : B < A)
    (u v : ℕ) :
    (∑ l ∈ Ioo 0 s, (l:ℚ) * subtractionCoeff u v A B l) = 0 := by
  have ha : A ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,hA⟩
  have hb : B ∈ Ioo 0 s := mem_Ioo.mpr ⟨hB,by omega⟩
  have hc : A-B ∈ Ioo 0 s := mem_Ioo.mpr ⟨by omega,by omega⟩
  simp only [subtractionCoeff,mul_sub,mul_ite,mul_zero,sum_sub_distrib,
    sum_ite_eq',ha,hb,hc,ite_true]
  rw [Nat.cast_sub h.le]
  ring

theorem coefficients_data {s A B : ℕ} (hA : A ∈ Ioo 0 s) (hB : B ∈ Ioo 0 s)
    (k u v : ℕ) (hk : A+B ≤ k+2) :
    HasSum (fun n => term n u v ((A:ℝ)/s) ((B:ℝ)/s))
      (∑ l ∈ Ioo 0 s, (coefficients k u v A B l : ℝ) * H ((l:ℝ)/s)) ∧
    (∑ l ∈ Ioo 0 s, (l:ℚ) * coefficients k u v A B l) = 0 := by
  rw [mem_Ioo] at hA hB
  induction k generalizing u v A B with
  | zero =>
    have h : A = B := by omega
    subst B
    simp only [coefficients,term_tie _ _ _ (show (0:ℝ) ≤ (A:ℝ)/s by positivity),
      Rat.cast_zero,zero_mul,mul_zero,sum_const_zero,hasSum_zero,and_self]
  | succ k ih =>
    wlog h : B ≤ A generalizing u v A B
    · have h' := this hB hA v u (by omega) (by omega)
      have he (n : ℕ) := term_swap n u v (b := (B:ℝ)/s) (show (0:ℝ) ≤ (A:ℝ)/s by positivity)
      simp_rw [he, coefficients_swap (k+1) u v A B]
      exact h'
    rcases h.eq_or_lt with h | h
    · subst B
      simp only [coefficients,lt_self_iff_false,ite_false,
        term_tie _ _ _ (show (0:ℝ) ≤ (A:ℝ)/s by positivity),Rat.cast_zero,zero_mul,
        mul_zero,sum_const_zero,hasSum_zero,and_self]
    obtain ⟨ht,hm⟩ := ih (A := A-B) (B := B) ⟨by omega,by omega⟩ hB (u+v) v (by omega)
    have hle : ((B:ℝ)/s) ≤ ((A:ℝ)/s) :=
      div_le_div_of_nonneg_right (by exact_mod_cast h.le) (by positivity)
    have hd : ((A-B:ℕ):ℝ)/s = (A:ℝ)/s-(B:ℝ)/s := by rw [Nat.cast_sub h.le,sub_div]
    simp only [coefficients,h,ite_true,Rat.cast_add,add_mul,mul_add,sum_add_distrib,
      subtraction_moment hA.2 hB.1 h,subtraction_sum hA.2 hB.1 h,hm,zero_add,and_true]
    rw [← hasSum_nat_add_iff' 1,sum_range_one]
    rw [hd] at ht
    simpa only [term,ite_eq_left hle,add_sub_cancel_left] using ht

theorem bCoeff_moment {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    (∑ l ∈ Ioo 0 s, (l:ℚ) * bCoeff p s l) = 0 :=
  (coefficients_data (A := s-p) (B := p) (s := s) (by rw [mem_Ioo]; omega)
    (by rw [mem_Ioo]; omega) (s-2) 1 1 (by omega)).2

theorem G_rational {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    G ((p:ℝ)/s) = ∑ l ∈ Ioo 0 s, (bCoeff p s l : ℝ) * H ((l:ℝ)/s) := by
  have ht := (coefficients_data (A := s-p) (B := p) (s := s) (by rw [mem_Ioo]; omega)
    (by rw [mem_Ioo]; omega) (s-2) 1 1 (by omega)).1.tsum_eq
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [Nat.cast_sub hs.le,sub_div,div_self hs'.ne'] at ht
  exact ht

theorem G_rational_clausen {p s : ℕ} (hp : 0 < p) (hs : p < s) :
    G ((p:ℝ)/s) = ∑ l ∈ Ioo 0 s, (bCoeff p s l : ℝ) *
      (-2*((l:ℝ)/s) * log (2*sin (π*((l:ℝ)/s))) - clausen (2*π*((l:ℝ)/s))/π) := by
  rw [G_rational hp hs]
  apply sum_congr rfl
  intro l hl
  have hs' : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [H_eq_clausen (show (l:ℝ)/s ∈ Set.Ico (0:ℝ) 1 from
    ⟨by positivity, (div_lt_one hs').mpr (by exact_mod_cast (mem_Ioo.mp hl).2)⟩)]

end XXZ.Step70.Angles
