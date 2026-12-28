import XXZ.PhaseThreePrimitiveFraction

/-! Clear the inverses of 1 ± q^a Y. For a < 0 use Y ± q^(-a),
and for a = 0 the clearing polynomial is independent of the line. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n : ℕ}

private def linear (s : Bool) (q : ℂ) : ℂ[X] :=
  if s then 1 - C q * X else 1 + C q * X

private theorem linear_zero (s : Bool) (q : ℂ) : (linear s q).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  cases s <;> simp [linear]

private theorem linear_ne (s : Bool) (a : ℤ) (p : Line n) (z : ℂ) (hz : GoodPoint p z) :
    (linear s (p.q^a)).eval z ≠ 0 := by
  cases s
  · simpa [linear] using (hz a).1
  · simpa [linear] using (hz a).2

private theorem linear_aux (s : Bool) (a : ℤ) (D : List Factor) (K : ℂ[X])
    (c : Line n → ℂ) (hK : K.coeff 0 = 1)
    (h : ∀ p, K * clearPoly p D = C (c p) * linear s (p.q^a)) :
    Clears (fun p : Line n => (linear s (p.q^a) : PowerSeries ℂ)⁻¹)
      (fun p z => ((linear s (p.q^a)).eval z)⁻¹) := by
  refine ⟨D,K,0,fun p => C (c p),hK,?_⟩
  intro p
  refine ⟨by simp,?_,?_⟩
  · rw [h,coe_mul,mul_assoc,PowerSeries.mul_inv_cancel _ (by
      rw [constantCoeff_coe,linear_zero]; exact one_ne_zero),mul_one]
  · intro z hz
    rw [h,eval_mul,mul_assoc,mul_inv_cancel₀ (linear_ne s a p z hz),mul_one]

private theorem linear_inv (n : ℕ) (s : Bool) (a : ℤ) :
    Clears (fun p : Line n => (linear s (p.q^a) : PowerSeries ℂ)⁻¹)
      (fun p z => ((linear s (p.q^a)).eval z)⁻¹) := by
  cases a with
  | ofNat m =>
    cases m with
    | zero =>
      apply linear_aux s _ [] (linear s 1) (fun _ => 1) (linear_zero _ _)
      intro p
      simp [clearPoly]
    | succ k =>
      apply linear_aux s _ [⟨k,s,false⟩] 1 (fun _ => 1) (by simp)
      intro p
      rw [Int.ofNat_eq_natCast,zpow_natCast]
      cases s <;> simp [clearPoly,Factor.poly,linear]
  | negSucc k =>
    let c (p : Line n) := if s then -(p.q^(k+1)) else p.q^(k+1)
    apply linear_aux s _ [⟨k,s,true⟩] 1 c (by simp)
    intro p
    have h : C (p.q^(k+1)) * C ((p.q^(k+1))⁻¹) = 1 := by
      rw [← map_mul,mul_inv_cancel₀ (pow_ne_zero _ p.q_ne),map_one]
    cases s
    · simp only [clearPoly,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,one_mul,Factor.poly,c,linear,Bool.false_eq_true,↓reduceIte,zpow_negSucc]
      rw [mul_add,mul_one,← mul_assoc,h,one_mul,add_comm]
    · simp only [clearPoly,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,
        mul_one,one_mul,Factor.poly,c,linear,↓reduceIte,zpow_negSucc,map_neg]
      rw [neg_mul,mul_sub,mul_one,← mul_assoc,h,one_mul,neg_sub]

theorem plus_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => (plus p a)⁻¹) (fun p z => (1+p.q^a*z)⁻¹) := by
  simpa [linear,plus,shift] using linear_inv n false a

theorem minus_clears (n : ℕ) (a : ℤ) :
    Clears (fun p : Line n => (minus p a)⁻¹) (fun p z => (1-p.q^a*z)⁻¹) := by
  simpa [linear,minus,shift] using linear_inv n true a

end XXZ.Step61.Fixed.Comparison.Fused
