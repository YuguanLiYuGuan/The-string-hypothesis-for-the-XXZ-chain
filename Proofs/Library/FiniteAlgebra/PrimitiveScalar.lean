import XXZ.PhaseThreePrimitivePolynomial

/-! The consecutive three-term identity used in Step 20 §3. B is
multiplied here by the common factor Y^n, so that only q has an
integer exponent. All scalar denominators involving the Baxter
polynomial remain on the V side. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Comparison.Fused
open Step37

variable {n : ℕ} {z : ℂ} {p : Line n}

def beta (p : Line n) (a : ℤ) (z : ℂ) := p.q^(-a*(n:ℤ)) * p.baxter (p.q^a*z)

def vValue (p : Line n) (a : ℤ) (z : ℂ) :=
  (1-p.q^a*z)^(2*(2*n)+1) * (1+p.q^a*z)⁻¹ /
    (p.baxter (p.q^(a-1)*z) * p.baxter (p.q^(a+1)*z))

theorem beta_ne {a : ℤ} (h : p.baxter (p.q^a*z) ≠ 0) : beta p a z ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ p.q_ne) h

theorem b_value (a : ℤ) (hl : p.baxter (p.q^(a-1)*z) ≠ 0)
    (hr : p.baxter (p.q^(a+1)*z) ≠ 0) :
    beta p (a-1) z * beta p (a+1) z * vValue p a z = bValue p a z := by
  have hq : p.q^(-(a-1)*(n:ℤ)) * p.q^(-(a+1)*(n:ℤ)) = p.q^(-a*(2*n:ℕ)) := by
    rw [← zpow_add₀ p.q_ne]
    congr 1
    push_cast
    ring
  unfold beta vValue bValue
  rw [mul_mul_mul_comm,hq,mul_assoc,mul_div_cancel₀ _ (mul_ne_zero hl hr),← mul_assoc]

theorem inverse_b (hz : GoodPoint p z) (a : ℤ) : invValue p a z * bValue p a z = 1 := by
  obtain ⟨hp,hm⟩ := hz a
  unfold invValue bValue
  rw [neg_mul,zpow_neg,inv_pow]
  field_simp [zpow_ne_zero _ p.q_ne]

private theorem raw_u (A B C u f g d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0)
    (h : u * B = d * g * A + e * f * C) :
    u * d⁻¹ * e⁻¹ * B = f * d⁻¹ * C + g * e⁻¹ * A := by
  field_simp
  linear_combination h

theorem u_beta (hz : GoodPoint p z) (a : ℤ) :
    uValue p a z * beta p a z =
      bValue p (a-1) z * beta p (a+2) z + bValue p (a+1) z * beta p (a-2) z := by
  have h (k : ℕ) : p.q^k * (p.q^(a-2)*z) = p.q^((k:ℤ)+(a-2))*z := by
    rw [zpow_add₀ p.q_ne,zpow_natCast,mul_assoc]
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have h4 := h 4
  rw [pow_one,show ((1:ℕ):ℤ)+(a-2) = a-1 by omega] at h1
  rw [show ((2:ℕ):ℤ)+(a-2) = a by omega] at h2
  rw [show ((3:ℕ):ℤ)+(a-2) = a+1 by omega] at h3
  rw [show ((4:ℕ):ℤ)+(a-2) = a+2 by omega] at h4
  have ht := p.tq (p.q^(a-2)*z)
  simp only [leftFactor,rightFactor,eval_mul,eval_sub,eval_add,eval_C,eval_X,eval_pow,
    eval_one,h1,h2,h3,h4] at ht
  have hu := raw_u _ _ _ _ _ _ _ _ (hz (a-1)).1 (hz (a+1)).1 ht
  have hq : p.q^(-a*(2*n:ℕ)) * p.q^(-a*(n:ℤ)) =
      p.q^(-(a-1)*(2*n:ℕ)) * p.q^(-(a+2)*(n:ℤ)) := by
    rw [← zpow_add₀ p.q_ne,← zpow_add₀ p.q_ne]
    congr 1
    push_cast
    ring
  have hr : p.q^(-a*(2*n:ℕ)) * p.q^(-a*(n:ℤ)) =
      p.q^(-(a+1)*(2*n:ℕ)) * p.q^(-(a-2)*(n:ℤ)) := by
    rw [← zpow_add₀ p.q_ne,← zpow_add₀ p.q_ne]
    congr 1
    push_cast
    ring
  unfold uValue bValue beta
  calc
    _ = (p.q^(-a*(2*n:ℕ)) * p.q^(-a*(n:ℤ))) *
        (p.transfer (p.q^(a-2)*z) * (1+p.q^(a-1)*z)⁻¹ * (1+p.q^(a+1)*z)⁻¹ *
          p.baxter (p.q^a*z)) := by ring
    _ = _ := by
      rw [hu,mul_add]
      apply congrArg₂ (· + ·)
      · rw [hq]
        ring
      · rw [hr]
        ring

end XXZ.Step61.Fixed.Comparison.Fused
