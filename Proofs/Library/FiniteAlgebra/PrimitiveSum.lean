import XXZ.PhaseThreePrimitiveScalar

/-! Step 20, equations (2) and (4). Only the scalar sum uses denominators
containing Baxter values. At a zero of one of those denominators the
identity is used on a punctured neighbourhood instead. -/

noncomputable section
open Finset
namespace XXZ.Step61.Fixed.Comparison.Fused

variable {n : ℕ} {z : ℂ} {p : Line n}

private theorem consecutive (b c u x v w L A B C s : ℂ) (hi : x*b=1)
    (hu : u*B=b*C+c*A) (hv : A*B*v=b) (hw : B*C*w=c) (hne : B ≠ 0) :
    x*(u*(L*B*(s+v))-c*(L*A*s)) = L*C*(s+v+w) := by
  have hc : c*A*v = b*C*w := by
    apply mul_left_cancel₀ hne
    rw [← hv,← hw]
    ring
  calc
    _ = x * ((u*B)*L*(s+v)-c*(L*A*s)) := by ring
    _ = x * (b*L*C*(s+v) + L*(c*A*v)) := by rw [hu]; ring
    _ = x*b * (L*C*(s+v+w)) := by rw [hc]; ring
    _ = _ := by rw [hi,one_mul]

theorem pair_value (hz : GoodPoint p z) (l : ℤ) (k : ℕ)
    (ho : ∀ i : ℕ, i ≤ k+1 → p.baxter (p.q^(l+2*(i:ℤ)-1)*z) ≠ 0) :
    let a := l+2*(k:ℤ)
    (pairValue p l z k).1 =
      beta p (l-1) z * beta p (a+1) z * ∑ i ∈ range (k+1), vValue p (l+2*(i:ℤ)) z ∧
    (pairValue p l z k).2 =
      beta p (l-1) z * beta p (a-1) z * ∑ i ∈ range k, vValue p (l+2*(i:ℤ)) z := by
  induction k with
  | zero =>
    have h1 := ho 1 le_rfl
    rw [show l+2*((1:ℕ):ℤ)-1 = l+1 by omega] at h1
    simp only [pairValue,Nat.cast_zero,mul_zero,add_zero,zero_add,sum_range_one,range_zero,sum_empty]
    exact ⟨(b_value l (by simpa using ho 0 (by decide)) h1).symm,trivial⟩
  | succ k ih =>
    let a := l + 2*(k:ℤ)
    obtain ⟨h₁,h₂⟩ := ih (fun i hi => ho i (by omega))
    have hn₀ : p.baxter (p.q^(a-1)*z) ≠ 0 := ho k (by omega)
    have hn₁ : p.baxter (p.q^(a+1)*z) ≠ 0 := by
      rw [show a+1 = l+2*((k+1:ℕ):ℤ)-1 by dsimp [a]; omega]
      exact ho (k+1) (by omega)
    have hn₂ : p.baxter (p.q^((a+2)+1)*z) ≠ 0 := by
      rw [show a+2+1 = l+2*((k+2:ℕ):ℤ)-1 by dsimp [a]; omega]
      exact ho (k+2) le_rfl
    have hv := b_value a hn₀ hn₁
    have hw := b_value (p := p) (z := z) (a+2) (by rw [show a+2-1=a+1 by omega]; exact hn₁) hn₂
    rw [show a+2-1=a+1 by omega] at hw
    have hu := u_beta hz (a+1)
    rw [show a+1-1=a by omega,show a+1+2=a+2+1 by omega,
        show a+1+1=a+2 by omega,show a+1-2=a-1 by omega] at hu
    dsimp only [pairValue]
    rw [show l+2*((k+1:ℕ):ℤ) = a+2 by dsimp [a]; omega,
      show a+2-1=a+1 by omega,h₁,h₂]
    constructor
    · rw [sum_range_succ _ (k+1),sum_range_succ _ k,
        show l+2*((k+1:ℕ):ℤ) = a+2 by dsimp [a]; omega]
      exact consecutive _ _ _ _ _ _ _ _ _ _ _ (inverse_b hz a) hu hv hw (beta_ne hn₁)
    · rfl

/-- On the ordinary domain the recursive expression is the full sum.
The outer factor at the negative shift is left in its original place. -/
theorem value_sum (hz : GoodPoint p z) (j : ℕ)
    (ho : ∀ i : ℕ, i ≤ j+1 → p.baxter (p.q^(-(j:ℤ)+2*(i:ℤ)-1)*z) ≠ 0) :
    value p j z =
      (if Even j then 1+z else 1) * p.q^((j+1)*(2*n)) *
        p.baxter (p.q^(-(j:ℤ)-1)*z) * p.baxter (p.q^((j:ℤ)+1)*z) *
          ∑ i ∈ range (j+1), vValue p (-(j:ℤ)+2*(i:ℤ)) z := by
  have h := (pair_value hz (-(j:ℤ)) j ho).1
  rw [show -(j:ℤ)+2*(j:ℤ) = (j:ℤ) by omega] at h
  have he : p.q^(-(-(j:ℤ)-1)*(n:ℤ)) * p.q^(-((j:ℤ)+1)*(n:ℤ)) = 1 := by
    rw [← zpow_add₀ p.q_ne,show -(-(j:ℤ)-1)*(n:ℤ) + -((j:ℤ)+1)*(n:ℤ) = 0 by ring,
      zpow_zero]
  rw [value,h,beta,beta,mul_mul_mul_comm _ (p.baxter _) _ (p.baxter _),he,one_mul]
  ring

end XXZ.Step61.Fixed.Comparison.Fused
