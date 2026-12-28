import XXZ.PhaseFourIntLeading

/-! Frozen 93B, §7.5. An integral fraction on q = exp(-η) has an
integral leading coefficient in X = q + q⁻¹. Subtracting leading terms
and then using the content ideal recovers the scalar of a primitive polynomial. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Paper93B.Integrality
open Step65 Step65.Integral

private theorem first_equal {f : ℂ → ℂ} {u v : ℂ} (hu : first f u) (hv : first f v) :
    u = v := by
  obtain ⟨A,B,hA,hB,h⟩ := hu
  obtain ⟨P,Q,hP,hQ,g⟩ := hv
  have hq : Set.InjOn (fun t : ℝ => exp (-(t:ℂ))) (Set.Ioi 0) := by
    intro x _ y _ he
    have hn := congrArg (fun w : ℂ => ‖w‖) he
    simpa only [norm_exp,neg_re,ofReal_re,Real.exp_injective.eq_iff,neg_inj] using hn
  have e : A*Q = P*B := by
    apply eq_of_infinite_eval_eq
    apply ((Set.Ioi_infinite (0:ℝ)).image hq).mono
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨hb,he⟩ := h t ht
    obtain ⟨hq,hg⟩ := g t ht
    simp only [Set.mem_ofPred_eq,eval_mul]
    exact (div_eq_div_iff hb hq).mp (he.symm.trans hg)
  simpa only [trailingCoeff_mul,hA,hB,hP,hQ,mul_one] using congrArg trailingCoeff e

private theorem frac_power (m : ℕ) : frac (fun z => (2*cosh z)^m) := by
  induction m with
  | zero => simpa using frac.one
  | succ m ih =>
    simpa only [two_cosh,pow_succ] using ih.mul (frac.q_inv.add frac.q)

theorem coefficients (p : ℂ[X]) (h : frac (Ray.val p)) (i : ℕ) :
    ∃ a : ℤ, (a:ℂ) = p.coeff i := by
  suffices aux : ∀ m : ℕ, ∀ q : ℂ[X], q.support.card ≤ m → frac (Ray.val q) →
      ∃ a : ℤ, (a:ℂ) = q.coeff i from aux _ p le_rfl h
  intro m
  induction m with
  | zero =>
    intro q hm _
    have he : q = 0 := card_support_eq_zero.mp (by omega)
    exact ⟨0,by simp [he]⟩
  | succ m ih =>
    intro q hm hf
    by_cases hq : q = 0
    · exact ⟨0,by simp [hq]⟩
    obtain ⟨a,ha⟩ := first.frac_int hf
    have hlead : (a:ℂ) = q.leadingCoeff := first_equal ha (first.val q)
    by_cases hi : i = q.natDegree
    · exact ⟨a,by rw [hi]; exact hlead⟩
    have hsub : frac (Ray.val q.eraseLead) := by
      rw [← self_sub_C_mul_X_pow,← hlead]
      unfold Ray.val
      simpa only [Ray.val,eval_sub,eval_mul,eval_C,eval_pow,eval_X] using
        hf.sub ((frac.const a).mul (frac_power q.natDegree))
    rw [← q.eraseLead_coeff_of_ne i hi]
    have hk := card_support_eraseLead_add_one hq
    exact ih q.eraseLead (by omega) hsub

/-- Integrality for any primitive integer polynomial, without a monicity assumption. -/
theorem primitive (p : ℤ[X]) (hp : p.IsPrimitive) (c : ℂ)
    (h : frac (fun z => c * Ray.val (Arithmetic.polyC p) z)) :
    ∃ a : ℤ, (a:ℂ) = c := by
  have hq : frac (Ray.val (C c * Arithmetic.polyC p)) := by
    unfold Ray.val
    simpa only [Ray.val,eval_mul,eval_C] using h
  have hc (i : ℕ) : ∃ a : ℤ, (a:ℂ) = c * (p.coeff i:ℂ) := by
    simpa only [coeff_C_mul,Arithmetic.polyC,coeff_map,Int.coe_castRingHom] using
      coefficients _ hq i
  have hu : (1:ℤ) ∈ Submodule.span ℤ (p.coeffs : Set ℤ) := by
    change (1:ℤ) ∈ p.contentIdeal
    rw [(isPrimitive_iff_contentIdeal_eq_top p).mp hp]
    exact Submodule.mem_top
  have aux (x : ℤ) (hx : x ∈ Submodule.span ℤ (p.coeffs : Set ℤ)) :
      ∃ a : ℤ, (a:ℂ) = c * x := by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,_,rfl⟩ := mem_coeffs_iff.mp hy
      exact hc i
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ h₁ h₂ =>
      obtain ⟨a,ha⟩ := h₁
      obtain ⟨b,hb⟩ := h₂
      exact ⟨a+b,by rw [Int.cast_add,ha,hb,Int.cast_add,mul_add]⟩
    | smul k x _ h₁ =>
      obtain ⟨a,ha⟩ := h₁
      exact ⟨k*a,by rw [Int.cast_mul,ha,smul_eq_mul,Int.cast_mul]; ring⟩
  simpa only [Int.cast_one,mul_one] using aux 1 hu

theorem scalar (n : ℕ) (c : ℂ)
    (h : Step65.Integral.frac (fun z => c *
      Step65.Ray.val (Arithmetic.polyC (Arithmetic.xxzPoly n)) z)) :
    ∃ a : ℤ, (a:ℂ) = c := by
  obtain ⟨_,_,hp,_,_,_⟩ := Arithmetic.paperPoly_spec n (Step37.coeffCommute_all n)
  exact primitive (Arithmetic.xxzPoly n) hp c h

#print axioms XXZ.Paper93B.Integrality.scalar
#print axioms XXZ.Paper93B.Integrality.primitive
#print axioms XXZ.Paper93B.Integrality.coefficients
end XXZ.Paper93B.Integrality
