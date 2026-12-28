import XXZ.PhaseThreeGrid

/-! A single row in the separation argument of manuscript/anchor_signs.
The extra factor 1 + X is cancelled before using the degree bound.
This also covers a repeated occupied negative endpoint. -/

noncomputable section
open Polynomial
namespace XXZ.Step61.Fixed.Anchor

variable {d : ℕ} {ε : Bool} {O : Multiset ℂ} {B R S : ℂ[X]}

theorem occ_eval (O : Multiset ℂ) (z : ℂ) : (occ O).eval z = 0 ↔ z ∈ O := by
  change (occ O).IsRoot z ↔ _
  rw [← mem_roots (occ_monic O).ne_zero,occ_roots]

theorem Row.coprime (h : Row d ε O B) : IsCoprime (occ O) B := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro z
  by_cases hz : z ∈ O
  · right
    simpa using h.nonzero _ hz
  · left
    simpa using mt (occ_eval O z).mp hz

private theorem tangent_cancel (h : Row d ε O B) (hs : ε = true → -1 ∈ O → S.eval (-1) = 0)
    (hdiv : (occ O)^2 ∣ (if ε then 1+X else 1) * (X^d*S-R)) :
    occ O ∣ S-R ∧ (S = R → occ O ∣ R) := by
  let U : ℂ[X] := if ε then 1+X else 1
  obtain ⟨Q,hQ⟩ := hdiv
  let P := occ O * Q + B*S
  have hf : (1-X^d)*U = occ O * B := h.factor
  have he : U * (S-R) = occ O * P := by
    unfold P
    change U * (X^d*S-R) = _ at hQ
    linear_combination hQ + S*hf
  have hu : U ∣ P := by
    by_cases ht : ε = true
    · have hp : P.eval (-1) = 0 := by
        by_cases ho : (-1:ℂ) ∈ O
        · simp only [P,eval_add,eval_mul,(occ_eval O _).mpr ho,hs ht ho,
            zero_mul,mul_zero,add_zero]
        · have hx := congrArg (eval (-1)) he
          rw [eval_mul,show U.eval (-1) = 0 by simp [U,ht],zero_mul,eval_mul] at hx
          exact (mul_eq_zero.mp hx.symm).resolve_left (mt (occ_eval O _).mp ho)
      rw [show U = X-C (-1) by simp [U,ht,add_comm]]
      exact dvd_iff_isRoot.mpr hp
    · simp [U,ht]
  constructor
  · obtain ⟨V,hV⟩ := hu
    have hn : U ≠ 0 := right_ne_zero_of_mul (show (1-X^d)*U ≠ 0 from h.G_ne)
    refine ⟨V,mul_left_cancel₀ hn ?_⟩
    rw [he,hV,mul_left_comm]
  · intro hsr
    have hp : P = 0 := by
      rw [hsr,sub_self,mul_zero] at he
      exact (mul_eq_zero.mp he.symm).resolve_left (occ_monic O).ne_zero
    apply h.coprime.dvd_of_dvd_mul_left
    have h₁ : occ O ∣ occ O * Q + B*S := by
      change occ O ∣ P
      rw [hp]
      exact dvd_zero _
    rw [← hsr]
    exact (dvd_add_right (dvd_mul_right _ _)).mp h₁

theorem Row.tangent (h : Row d ε O B) (hr : R.natDegree ≤ O.card) (hs : S.natDegree ≤ O.card)
    (hi : ∀ z : ℂ, z ≠ 0 → S.eval z = z^O.card * R.eval z⁻¹)
    (he : ε = true → -1 ∈ O → R.eval (-1) = 0)
    (hdiv : (occ O)^2 ∣ (if ε then 1+X else 1) * (X^d*S-R)) :
    ∃ r : ℂ, R = C r * occ O := by
  have hε : ε = true → -1 ∈ O → S.eval (-1) = 0 := by
    intro h₁ h₂
    rw [hi (-1) (by norm_num)]
    simp [he h₁ h₂]
  obtain ⟨hd,hR⟩ := tangent_cancel h hε hdiv
  have hD : (occ O).natDegree = O.card := natDegree_multiset_prod_X_sub_C_eq_card _
  have ht : (S-R).natDegree ≤ (occ O).natDegree := by
    rw [hD]
    exact (natDegree_sub_le ..).trans (max_le hs hr)
  have eq := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (occ_monic O) hd ht
  have ht₁ : (S-R).eval 1 = 0 := by simp [hi 1 one_ne_zero]
  rw [eq,eval_mul,eval_C] at ht₁
  have hz := (mul_eq_zero.mp ht₁).resolve_right (mt (occ_eval O 1).mp h.one)
  rw [hz,map_zero,zero_mul] at eq
  exact ⟨_,eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (occ_monic O) (hR (sub_eq_zero.mp eq)) (hr.trans_eq hD.symm)⟩

theorem tangent_or_empty (h : 0 < O.card → Row d ε O B)
    (hr : R.natDegree ≤ O.card) (hs : S.natDegree ≤ O.card)
    (hi : ∀ z : ℂ, z ≠ 0 → S.eval z = z^O.card * R.eval z⁻¹)
    (he : ε = true → -1 ∈ O → R.eval (-1) = 0)
    (hdiv : (occ O)^2 ∣ (if ε then 1+X else 1) * (X^d*S-R)) :
    ∃ r : ℂ, R = C r * occ O := by
  rcases eq_or_lt_of_le (Nat.zero_le O.card) with ho | hp
  · rw [Multiset.card_eq_zero.mp ho.symm] at hr ⊢
    exact ⟨_,eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (occ_monic 0)
      (by simp [occ]) (by simpa [occ] using hr)⟩
  · exact (h hp).tangent hr hs hi he hdiv

open Filter

/-- A Laurent-polynomial difference quotient has no pole at any
occupied point. The possible powers of X do not affect divisibility
since the occupation polynomial is nonzero at the origin. -/
theorem tangent_dvd {leading : ℂ → ℂ} (hO : (occ O).eval 0 ≠ 0)
    (hp : ∃ (P : ℂ[X]) (r : ℕ), ∀ᶠ z in cofinite, P.eval z = z^r * leading z)
    (k : ℤ) (hf : ∀ᶠ z in cofinite, leading z = z^k * (if ε then 1+z else 1) *
      (z^d*S.eval z-R.eval z) / (occ O).eval z ^ 2) :
    (occ O)^2 ∣ (if ε then 1+X else 1) * (X^d*S-R) := by
  obtain ⟨P,r,hP⟩ := hp
  let g := (r:ℤ)+k
  have hv : IsCoprime ((occ O)^2) (X^g.toNat) := by
    apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
    intro z
    by_cases hz : z = 0
    · left
      simpa [hz] using pow_ne_zero 2 hO
    · right
      simpa using pow_ne_zero g.toNat hz
  apply hv.dvd_of_dvd_mul_left
  refine ⟨X^(-g).toNat * P,?_⟩
  apply Polynomial.eq_of_infinite_eval_eq
  apply frequently_cofinite_iff_infinite.mp
  apply Eventually.frequently
  filter_upwards [hP,hf,eventually_cofinite_ne (0:ℂ),
    eventually_eval_ne_zero_cofinite (occ_monic O).ne_zero] with z hz hh h0 hn
  have he : z^g.toNat = z^(-g).toNat * z^r * z^k := by
    rw [← zpow_natCast z g.toNat,← zpow_natCast z (-g).toNat,← zpow_natCast z r,
      ← zpow_add₀ h0,← zpow_add₀ h0]
    congr 1
    dsimp [g]
    omega
  have hu : (if ε then 1+X else (1:ℂ[X])).eval z = (if ε then 1+z else 1) := by
    split <;> simp
  simp only [eval_mul,eval_pow,eval_X,eval_sub,hu,hz,hh,he]
  field_simp

end XXZ.Step61.Fixed.Anchor
