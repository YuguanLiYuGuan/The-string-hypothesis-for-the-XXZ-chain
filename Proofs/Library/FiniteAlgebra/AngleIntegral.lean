import XXZ.PhaseThreeAngleFactor
import XXZ.ArithmeticSpecial

/-! Reduced factors used in Steps 63 and 65. The argument uses the
roots of the integral rescaling of the Chebyshev polynomial of the
second kind, already proved in ArithmeticAngles, and monic division. -/
noncomputable section
open Polynomial Finset
open scoped Classical Real
namespace XXZ.Step65.Angle
open Arithmetic

def dens (s : ℕ) := s.divisors.erase 1

theorem mem {s j : ℕ} (hj : j ∈ dens s) : 2 ≤ j ∧ j ∣ s ∧ 0 < s := by
  obtain ⟨hn,h⟩ := mem_erase.mp hj
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp h
  have h := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hp)
  exact ⟨by omega,hd,Nat.pos_of_ne_zero hp⟩

theorem divisor_degree {s : ℕ} (hs : 0<s) :
    (∏ j ∈ dens s, psi j).natDegree = s-1 := by
  rw [natDegree_prod _ _ (fun j _ => (monic j).ne_zero)]
  simp_rw [degree]
  have h1 : 1 ∈ s.divisors := Nat.mem_divisors.mpr ⟨one_dvd _,hs.ne'⟩
  have h := sum_erase_add _ Nat.totient h1
  rw [Nat.totient_one,Nat.sum_totient] at h
  unfold dens
  omega

theorem divisor_factor {s : ℕ} (hs : 0<s) :
    (∏ j ∈ dens s, psi j) = polyC (angleQ s) := by
  have hp := monic_prod_of_monic (dens s) psi (fun j _ => monic j)
  have hq : (polyC (angleQ s)).Monic := (angleQ_monic hs).map _
  apply eq_of_dvd_of_natDegree_le_of_leadingCoeff _
    (by rw [divisor_degree hs,natDegree_polyC,angleQ_natDegree hs])
    (hp.leadingCoeff.trans hq.leadingCoeff.symm)
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hp.ne_zero
  apply Multiset.le_iff_count.mpr
  intro z
  rw [count_roots,count_roots]
  by_cases h : IsRoot (∏ j ∈ dens s, psi j) z
  · unfold IsRoot at h
    rw [eval_prod,prod_eq_zero_iff] at h
    obtain ⟨j,hj,he⟩ := h
    have H := mem hj
    rw [psi,eval_prod,prod_eq_zero_iff] at he
    obtain ⟨r,hr,he⟩ := he
    rw [eval_sub,eval_X,eval_C,sub_eq_zero] at he
    subst z
    rw [prod_order _ _ monic]
    rw [sum_eq_single_of_mem j hj (fun t ht htj => by
      rw [order_at H.1 hr (mem ht).1,ite_eq_right (Ne.symm htj)])]
    rw [order_at H.1 hr H.1,ite_eq_left rfl]
    obtain ⟨h1,h2,-⟩ := valid H.1 hr
    obtain ⟨l,hl⟩ := H.2.1
    have h3 : 0<l := Nat.pos_of_mul_pos_left (hl ▸ hs : 0<j*l)
    have hn : (node j r : ℂ) = 2 * (Real.cos ((r*l:ℕ) * π / s) : ℂ) := by
      have e : ((r*l:ℕ):ℝ) * π / s = r * π / j := by
        rw [hl,Nat.cast_mul,Nat.cast_mul]
        field_simp
      rw [e,node,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [hn,angleQ_rootMultiplicity (Nat.mul_pos h1 h3) (hl.symm ▸
      Nat.mul_lt_mul_of_pos_right h2 h3)]
  · rw [rootMultiplicity_eq_zero h];exact Nat.zero_le _

theorem integral {s : ℕ} (hs : 2 ≤ s) :
    ∃ p : ℤ[X], p.Monic ∧ polyC p = psi s := by
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hs' : 0<s := by omega
    have hn : ∀ j ∈ (dens s).erase s, ∃ p : ℤ[X], p.Monic ∧ polyC p = psi j := by
      intro j hj
      obtain ⟨hj,h⟩ := mem_erase.mp hj
      exact ih j (lt_of_le_of_ne (Nat.le_of_dvd hs' (mem h).2.1) hj) (mem h).1
    choose! a ha he using hn
    let b := ∏ j ∈ (dens s).erase s, a j
    have hb : b.Monic := monic_prod_of_monic _ _ ha
    have eq : polyC b * psi s = polyC (angleQ s) := by
      have mems : s ∈ dens s := mem_erase.mpr ⟨by omega,Nat.mem_divisors.mpr ⟨dvd_refl _,hs'.ne'⟩⟩
      have eb : polyC b = ∏ j ∈ (dens s).erase s, psi j := by
        rw [polyC, show b = ∏ j ∈ (dens s).erase s, a j from rfl,Polynomial.map_prod]
        exact prod_congr rfl he
      rw [eb,prod_erase_mul _ _ mems,divisor_factor hs']
    have eq' : polyC (angleQ s /ₘ b) = psi s := by
      rw [polyC,map_divByMonic _ hb]
      change polyC (angleQ s) /ₘ polyC b = _
      rw [←eq]
      exact mul_divByMonic_cancel_left _ (show (polyC b).Monic from hb.map _)
    exact ⟨_,Polynomial.monic_of_injective (Int.cast_injective (α:=ℂ))
      (show (polyC _).Monic from eq'.symm ▸ monic s), eq'⟩

end XXZ.Step65.Angle

