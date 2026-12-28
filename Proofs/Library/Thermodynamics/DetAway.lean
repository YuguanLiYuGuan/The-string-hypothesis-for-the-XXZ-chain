import XXZ.PhaseFourDetSlice

/-! Complement of the real nodes in Step 65 (5). A common
nonvanishing condition for the divided differences applies to both
the non-real parameters and the remaining interior real points. -/
noncomputable section
open Polynomial Complex Matrix Finset
open scoped Real
namespace XXZ.Step65.Det
open Step33 Step37 Arithmetic
variable {n k j : ℕ} {x : ℝ}

theorem reduce_fraction (hj : 0 < j) (hk : j < k) :
    ∃ m d : ℕ, 2 ≤ m ∧ m ≤ k ∧ d ∈ Angle.numerators m ∧ d*k = m*j := by
  let g := Nat.gcd k j
  let m := k/g
  let d := j/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left j (hj.trans hk)
  have hm : m*g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k j)
  have hd : d*g = j := Nat.div_mul_cancel (Nat.gcd_dvd_right k j)
  have hd' : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at hd
    omega
  have hdm : d < m := Nat.lt_of_mul_lt_mul_right (show d*g < m*g by rw [hd,hm];exact hk)
  refine ⟨m,d,by omega,Nat.div_le_self _ _,
    mem_filter.mpr ⟨mem_range.mpr hdm,Nat.coprime_div_gcd_div_gcd hg⟩,?_⟩
  calc d*k = d*(m*g) := by rw [hm]
       _ = m*(d*g) := by ring
       _ = m*j := by rw [hd]

theorem node_of_sin {a : ℝ} (ha : 0 < a) (hb : a < π)
    (hk : 0 < k) (hn : k ≤ n) (hs : Real.sin (k*a) = 0) :
    Node n ((2*Real.cos a:ℝ):ℂ) := by
  obtain ⟨j,hj⟩ := Real.sin_eq_zero_iff.mp hs
  have hj1 : (0:ℝ) < j := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    rw [zero_mul,hj];exact mul_pos (by exact_mod_cast hk) ha
  have hj2 : (j:ℝ) < k := by
    apply lt_of_mul_lt_mul_right _ Real.pi_pos.le
    rw [hj];exact mul_lt_mul_of_pos_left hb (by exact_mod_cast hk)
  obtain ⟨j,rfl⟩ : ∃ m : ℕ, (m:ℤ)=j :=
    ⟨j.toNat,Int.toNat_of_nonneg (show 0 ≤ j from (show 0 < j by exact_mod_cast hj1).le)⟩
  push_cast at hj hj1 hj2
  obtain ⟨m,d,hm,hk',hd,he⟩ := reduce_fraction (j:=j) (k:=k)
    (by exact_mod_cast hj1) (by exact_mod_cast hj2)
  have he' : (d:ℝ)*k = m*j := by exact_mod_cast he
  have ha' : a = d*π/m := by
    apply (eq_div_iff (by positivity : (m:ℝ) ≠ 0)).mpr
    apply mul_left_cancel₀ (by positivity : (k:ℝ) ≠ 0)
    calc (k:ℝ)*(a*m) = ((k:ℝ)*a)*m := by ring
         _ = (m*j)*π := by rw [←hj];ring
         _ = _ := by rw [←he'];ring
  exact ⟨m,mem_Icc.mpr ⟨hm,hk'.trans hn⟩,d,hd,by rw [Angle.node,ha']⟩

theorem pivots_interior (hl : -2 < x) (hr : x < 2) (h : ¬Node n x) :
    ∃ α : ℂ, (x:ℂ) = 2*cosh α ∧ Pivots n α := by
  let a := Real.arccos (x/2)
  let α := (a:ℂ)*I
  have ha : 0 < a := Real.arccos_pos.mpr (by linarith)
  have hb : a < π := Real.arccos_lt_pi.mpr (by linarith)
  have he : x = 2*Real.cos a := by
    rw [show Real.cos a = x/2 from Real.cos_arccos (by linarith) (by linarith)]
    ring
  refine ⟨α,?_,?_,?_⟩
  · conv_lhs => rw [he]
    rw [ofReal_mul,ofReal_ofNat,ofReal_cos,←cosh_mul_I]
  · rw [show sinh α = (Real.sin a : ℂ)*I by rw [ofReal_sin,←sinh_mul_I]]
    exact mul_ne_zero (ofReal_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi ha hb).ne') I_ne_zero
  intro k hk hn hz
  apply h
  rw [he]
  apply node_of_sin ha hb hk hn
  have hx : (k:ℂ)*α = ((k*a:ℝ):ℂ)*I := by simp [α,mul_assoc]
  rw [hx,sinh_mul_I,←ofReal_sin] at hz
  exact ofReal_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right I_ne_zero)

theorem factorization_of_differences (n : ℕ)
    (hi : ∀ m ∈ Icc 2 n, ∀ d ∈ Angle.numerators m, AtInterior n m d)
    (he : AtPositive n)
    (hu : ∀ α, Pivots n α → NonzeroAt n α) :
    ∃ c : ℂ, c ≠ 0 ∧ poly n = C c * Angle.corrected n := by
  apply factorization_of_branches n hi he
  · intro x hl hr hx
    obtain ⟨α,ha,hp⟩ := pivots_interior hl hr hx
    have hg : (poly n).rootMultiplicity (x:ℂ) = 0 := by
      rw [ha,hp.matches (hu α hp),←ha]
      exact rootMultiplicity_eq_zero (show ¬(polyC (xxzPoly n)).IsRoot (x:ℂ) from Near.center_ne n x)
    exact fun hz => (rootMultiplicity_pos (poly_nonzero n) |>.mpr hz).ne' hg
  intro x hx
  obtain ⟨α,ha,rfl⟩ := Pivots.nonreal hx
  have hp := Pivots.positive_re n ha
  exact hp.matches (hu α hp)

end XXZ.Step65.Det
