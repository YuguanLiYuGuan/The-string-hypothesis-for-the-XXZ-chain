import XXZ.PhaseFourGAngleFourier

/-! Step 67 §1 and Step 68 §5. Identify the trisection value with the
Dirichlet L-function of the nonprincipal character modulo three.
The integer-valued character below uses the finite definition by residues,
as for ZMod.χ₄ in Mathlib.NumberTheory.LegendreSymbol.ZModChar. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

/-- The nonprincipal character modulo three, before extension of scalars. -/
def chiThree : DirichletCharacter ℤ 3 where
  toFun a := match a with
    | 0 => 0
    | 1 => 1
    | 2 => -1
  map_one' := rfl
  map_mul' := by decide
  map_nonunit' := by decide

def complexCharacter {q : ℕ} (χ : DirichletCharacter ℤ q) : DirichletCharacter ℂ q :=
  χ.ringHomComp (Int.castRingHom ℂ)

theorem chiThree_odd : (complexCharacter chiThree).Odd := by
  rw [DirichletCharacter.Odd, complexCharacter, MulChar.ringHomComp_apply,
    show chiThree (-1) = -1 by decide]
  simp

theorem chiThree_nonprincipal : complexCharacter chiThree ≠ 1 := by
  intro h
  have ho := chiThree_odd
  rw [h] at ho
  exact DirichletCharacter.Odd.not_even _ ho DirichletCharacter.even_one

/-- Real-valued Dirichlet series at 2 for an integer-valued character. -/
def L2 {q : ℕ} (χ : DirichletCharacter ℤ q) : ℝ :=
  ∑' n : ℕ, (χ n : ℝ) / (n:ℝ)^2

theorem L2_eq_LFunction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℤ q) :
    (L2 χ : ℂ) = DirichletCharacter.LFunction (complexCharacter χ) 2 := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num), LSeries, L2, Complex.ofReal_tsum]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_two]
  simp [complexCharacter, MulChar.ringHomComp_apply]

theorem summable_L2 {q : ℕ} (χ : DirichletCharacter ℤ q) :
    Summable (fun n : ℕ => (χ n : ℝ) / (n:ℝ)^2) := by
  apply Complex.summable_ofReal.mp
  have h := DirichletCharacter.LSeriesSummable_of_one_lt_re (complexCharacter χ)
    (show 1 < (2:ℂ).re by norm_num)
  unfold LSeriesSummable at h
  refine h.congr fun n => ?_
  rw [LSeries.term_of_ne_zero' (by norm_num : (2:ℂ) ≠ 0), Complex.cpow_two]
  simp [complexCharacter, MulChar.ringHomComp_apply]

theorem sin_reduce (n q : ℕ) (hq : 0 < q) :
    sin (n * (2*π/q)) = sin ((n%q:ℕ) * (2*π/q)) := by
  have he : (n:ℝ) = (n%q:ℕ) + (q:ℝ)*(n/q:ℕ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have h : (n:ℝ)*(2*π/q) = (n%q:ℕ)*(2*π/q) + (n/q:ℕ)*(2*π) := by
    conv_lhs => rw [he]
    field_simp
  rw [h, sin_add_nat_mul_two_pi]

theorem sin_chiThree (n : ℕ) :
    sin (n * (2*π/3)) = (√3 / 2) * (chiThree n : ℝ) := by
  have h := sin_reduce n 3 (by decide)
  rw [Nat.cast_ofNat] at h
  rw [h, ← ZMod.natCast_mod n 3]
  have hm := Nat.mod_lt n (by decide : 0 < 3)
  generalize n % 3 = k at *
  interval_cases k
  · simp [show chiThree 0 = 0 by decide]
  · rw [Nat.cast_one,Nat.cast_one,show chiThree 1 = 1 by decide,
      show 2*π/3 = π-π/3 by ring,one_mul,sin_pi_sub,sin_pi_div_three]
    simp
  · rw [Nat.cast_ofNat, Nat.cast_ofNat,show chiThree 2 = -1 by decide,
      show 2*(2*π/3) = π/3 + π by ring,sin_add_pi,sin_pi_div_three]
    simp

theorem sin_chiFour (n : ℕ) :
    sin (n * (π/2)) = (ZMod.χ₄ n : ℝ) := by
  have h := sin_reduce n 4 (by decide)
  rw [Nat.cast_ofNat,show 2*π/4 = π/2 by ring] at h
  rw [h, ZMod.χ₄_nat_mod_four]
  have hm := Nat.mod_lt n (by decide : 0 < 4)
  generalize n % 4 = k at *
  interval_cases k
  · simp [show ZMod.χ₄ 0 = 0 by decide]
  · simp
  · rw [Nat.cast_ofNat, Nat.cast_ofNat, show ZMod.χ₄ 2 = 0 by decide,
      show 2*(π/2) = π by ring]
    simp
  · rw [Nat.cast_ofNat, Nat.cast_ofNat, show ZMod.χ₄ 3 = -1 by decide,
      show 3*(π/2) = π/2+π by ring,sin_add_pi]
    simp

theorem clausen_third : clausen (2*π/3) = √3 / 2 * L2 chiThree := by
  rw [clausen,L2,← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [sin_chiThree,mul_div_assoc]

theorem clausen_quarter : clausen (π/2) = L2 ZMod.χ₄ := by
  rw [clausen,L2]
  exact tsum_congr (fun n => by rw [sin_chiFour])

theorem G_third_L2 : G (1/3) = 3*√3/(8*π) * L2 chiThree := by
  rw [G_third,clausen_third]
  ring

theorem G_third_LFunction :
    (G (1/3) : ℂ) = ((3*√3/(8*π):ℝ):ℂ) * DirichletCharacter.LFunction (complexCharacter chiThree) 2 := by
  rw [G_third_L2,Complex.ofReal_mul,L2_eq_LFunction]

end XXZ.Step70.Angles
end

/-! The positive series for Step 67 and the sign of the shifted value C₃.
These calculations involve no assumption on finite-chain convergence. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step70.Angles

private def thirdResidue (i n : ℕ) : ℝ := 1 / (3*(n:ℝ)+i)^2

private theorem summable_thirdResidue (i : ℕ) : Summable (thirdResidue i) := by
  have hin : Function.Injective (fun n : ℕ => 3*n + i) := by
    intro n m h
    dsimp at h
    omega
  unfold thirdResidue
  simpa [Function.comp_def] using
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2:ℕ) by decide)).comp_injective hin

private theorem L2_three_decomp :
    L2 chiThree = (∑' n, thirdResidue 1 n) - ∑' n, thirdResidue 2 n := by
  rw [L2, Nat.sumByResidueClasses (summable_L2 _) 3,
    show (Finset.univ : Finset (ZMod 3)) = {0,1,2} by decide,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have h0 (n : ℕ) :
      (chiThree ((0:ZMod 3).val + 3*n : ℕ) : ℝ) / (((0:ZMod 3).val + 3*n : ℕ):ℝ)^2 = 0 := by
    simp [show (3:ZMod 3) = 0 by decide, show chiThree 0 = 0 by decide]
  have h1 (n : ℕ) :
      (chiThree ((1:ZMod 3).val + 3*n : ℕ) : ℝ) / (((1:ZMod 3).val + 3*n : ℕ):ℝ)^2 =
        thirdResidue 1 n := by
    rw [show (1:ZMod 3).val = 1 by decide]
    simp [thirdResidue,show (3:ZMod 3) = 0 by decide,add_comm]
  have h2 (n : ℕ) :
      (chiThree ((2:ZMod 3).val + 3*n : ℕ) : ℝ) / (((2:ZMod 3).val + 3*n : ℕ):ℝ)^2 =
        -thirdResidue 2 n := by
    simp [thirdResidue,show (2:ZMod 3).val = 2 by decide,show (3:ZMod 3) = 0 by decide,
      show chiThree 2 = -1 by decide,add_comm,neg_div]
  simp only [h0,h1,h2,tsum_zero,zero_add,tsum_neg,sub_eq_add_neg]

theorem L2_three_series :
    L2 chiThree = ∑' n : ℕ, (1/(3*(n:ℝ)+1)^2 - 1/(3*(n:ℝ)+2)^2) := by
  rw [L2_three_decomp,← (summable_thirdResidue 1).tsum_sub (summable_thirdResidue 2)]
  simp only [thirdResidue,Nat.cast_one,Nat.cast_ofNat]

theorem G_third_series :
    G (1/3) = 3*√3/(8*π) * ∑' n : ℕ, (1/(3*(n:ℝ)+1)^2 - 1/(3*(n:ℝ)+2)^2) := by
  rw [G_third_L2,L2_three_series]

theorem L2_three_bounds : 0 < L2 chiThree ∧ L2 chiThree ≤ 1 := by
  have h1 := summable_thirdResidue 1
  have h2 := summable_thirdResidue 2
  rw [L2_three_decomp]
  constructor
  · rw [sub_pos]
    have h (n : ℕ) : thirdResidue 2 n < thirdResidue 1 n := by
      simp only [thirdResidue,Nat.cast_ofNat,Nat.cast_one]
      apply one_div_lt_one_div_of_lt (by positivity)
      exact pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    exact h2.tsum_lt_tsum (fun n => (h n).le) (h 0) h1
  · have h' := (summable_nat_add_iff 1).mpr h1
    have he : (∑' n : ℕ, thirdResidue 1 (n+1)) ≤ ∑' n, thirdResidue 2 n := by
      refine h'.tsum_le_tsum ?_ h2
      intro n
      unfold thirdResidue
      push_cast
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [← h1.sum_add_tsum_nat_add 1,Finset.sum_range_one,
        show thirdResidue 1 0 = 1 by norm_num [thirdResidue]]
    linarith

theorem G_third_bounds : 0 < G (1/3) ∧ G (1/3) < log (4/3) := by
  rw [G_third_L2]
  have hs : √3 < 2 := by nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have ht : 3*√3/(8*π) < 1/4 := by
    rw [div_lt_iff₀ (by positivity)]
    linarith [pi_gt_three]
  have hl := one_sub_inv_le_log_of_pos (show (0:ℝ) < 4/3 by norm_num)
  norm_num at hl
  exact ⟨mul_pos (by positivity) L2_three_bounds.1,
    ((mul_le_of_le_one_right (by positivity) L2_three_bounds.2).trans_lt ht).trans_le hl⟩

theorem third_shift :
    G (1/3) + 2*log (sin (π/3)) = G (1/3) - log (4/3) := by
  have hh := Real.log_pow (sin (π/3)) 2
  rw [sq_sin_pi_div_three, show (3:ℝ)/4 = ((4:ℝ)/3)⁻¹ by norm_num, log_inv] at hh
  push_cast at hh
  linarith only [hh]

theorem third_shift_neg : G (1/3) + 2*log (sin (π/3)) < 0 := by
  rw [third_shift]
  exact sub_neg.mpr G_third_bounds.2

end XXZ.Step70.Angles
