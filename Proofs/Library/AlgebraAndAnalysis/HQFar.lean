import XXZ.Paper93BHQBranches
import XXZ.PhaseFourDetFixedPrice
import XXZ.PhaseFourDetOrbitSize

/-! A monic polynomial with bounded roots gives a quotient with positive
real part outside a disk. This will prevent cancellation in the orbit sum. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Paper93B.HQ
open Step37 FcWronskian Step60.Fusion Step65.Orbits.Annulus

private theorem product_close {y : ℂ} {a : ℝ} (hy : y ≠ 0) (ha : 0 ≤ a)
    (t : Multiset ℂ) (ht : ∀ r ∈ t, ‖r/y‖ ≤ a) (hb : 4*(t.card:ℝ)*a ≤ 1) :
    ‖(t.map (y-·)).prod/y^t.card - 1‖ ≤ 2*(t.card:ℝ)*a := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons r t ih =>
    rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one] at hb
    have he := ih (fun w hw => ht w (Multiset.mem_cons_of_mem hw)) (by linarith)
    let z := (t.map (y-·)).prod/y^t.card
    change ‖z-1‖ ≤ _ at he
    have hz : ‖z‖ ≤ 2 := by
      have h := norm_sub_norm_le z 1
      rw [norm_one] at h
      linarith
    have h' := mul_le_mul (ht r (by simp)) hz (norm_nonneg z) ha
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.card_cons,Nat.cast_add,
      Nat.cast_one,pow_succ,show (y-r)*(t.map (y-·)).prod/(y^t.card*y)-1 =
        (z-1)-(r/y)*z by unfold z; field_simp; ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    linarith

theorem outside {P : ℂ[X]} {y : ℂ} {K : ℝ} (hp : P.Monic) (hk : 1 ≤ K)
    (hr : ∀ r, P.IsRoot r → ‖r‖ ≤ K) (hy : 4*(P.natDegree:ℝ)*K < ‖y‖) :
    P.eval y ≠ 0 ∧ 0 < (y^P.natDegree / P.eval y).re := by
  have hy' : 0 < ‖y‖ := lt_of_le_of_lt (by positivity) hy
  have hb : 4*(P.natDegree:ℝ)*(K/‖y‖) < 1 := by
    rw [←mul_div_assoc,div_lt_iff₀ hy',one_mul]
    exact hy
  have hs := IsAlgClosed.splits P
  have he : ‖P.eval y/y^P.natDegree - 1‖ ≤ 2*(P.natDegree:ℝ)*(K/‖y‖) := by
    rw [hs.eval_eq_prod_roots_of_monic hp,hs.natDegree_eq_card_roots]
    refine product_close (norm_pos_iff.mp hy') (by positivity) _ ?_ ?_
    · intro r h
      rw [norm_div]
      exact div_le_div_of_nonneg_right (hr r ((mem_roots hp.ne_zero).mp h)) hy'.le
    · rw [←hs.natDegree_eq_card_roots]
      exact hb.le
  have hh : 0 < (P.eval y/y^P.natDegree).re := by
    have h := (abs_le.mp (abs_re_le_norm (P.eval y/y^P.natDegree-1))).1
    rw [sub_re,one_re] at h
    linarith
  have hn : P.eval y/y^P.natDegree ≠ 0 := by
    intro e
    simp [e] at hh
  refine ⟨fun e => hn (by rw [e,zero_div]),?_⟩
  rw [←inv_div,inv_re]
  exact div_pos hh (Complex.normSq_pos.mpr hn)

def headPoly (m : ℕ) : ℂ[X] :=
  (X + C 1) * (C (m:ℂ)⁻¹ * derivative (orbitZ m))

def headRadius (m : ℕ) : ℝ :=
  1 + ∑ r ∈ (headPoly m).roots.toFinset, ‖r‖

variable {m d k n : ℕ} {R : ℂ[X]}

theorem head_degree (hm : 0 < m) :
    (headPoly m).Monic ∧ (headPoly m).natDegree = m := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  obtain ⟨hZ,hZ'⟩ := orbitZ_monic hm
  have hd : (C (m:ℂ)⁻¹ * derivative (orbitZ m)).Monic := by
    apply monic_C_mul_of_mul_leadingCoeff_eq_one
    rw [leadingCoeff_derivative,hZ.leadingCoeff,hZ',one_mul,inv_mul_cancel₀ hn]
  refine ⟨(monic_X_add_C _).mul hd,?_⟩
  rw [headPoly,natDegree_mul (monic_X_add_C _).ne_zero hd.ne_zero,natDegree_X_add_C,
    natDegree_C_mul (inv_ne_zero hn),natDegree_derivative,hZ']
  omega

theorem head_one (m : ℕ) : 1 ≤ headRadius m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)

/-- The factor with exponent 2k−1 is constant along each orbit. -/
def denominator (m d k : ℕ) (R : ℂ[X]) : ℂ[X] :=
  Step61.Limit.prodForm (cosh (angle d m)) R.natDegree R * headPoly m *
    (orbitLambda m 0)^(2*k-1)

theorem denominator_degree (hm : 0 < m) (hk : 0 < k)
    (hr : R.Monic) (hdeg : R.natDegree + k*m = n) (d : ℕ) :
    (denominator m d k R).Monic ∧ (denominator m d k R).natDegree = 2*n := by
  obtain ⟨hp,hp'⟩ := Step61.Limit.prod_degree (angle d m) hr rfl
  obtain ⟨hd,hd'⟩ := head_degree hm
  have hl := disc hm 0
  refine ⟨(hp.mul hd).mul (hl.monic.pow _),?_⟩
  rw [denominator,natDegree_mul (hp.mul hd).ne_zero (hl.monic.pow _).ne_zero,
    natDegree_mul hp.ne_zero hd.ne_zero,natDegree_pow,hp',hd',hl.degree,←hdeg]
  have e : (2*k-1)*m + m = 2*k*m := by
    rw [←Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ 2*k by omega)]
  rw [mul_assoc] at e
  omega

theorem denominator_roots (hm : 0 < m) {B : ℝ} (hb : 0 ≤ B)
    (hr : ∀ r, R.IsRoot r → ‖r‖ ≤ B) {y : ℂ}
    (hy : (denominator m d k R).IsRoot y) :
    ‖y‖ ≤ headRadius m + (2+4*B) := by
  have hh := head_one m
  rw [IsRoot,denominator,eval_mul,eval_mul,eval_pow] at hy
  rcases mul_eq_zero.mp hy with h|h
  · rcases mul_eq_zero.mp h with h|h
    · have ht := Step65.Orbits.Rational.prod_root (angle_re d m) hr (y:=y) h
      linarith
    · have hmem : y ∈ (headPoly m).roots.toFinset :=
        Multiset.mem_toFinset.mpr ((mem_roots (head_degree hm).1.ne_zero).mpr h)
      have ht := Finset.single_le_sum (f:=fun r : ℂ => ‖r‖)
        (fun _ _ => norm_nonneg _) hmem
      unfold headRadius
      linarith
  · have ht := (disc hm 0).roots y (eq_zero_of_pow_eq_zero h)
    linarith

end XXZ.Paper93B.HQ
