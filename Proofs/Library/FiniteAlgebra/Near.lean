import XXZ.PhaseThreeBounds
import XXZ.PhaseThreeFreeProduct
import Mathlib.Analysis.Polynomial.MahlerMeasure

/-! Step 65, limits §1. The polynomial is in X = 2Δ, without division
of the roots by two. The real positivity argument extends
Step60.Free.eval_pos. The factorization uses ArithmeticResultant and
the same multiset of roots as ArithmeticValues. -/

noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Arithmetic.Near
open Step22 Step33 Step37

abbrev zeros (n : ℕ) := (polyC (xxzPoly n)).roots

def W (n : ℕ) : ℝ := dimR n * (n : ℝ)^2

def value (n : ℕ) (x : ℝ) : ℝ := ((xxzPoly n).map (Int.castRingHom ℝ)).eval x

theorem value_coe (n : ℕ) (x : ℝ) :
    (value n x : ℂ) = (polyC (xxzPoly n)).eval (x:ℂ) := by
  change Complex.ofRealHom (value n x) = _
  unfold value polyC
  rw [← eval₂_at_apply, ← eval_map, Polynomial.map_map,
    show Complex.ofRealHom.comp (Int.castRingHom ℝ) = Int.castRingHom ℂ from
      Subsingleton.elim _ _]
  rfl

theorem value_pos (n : ℕ) (x : ℝ) : 0 < value n x := by
  have hL := Step60.Free.leading_pos n
  apply zero_lt_eval_of_roots_lt_of_leadingCoeff_nonneg
  · intro y hy
    exfalso
    apply xxzPoly_noReal n y _ (by simp)
    apply (mem_roots (polyC_ne_zero (leadingCoeff_ne_zero.mp hL.ne'))).mpr
    change value n y = 0 at hy
    change (polyC (xxzPoly n)).eval (y:ℂ) = 0
    rw [← value_coe,hy,Complex.ofReal_zero]
  · rw [leadingCoeff_map_of_injective
      (show Function.Injective (Int.castRingHom ℝ) from Int.cast_injective),
      Int.coe_castRingHom]
    change (0:ℝ) ≤ ((xxzPoly n).leadingCoeff:ℝ)
    exact_mod_cast hL.le

theorem center_ne (n : ℕ) (x : ℝ) : (polyC (xxzPoly n)).eval (x:ℂ) ≠ 0 := by
  rw [← value_coe]
  exact Complex.ofReal_ne_zero.mpr (value_pos n x).ne'

theorem log_value (n : ℕ) (x : ℝ) :
    Real.log (value n x) = Real.log ‖(polyC (xxzPoly n)).leadingCoeff‖ +
      ((zeros n).map fun z => Real.log ‖(x:ℂ) - z‖).sum := by
  have hn := center_ne n x
  have e := (IsAlgClosed.splits (polyC (xxzPoly n))).eval_eq_prod_roots (x:ℂ)
  rw [e] at hn
  have h := mt Multiset.prod_eq_zero_iff.mpr (right_ne_zero_of_mul hn)
  have hv : value n x = ‖(polyC (xxzPoly n)).eval (x:ℂ)‖ := by
    rw [← value_coe,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (value_pos n x)]
  rw [hv,e,norm_mul,Real.log_mul (norm_ne_zero_iff.mpr (left_ne_zero_of_mul hn))
    (norm_ne_zero_iff.mpr (right_ne_zero_of_mul hn)), log_norm_multiset_prod h,
    Multiset.map_map]
  rfl

def neg (x : ℝ) (z : ℂ) : ℝ := Real.posLog ‖(x:ℂ) - z‖⁻¹
def pos (x : ℝ) (z : ℂ) : ℝ := Real.posLog ‖(x:ℂ) - z‖

/-- The endpoint identity also holds at every real center. -/
theorem endpoint_identity (n : ℕ) (x : ℝ) :
    ((zeros n).map (neg x)).sum =
      Real.log ‖(polyC (xxzPoly n)).leadingCoeff‖ - Real.log (value n x) +
        ((zeros n).map (pos x)).sum := by
  have e : (fun z : ℂ => Real.log ‖(x:ℂ) - z‖) = fun z => pos x z - neg x z := by
    funext z
    exact Real.posLog_sub_posLog_inv.symm
  rw [log_value, e, Multiset.sum_map_sub]
  ring

def H (z : ℂ) : ℝ := 1 + neg 2 z + neg (-2) z

theorem one_le_H (z : ℂ) : 1 ≤ H z :=
  (le_add_of_nonneg_right Real.posLog_nonneg).trans (le_add_of_nonneg_right Real.posLog_nonneg)

theorem endpoints_le (hr : RadiusBound) (n : ℕ) (hn : 2 ≤ n) (e : ℤ)
    (he : |(e : ℝ)| ≤ 2) :
    ((zeros n).map (neg e)).sum ≤ Real.log ‖(polyC (xxzPoly n)).leadingCoeff‖ +
      (M n : ℝ) * Real.posLog (2 + 2 * coarseRadius) := by
  have h1 : 1 ≤ value n e := by
    unfold value
    rw [eval_map,eval₂_at_intCast,Int.coe_castRingHom]
    have h := Step60.Free.eval_pos n e
    change (1:ℝ) ≤ (((xxzPoly n).eval e : ℤ):ℝ)
    exact_mod_cast (show (1:ℤ) ≤ (xxzPoly n).eval e by omega)
  rw [endpoint_identity]
  refine add_le_add (sub_le_self _ (Real.log_nonneg h1)) ?_
  have hc : (zeros n).card = M n :=
    (card_roots_polyC _).trans (xxzPoly_degree n)
  rw [← hc, ← nsmul_eq_mul, ← Multiset.sum_replicate, ← Multiset.map_const']
  refine Multiset.sum_map_le_sum_map _ _ fun z hz => ?_
  have hb := hr n hn z hz
  rw [norm_div,Complex.norm_ofNat] at hb
  apply Real.monotoneOn_posLog
  · exact (neg_nonpos.mpr zero_le_one).trans (norm_nonneg _)
  · change (-1:ℝ) ≤ 2 + 2 * coarseRadius
    unfold coarseRadius
    norm_num
  refine (norm_sub_le _ _).trans (add_le_add ?_ (by linarith : ‖z‖ ≤ 2 * coarseRadius))
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact he

/-- Step 65, limits §1, the estimate on the sum of the H_i.
The degree estimate and full rank are unconditional here. -/
theorem endpoint_sum_le (hr : RadiusBound) (hl : LeadingBound) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ((zeros n).map H).sum ≤ C * W n := by
  let c := Real.posLog (2 + 2 * coarseRadius)
  have hc : 0 ≤ c := Real.posLog_nonneg
  have ht : Tendsto (fun n => rate (xxzPoly n)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 2).mp (JointBounds.of_radius_leading hr hl).rate_tendsto
  refine ⟨(3 + 2 * c) * 8, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one),eventually_ge_atTop 2] with n hL hn
  have hd : 0 < ((xxzPoly n).natDegree : ℝ) := by exact_mod_cast xxzPoly_pos hn
  have hA : Real.log ‖(polyC (xxzPoly n)).leadingCoeff‖ ≤ (M n : ℝ) := by
    have h := (div_lt_iff₀ hd).mp hL
    rw [one_mul,xxzPoly_degree] at h
    exact h.le
  have h₁ := endpoints_le hr n hn 2 (by norm_num)
  have h₂ := endpoints_le hr n hn (-2) (by norm_num)
  simp only [Int.cast_neg,Int.cast_ofNat] at h₁ h₂
  have hd' : (M n : ℝ) ≤ 8 * W n := by
    have h : (M n : ℝ) ≤ 2 * dimR n * (2 * (n:ℝ)) ^ 2 := by
      unfold dimR
      exact_mod_cast degree_upper_all n hn
    unfold W
    linarith
  unfold H
  rw [Multiset.sum_map_add,Multiset.sum_map_add,Multiset.map_const',
    Multiset.sum_replicate,nsmul_eq_mul,show (zeros n).card = M n from
      (card_roots_polyC _).trans (xxzPoly_degree n)]
  refine le_trans (b := (3 + 2 * c) * (M n : ℝ)) ?_ ?_
  · unfold c
    linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hd' (by positivity)

end XXZ.Arithmetic.Near
