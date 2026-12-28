import XXZ.PhaseThreeNearMatrix

/-! Step 65, limits §1. A coarse O(D n²) upper bound for the
logarithmic Mahler measure suffices for the two endpoint sums.
This proof uses the primitive divisor of the short-word determinant
and requires neither the uniform bound on individual roots nor the
sharper estimate for the leading coefficient in step 28. -/

noncomputable section
open Polynomial
namespace XXZ.Arithmetic.Near
open Step22 Step33 Step37

theorem mahler_mono {p q : ℤ[X]} (hq : q ≠ 0) (h : p ∣ q) :
    (polyC p).logMahlerMeasure ≤ (polyC q).logMahlerMeasure := by
  obtain ⟨g,rfl⟩ := h
  have hg : g ≠ 0 := right_ne_zero_of_mul hq
  have hlc : 1 ≤ ‖(polyC g).leadingCoeff‖ := by
    rw [polyC, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective), Int.coe_castRingHom, Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs (leadingCoeff_ne_zero.mpr hg)
  have hμ := Real.log_nonneg (one_le_mahlerMeasure_of_one_le_norm_leadingCoeff hlc)
  have he : polyC (p*g) = polyC p * polyC g := Polynomial.map_mul _
  have hn := polyC_ne_zero hq
  rw [he] at hn
  rw [he,logMahlerMeasure_mul_eq_add_logMahlerMeasure hn,
    logMahlerMeasure_eq_log_MahlerMeasure (p := polyC g)]
  exact le_add_of_nonneg_right hμ

theorem mahler_le_of_circle (p : ℂ[X]) {B : ℝ} (hb : 1 ≤ B)
    (hp : ∀ x : ℂ, ‖x‖ = 1 → ‖p.eval x‖ ≤ B) :
    p.logMahlerMeasure ≤ Real.log B := by
  rw [logMahlerMeasure_def]
  refine Real.circleAverage_mono_on_of_le_circle p.intervalIntegrable_mahlerMeasure ?_
  intro x hx
  by_cases h : p.eval x = 0
  · simp only [h,norm_zero,Real.log_zero]
    exact Real.log_nonneg hb
  exact Real.log_le_log (norm_pos_iff.mpr h) (hp x (by simpa [Metric.mem_sphere] using hx))

/-- A coarse height bound for the actual primitive polynomial. -/
theorem mahler_le_all (n : ℕ) (hn : 2 ≤ n) :
    (polyC (xxzPoly n)).logMahlerMeasure ≤ 62 * Real.log 2 * W n := by
  obtain ⟨l,hl,hne⟩ := exists_short_gram n hn
  refine (mahler_mono hne (xxzPoly_dvd_gram l)).trans ?_
  refine (mahler_le_of_circle _ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
    (n := 62*n^2*((2*n).choose n))) (fun _ hx => integralGram_le l hl hx)).trans_eq ?_
  rw [Real.log_pow]
  unfold W dimR
  push_cast
  ring

theorem degree_le_W (n : ℕ) (hn : 2 ≤ n) : (M n : ℝ) ≤ 8 * W n := by
  have h : (M n : ℝ) ≤ 2 * dimR n * (2 * (n:ℝ)) ^ 2 := by
    unfold dimR
    exact_mod_cast degree_upper_all n hn
  unfold W
  linarith

private theorem pos_le {x : ℝ} (hx : |x| ≤ 2) (z : ℂ) :
    pos x z ≤ Real.log 3 + Real.posLog ‖z‖ := by
  have h : ‖(x:ℂ) - z‖ ≤ 3 * max 1 ‖z‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    linarith [le_max_left (1:ℝ) ‖z‖,le_max_right (1:ℝ) ‖z‖]
  rw [pos,Real.posLog_eq_log_max_one (norm_nonneg _),
    Real.posLog_eq_log_max_one (norm_nonneg _),← Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity)
    (max_le (by linarith [le_max_left (1:ℝ) ‖z‖]) h)

theorem neg_sum_le (n : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    ((zeros n).map (neg x)).sum ≤ (polyC (xxzPoly n)).logMahlerMeasure -
      Real.log (value n x) + (M n : ℝ) * Real.log 3 := by
  have h : ((zeros n).map (pos x)).sum ≤
      ((zeros n).map (fun z => Real.log 3 + Real.posLog ‖z‖)).sum :=
    Multiset.sum_map_le_sum_map _ _ fun z _ => pos_le hx z
  rw [Multiset.sum_map_add,Multiset.map_const',Multiset.sum_replicate,nsmul_eq_mul,
    show (zeros n).card = M n from (card_roots_polyC _).trans (xxzPoly_degree n)] at h
  rw [endpoint_identity,logMahlerMeasure_eq_log_leadingCoeff_add_sum_log_roots]
  unfold zeros at *
  linarith

theorem integer_neg_sum_le_all (n : ℕ) (hn : 2 ≤ n) (e : ℤ) (he : |(e:ℝ)| ≤ 2) :
    ((zeros n).map (neg e)).sum ≤ (62 * Real.log 2 + 8 * Real.log 3) * W n := by
  have h1 : 1 ≤ value n e := by
    unfold value
    rw [eval_map,eval₂_at_intCast,Int.coe_castRingHom]
    have h := Step60.Free.eval_pos n e
    change (1:ℝ) ≤ (((xxzPoly n).eval e : ℤ):ℝ)
    exact_mod_cast (show (1:ℤ) ≤ (xxzPoly n).eval e by omega)
  refine (neg_sum_le n e he).trans ?_
  linarith [Real.log_nonneg h1,mahler_le_all n hn,
    mul_le_mul_of_nonneg_right (degree_le_W n hn) (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3))]

def endpointConstant : ℝ := 8 + 2 * (62 * Real.log 2 + 8 * Real.log 3)

theorem endpoint_sum_le_all (n : ℕ) (hn : 2 ≤ n) :
    ((zeros n).map H).sum ≤ endpointConstant * W n := by
  have h₁ := integer_neg_sum_le_all n hn 2 (by norm_num)
  have h₂ := integer_neg_sum_le_all n hn (-2) (by norm_num)
  simp only [Int.cast_neg,Int.cast_ofNat] at h₁ h₂
  unfold H endpointConstant
  rw [Multiset.sum_map_add,Multiset.sum_map_add,Multiset.map_const',
    Multiset.sum_replicate,nsmul_eq_mul,show (zeros n).card = M n from
      (card_roots_polyC _).trans (xxzPoly_degree n)]
  linarith [degree_le_W n hn]

end XXZ.Arithmetic.Near
