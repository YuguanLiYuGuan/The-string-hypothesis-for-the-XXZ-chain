import XXZ.PhaseThreeParameterDet

/-! Fixed-angle estimate before summing over conjugates. The scalar
multiplying P and its leading coefficient are paid for only once. -/
noncomputable section
open Matrix Polynomial Finset Filter
open scoped Topology
namespace XXZ.Step61.Fixed.Uniform
open Step22 Step33 Step34 Step36 Step37 Arithmetic
variable {n : ℕ}

open Real

def logRatio (P : ℤ[X]) (x : ℂ) :=
  Real.log ‖(polyC P).eval x / (polyC P).leadingCoeff‖

theorem lead_eq {a : OrderBasis n} {r : ℚ}
    (he : orderGram a = C r * (xxzPoly n).map (Int.castRingHom ℚ)) :
    |((orderGram a).leadingCoeff : ℝ)| = |(r:ℝ)| * ‖(polyC (xxzPoly n)).leadingCoeff‖ := by
  rw [he, Polynomial.leadingCoeff_mul, leadingCoeff_C,
    leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℚ)
      from Int.cast_injective), Int.coe_castRingHom, Rat.cast_mul, Rat.cast_intCast, abs_mul,
    polyC, leadingCoeff_map_of_injective (show Function.Injective (Int.castRingHom ℂ)
      from Int.cast_injective),Int.coe_castRingHom,Complex.norm_intCast]

theorem gram_scaled {a : OrderBasis n} (x : ℝ) :
    |traceGram (fun j => orderAt x (a j))| =
      |((orderGram a).leadingCoeff : ℝ)| *
        ‖(polyC (xxzPoly n)).eval (x:ℂ) / (polyC (xxzPoly n)).leadingCoeff‖ := by
  obtain ⟨r,_,he⟩ := orderGram_multiple a
  obtain ⟨_,_,_,hl,_,_⟩ := paperPoly_spec n (coeffCommute_all n)
  have hp : xxzPoly n ≠ 0 := leadingCoeff_ne_zero.mp hl.ne'
  have hn := leadingCoeff_ne_zero.mpr (polyC_ne_zero hp)
  rw [gram he,lead_eq he,norm_div,mul_assoc,mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hn)]

theorem Choice.estimate {a : OrderBasis n} {y : ℝ} (c : Choice a y)
    (hn : 2 ≤ n) (x : ℝ) (hm : Minor a c.f c.z x ≠ 0) :
    gain x * dimR n * n^2 - 2*γ * n^2 * (c.Gᶜ.card:ℝ) - (2250000*γ+12)*n*dimR n -
      log |((orderGram a).leadingCoeff : ℝ)| + 2*log |Minor a c.f c.z x| ≤
      logRatio (xxzPoly n) x := by
  obtain ⟨r,hr,eq⟩ := orderGram_multiple a
  obtain ⟨U,β,E,hU,hA,hE,_⟩ := orderAt_frame (by omega) x a (gram_ne hr eq x)
  obtain ⟨H,hc,h₁⟩ := c.select_high hn x U E hU hE
  have hd := bound_det U hU c.f c.z c.small c.G H h₁
  have hsq : |Minor a c.f c.z x|^2 = |(observation U c.f c.z).det|^2 *
      (|((orderGram a).leadingCoeff:ℝ)| *
        ‖(polyC (xxzPoly n)).eval (x:ℂ) / (polyC (xxzPoly n)).leadingCoeff‖) := by
    rw [coordinate x U β hA,abs_mul,mul_pow,←gram_scaled (a:=a),deg_traceGram_frame _ U β hU hA,
      abs_pow]
  have hh := (sq_pos_of_ne_zero (abs_ne_zero.mpr hm))
  rw [hsq] at hh
  have hmul := pos_of_mul_pos_right hh (by positivity)
  have hp := pos_of_mul_pos_left hmul (by positivity)
  have hv := pos_of_mul_pos_right hmul (by positivity)
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hd 2) hmul.le
  rw [←hsq] at le
  have hlog := Real.log_le_log (sq_pos_of_ne_zero (abs_ne_zero.mpr hm)) le
  rw [log_pow,log_mul (by positivity) hmul.ne',log_pow,log_exp, log_mul hp.ne' hv.ne',
    Nat.cast_ofNat] at hlog
  unfold logRatio
  linarith only [hc,hlog]

end XXZ.Step61.Fixed.Uniform

