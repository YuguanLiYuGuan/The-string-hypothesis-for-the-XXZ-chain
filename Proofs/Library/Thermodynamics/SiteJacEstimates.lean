import XXZ.PhaseFourSiteJacPole

/-! The two regular terms at a neighbouring pair require no
inverse power of its gap. All estimates use K on a fixed strip.
Here N is the exponent parameter of C=X^(2N), which need not
be the degree n of the residual polynomial in step 68. -/
noncomputable section
open Complex Finset Matrix
namespace XXZ.Step70.Volume.Window
open Step68.Shift
variable {n q b p a N : ℕ} {w : Window n q b p a} {l B K : ℝ}

def rowCost (N q b : ℕ) (K : ℝ) :=
  2*N*(K*K^2)+K*K^2+b*(K*K)+q*((K+K)*K)+K*K*(1+1)+1

theorem sum_price {q : ℕ} {s : Finset (Fin q)} {L : ℝ} (hL : 0 ≤ L) {f : Fin q → ℂ}
    (h : ∀ i ∈ s, ‖f i‖ ≤ L) : ‖∑ i ∈ s, f i‖ ≤ q*L := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum h).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_finset_fin_le s)) hL

theorem quotient_price {s u z : ℂ} {L : ℝ}
    (hs : ‖s‖ ≤ K) (hu : ‖u‖ ≤ 1) (hz : ‖z⁻¹‖ ≤ L) :
    ‖s*u/z‖ ≤ K*L := by
  rw [div_eq_mul_inv,norm_mul,norm_mul]
  exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) hu).trans hs) hz
    (norm_nonneg _) ((norm_nonneg _).trans hs)

namespace Strip
variable (r : w.Strip l B K)
include r

theorem moved_speed {x : ℂ} (hl : l ≤ x.re) (hb : x.re ≤ B) : ‖sinh (2*x)/2‖ ≤ K := by
  have he : (2*x).re=2*x.re := by simp
  have hh := (hyperbolic (z:=2*x) (by linarith only [he,r.low,hl])).2.1
  have hx := hh.trans (Real.exp_le_exp.mpr (show _ ≤ 2*B by linarith only [he,hb]))
  rw [norm_div,Complex.norm_ofNat]
  linarith only [hx,r.size,Real.exp_pos (2*B)]

theorem left_real (i : Fin q) (e : Bool) : (w.leftArg i e).re=(w.v i).re := by
  cases e <;> simp [leftArg,r.imag]

theorem full_real (i : Fin q) (e : Bool) : (w.fullArg i e).re=(w.v i).re := by
  cases e <;> simp [fullArg,r.imag]

theorem y_motion (i : Fin q) (e : Bool) : ‖w.ySpeed i e‖ ≤ K :=
  r.moved_speed (x:=w.leftArg i e) (by rw [r.left_real];exact r.lower i) (by rw [r.left_real];exact r.upper i)

theorem z_motion (i : Fin q) (e : Bool) : ‖w.zSpeed i e‖ ≤ K :=
  r.moved_speed (x:=w.fullArg i e) (by rw [r.full_real];exact r.lower i) (by rw [r.full_real];exact r.upper i)

theorem y_other (i : Fin q) (e : Bool) : ‖(1+y w.η (w.v i) e)⁻¹‖ ≤ K^2 := by
  let x := w.leftArg i e
  have hx : l ≤ x.re := by rw [show x.re=_ from r.left_real i e];exact r.lower i
  have hl := (hyperbolic (r.low.le.trans hx)).2.2.1
  have hh : l/2 ≤ ‖cosh x‖ := by linarith only [hx,hl,Real.add_one_le_exp x.re]
  have he : 1+y w.η (w.v i) e=cosh x^2 :=
    (eq_sub_iff_add_eq.mp (cosh_sq_sub_sinh_sq x).symm)
  rw [he,←inv_pow,norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [norm_inv]
  have h := inv_anti₀ (half_pos r.low) hh
  rw [inv_div] at h
  exact h.trans ((div_le_div_of_nonneg_right (by norm_num) r.low.le).trans r.away)

theorem regular_factor (i j : Fin q) (e : Bool) :
    ‖halfCoth (w.fullArg i e+w.v j)‖ ≤ K*K := by
  let x := w.fullArg i e+w.v j
  have he : x.re=(w.v i).re+(w.v j).re := by simp only [x,add_re,r.full_real]
  have hl : l ≤ x.re := by linarith only [he,r.lower i,r.lower j,r.low]
  have hu : x.re ≤ 2*B := by linarith only [he,r.upper i,r.upper j]
  have hc := (hyperbolic (r.low.le.trans hl)).2.2.2.trans (Real.exp_le_exp.mpr hu)
  have hs := (inverse_sinh r.low hl).trans ((div_le_div_of_nonneg_right
    (by norm_num) r.low.le).trans r.away)
  rw [halfCoth,div_eq_mul_inv,mul_inv,norm_mul,norm_mul,norm_inv,Complex.norm_ofNat]
  refine mul_le_mul ?_ ?_ (by positivity) (zero_le_one.trans r.one)
  · linarith only [hc,r.size,Real.exp_pos (2*B)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hs

theorem fixed_price (N : ℕ) {α : Fin q → ℂ} (ha : ∀ i, ‖α i‖ ≤ 1) (i : Fin q) (e : Bool)
    (ho : ∀ j, ‖(z w.η (w.v i) e-w.r j)⁻¹‖ ≤ K) :
    ‖w.fixedLog N α i e‖ ≤ 2*N*(K*K^2)+K*K^2+b*(K*K) := by
  have h := zero_le_one.trans r.one
  unfold fixedLog
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (sum_price (by positivity) ?_)
  · rw [norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left (quotient_price (r.y_motion i e) (ha i) (r.y_bound i e).2)
      (by positivity)
  · exact quotient_price (r.y_motion i e) (ha i) (r.y_other i e)
  intro j _
  exact quotient_price (r.z_motion i e) (ha i) (ho j)

theorem pair_price {α : Fin q → ℂ} (ha : ∀ i, ‖α i‖ ≤ 1) (i : Fin q) (e : Bool)
    (s : Finset (Fin q)) (hs : ∀ j ∈ s, ‖(z w.η (w.v i) e-w.root j)⁻¹‖ ≤ K) :
    ‖∑ j ∈ s, w.pairLog α i e j‖ ≤ q*((K+K)*K) := by
  have h := zero_le_one.trans r.one
  refine sum_price (by positivity) fun j hj => ?_
  rw [pairLog,div_eq_mul_inv,norm_mul]
  refine mul_le_mul ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (hs j hj)
    (norm_nonneg _) (by positivity)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ha i)).trans (r.z_motion i e)
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ha j)).trans (r.speed_bound j).1

theorem regular_price (N : ℕ) {c : Fin (2*q) → ℂ}
    (ha : ∀ i, ‖positions c i‖ ≤ 1 ∧ ‖transfers c i‖ ≤ 1)
    (i : Fin q) (e : Bool) (j : Fin q)
    (ho : ∀ k, ‖(z w.η (w.v i) e-w.r k)⁻¹‖ ≤ K)
    (hs : ∀ k ∈ (univ.erase i).erase j, ‖(z w.η (w.v i) e-w.root k)⁻¹‖ ≤ K) :
    ‖w.rowRegular N c i e j‖ ≤ rowCost N q b K := by
  have h := zero_le_one.trans r.one
  have hb := fun i => (ha i).1
  unfold rowRegular without rowCost
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add ?_ ?_)) (ha i).2
  · exact (norm_sub_le _ _).trans (add_le_add (r.fixed_price N hb i e ho)
      (r.pair_price hb i e _ hs))
  rw [norm_mul]
  exact mul_le_mul (r.regular_factor i j e)
    ((norm_add_le _ _).trans (add_le_add (hb i) (hb j))) (norm_nonneg _) (by positivity)

theorem endpoint_price (N : ℕ) {c : Fin (2*q) → ℂ}
    (ha : ∀ i, ‖positions c i‖ ≤ 1 ∧ ‖transfers c i‖ ≤ 1)
    (i : Fin q) (e : Bool)
    (ho : ∀ k, ‖(z w.η (w.v i) e-w.r k)⁻¹‖ ≤ K)
    (hs : ∀ k ∈ univ.erase i, ‖(z w.η (w.v i) e-w.root k)⁻¹‖ ≤ K) :
    ‖w.rowValue N c i e‖ ≤ rowCost N q b K := by
  have h := zero_le_one.trans r.one
  have hb := fun i => (ha i).1
  unfold rowValue rowLog rowCost
  apply (norm_sub_le _ _).trans
  refine add_le_add ?_ (ha i).2
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  exact (norm_sub_le _ _).trans (add_le_add (r.fixed_price N hb i e ho) (r.pair_price hb i e _ hs))

end Strip
end XXZ.Step70.Volume.Window
end
