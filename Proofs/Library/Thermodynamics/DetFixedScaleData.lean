import XXZ.PhaseFourDetFixedChosen

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

/-! The regularity and separation assumptions in §3. The auxiliary
scale K is polynomial in n, the coefficient bound is K^n. -/
structure Data (w : Window M q b p a) (n : ℕ) (l L K : ℝ) : Prop where
  strip : w.Strip l L K
  lower_two : l ≤ 2
  large : 1 ≤ n
  dims : M ≤ n
  card : 2*n ≤ K
  angle_ne : Complex.sinh w.η ≠ 0
  degree : w.T.degree < M
  coeff : ∀ i, ‖w.T.coeff i‖ ≤ K^n
  small : ∀ i, 1+‖w.r i‖ ≤ K
  selected : ∀ i j, i≠j → K⁻¹ ≤ ‖w.root i-w.root j‖
  outside : ∀ i j, K⁻¹ ≤ ‖w.root i-w.r j‖
  far : ∀ i e j, K⁻¹ ≤ ‖z w.η (w.v i) e-w.r j‖
  pair : ∀ t, ∃ i j, i ≠ j ∧ w.γ t = 2*(w.v i+w.η-w.v j)
  adjacent : ∀ t, ‖w.γ t‖ ≤ 1
  equation : Equations w n

namespace Data
variable (r : Data w n l L K)
include r

theorem height : Real.exp (omittedSum w.r) ≤ K^n := by
  have hh : b ≤ n := by have := w.count;have := r.dims;omega
  have h := r.strip.one
  apply (Real.exp_le_exp.mpr (height_small (u:=w.r) h (fun i => by linarith only [r.small i]))).trans
  rw [Real.exp_nat_mul,Real.exp_log (zero_lt_one.trans_le h)]
  exact pow_le_pow_right₀ h hh
theorem base_power : K ≤ K^n := le_self_pow₀ r.strip.one (Nat.ne_of_gt r.large)

theorem size_one : 1 ≤ K^n := r.strip.one.trans r.base_power

theorem base_price : K ≤ (K^n)^5 :=
  r.base_power.trans (le_self_pow₀ r.size_one (by decide))

theorem square_price : K^2 ≤ (K^n)^5 :=
  (pow_le_pow_left₀ (zero_le_one.trans r.strip.one) r.base_power _).trans
    (pow_le_pow_right₀ r.size_one (by decide))

theorem root_size (i : Fin q) : ‖w.root i‖ ≤ K := by
  linarith only [r.strip.root_bound i,r.strip.size,Real.exp_pos (2*L)]

theorem y_size (i : Fin q) (e : Bool) : 1+‖y w.η (w.v i) e‖ ≤ K := by
  linarith only [(r.strip.y_bound i e).1,r.strip.size,Real.exp_pos (2*L)]

theorem eval_estimates (i : Fin q) :
    ‖w.t i‖ ≤ (K^n)^5 ∧ ‖motion w.speed w.t' i‖ ≤ (K^n)^5 := by
  have hn : (n:ℝ) ≤ K^n := by linarith only [r.base_power,r.card]
  obtain ⟨ht,ht'⟩ := transfer_eval (r.degree.trans_le (WithBot.coe_le_coe.mpr r.dims)) r.strip.one (r.root_size i) hn r.coeff
  refine ⟨ht.trans (pow_le_pow_right₀ r.size_one (by decide)),?_⟩
  rw [motion,norm_mul,norm_neg]
  have h₀ := zero_le_one.trans r.size_one
  exact (mul_le_mul ht' ((r.strip.speed_bound i).1.trans r.base_power)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem c_bound (m : ℕ) (hm : m ≤ n) (j : Fin (2*q)) :
    ‖c w m j‖ ≤ (K^n)^5 ∧ ‖(c w m j)⁻¹‖ ≤ (K^n)^5 := by
  have hu : ‖w.yvals j‖ ≤ K := by
    have h : 1+‖w.yvals j‖ ≤ K := r.y_size (w.enum j).1 (w.enum j).2
    linarith
  have hv : ‖(w.yvals j)⁻¹‖ ≤ K^2 := (r.strip.y_bound (w.enum j).1 (w.enum j).2).2
  rw [c,eval_pow,eval_X,norm_pow,←inv_pow,norm_pow]
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) hu _).trans
    apply (pow_le_pow_right₀ r.strip.one (Nat.mul_le_mul_left 2 hm)).trans
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_right₀ r.size_one (by decide)
  apply (pow_le_pow_left₀ (norm_nonneg _) hv _).trans
  apply (pow_le_pow_right₀ (one_le_pow₀ r.strip.one) (Nat.mul_le_mul_left 2 hm)).trans
  rw [←pow_mul,show 2*(2*n)=n*4 by omega,pow_mul]
  exact pow_le_pow_right₀ r.size_one (by decide)

theorem injective : Function.Injective w.root := by
  intro i j he
  exact of_not_not fun h => (reciprocal_distance r.strip.one (r.selected i j h)).1 he

theorem center_ne : center w.η w.v ≠ 0 := by
  apply center_nonzero
  intro i h
  have hh (e : Bool) : y w.η (w.v i) e ≠ 0 := by
    let u := w.v i + if e then w.η/2 else -(w.η/2)
    have he : u.re=(w.v i).re := by cases e <;> simp [u,r.strip.imag]
    have hn : l ≤ u.re := by rw [he];exact r.strip.lower i
    have hm : u.re ≤ 2*L := by rw [he];linarith only [r.strip.upper i,r.strip.high]
    exact pow_ne_zero 2 (Window.strip r.strip.low r.strip.high hn hm).1.1
  have he := mul_ne_zero (hh true) (hh false)
  rw [y_product,h,sub_self] at he
  exact he (by norm_num)

theorem separation : w.Separation K ((K^n)^5) := by
  have h := r.strip
  refine ⟨h.one,r.base_price,(pow_le_pow_right₀ h.one r.dims).trans (le_self_pow₀ r.size_one (by decide)),
    (show 2*M ≤ K by linarith [r.card,show (M:ℝ) ≤ n by exact_mod_cast r.dims]).trans r.base_price,
    r.root_size,r.y_size,?_,h.distance_bound,h.sum_bound,r.pair,
    r.height.trans (le_self_pow₀ r.size_one (by decide)),?_,?_,?_,?_,
    r.c_bound M r.dims,fun i => (r.eval_estimates i).1,fun i => (r.eval_estimates i).2⟩
  · intro i e
    linarith only [h.z_bound i e,r.strip.size,Real.exp_pos (2*L)]
  · exact fun i j hij => (reciprocal_distance h.one (r.selected i j hij)).2
  · exact fun i j => reciprocal_distance h.one (r.outside i j)
  · exact fun i => (h.speed_bound i).2.trans r.base_price
  · exact fun i => (h.gap_bound i).trans r.square_price


theorem gap_ne : gap w.η w.v ≠ 0 :=
  (w.strip_bound r.strip.low r.strip.high r.strip.imag r.angle_ne
    r.strip.lower r.strip.upper).2.2.1

theorem y_injective : Function.Injective w.yvals :=
  shifted_injective w.enum r.injective r.gap_ne
    (necessary w.v w.Q₀ r.center_ne r.equation).2.2.2

theorem huge : 2 ≤ K := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast r.large
  linarith only [r.card,hn]

theorem remainder : w.remainder ≤ q*(10*log K) := by
  have hk := Real.log_nonneg r.strip.one
  have hK := zero_lt_one.trans_le r.strip.one
  have hv : Real.exp (2*L) ≤ K := by linarith only [r.strip.size,Real.exp_pos (2*L)]
  have hv' := (Real.le_log_iff_exp_le hK).mpr hv
  have he := Real.log_le_log (by norm_num) r.huge
  have ha : |log (l/2)| ≤ log K := by
    have hh : 2/l ≤ K := (div_le_div_of_nonneg_right
      (show (2:ℝ) ≤ 4 by norm_num) r.strip.low.le).trans r.strip.away
    have h₀ : 0 < l/2 := by linarith [r.strip.low]
    rw [abs_of_nonpos (log_nonpos h₀.le (by linarith [r.lower_two])),←log_inv,inv_div]
    exact log_le_log (div_pos (by norm_num) r.strip.low) hh
  have hs : 0 < ‖Complex.sinh w.η‖ := norm_pos_iff.mpr r.angle_ne
  have he' := r.strip.angle
  rw [norm_inv] at he'
  have hy : ‖Complex.sinh w.η‖ ≤ 1 := by
    have h := (hyperbolic (le_of_eq r.strip.imag.symm)).2.1
    rwa [r.strip.imag,Real.exp_zero] at h
  have hb : |log ‖Complex.sinh w.η‖| ≤ log K := by
    rw [abs_of_nonpos (log_nonpos hs.le hy),←log_inv]
    exact log_le_log (by positivity) he'
  apply (w.strip_bound r.strip.low r.strip.high r.strip.imag r.angle_ne
    r.strip.lower r.strip.upper).2.2.2.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg q)
  unfold Window.remainderCost
  rw [abs_of_nonneg (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]
  linarith only [ha,hb,he,hv',hk]

end Data

end XXZ.Step68.Selected

end

noncomputable section
open Polynomial Matrix Finset Real
namespace XXZ.Step68.Selected
open Step68.Shift Step70.Volume
variable {n M q b p a : ℕ} {l L K H : ℝ} {w : Window M q b p a}

theorem small_factors {d : ℕ} {r : Fin d → ℂ} (hK : 1 ≤ K)
    (hd : d ≤ n) (hr : ∀ i, 1+‖r i‖ ≤ K) : factorCost r ≤ K^n := by
  apply (prod_le_prod₀ (s:=univ) (f:=fun i => 1+‖r i‖) (g:=fun _ => K)
    (fun _ _ => by positivity) (fun i _ => hr i)).trans
  rw [prod_const,card_univ,Fintype.card_fin]
  exact pow_le_pow_right₀ hK hd

namespace Data
variable (r : Data w n l L K)
include r

theorem q_le : q ≤ n := (show q ≤ M by have := w.count;omega).trans r.dims
theorem b_le : b ≤ n := (show b ≤ M by have := w.count;omega).trans r.dims

theorem source : Entry w.sourceMatrix ((K^n)^7) := by
  intro i j
  have hf : factorCost w.root ≤ K^n :=
    small_factors r.strip.one r.q_le fun i => by
      linarith only [r.strip.root_bound i,r.strip.size,Real.exp_pos (2*L)]
  have hd : ∀ i, ‖(denominator w.root i)⁻¹‖ ≤ K^n :=
    fun i => (denominator_separated r.strip.one i (r.separation.regular i)).trans
      (pow_le_pow_right₀ r.strip.one r.q_le)
  have hq : (q:ℝ) ≤ K^n := by
    linarith only [r.base_power,r.card,show (q:ℝ) ≤ n by exact_mod_cast r.q_le]
  exact source_cost w.r r.injective w.speed w.t w.t' r.size_one hq
    (small_factors r.strip.one r.b_le r.small) hf (w.ui i) j
    ((r.strip.speed_bound _).1.trans r.base_power) (hd _)
    (r.eval_estimates _).1 (r.eval_estimates _).2

theorem y_bound (i : Fin (2*q)) : ‖w.yvals i‖ ≤ K := by
  have h : 1+‖w.yvals i‖ ≤ K := r.y_size (w.enum i).1 (w.enum i).2
  linarith only [h]

theorem eval (i : Fin (2*q)) (j : Fin (2*q) ⊕ Fin (2*b)) :
    ‖evaluate w.yvals (2*b) i j‖ ≤ (K^n)^2 := by
  have hd : 2*q+2*b ≤ 2*n := by
    rw [←Nat.left_distrib,←w.count]
    exact Nat.mul_le_mul_left 2 r.dims
  rw [←pow_mul,Nat.mul_comm n 2]
  have hh (k : ℕ) (hk : k ≤ 2*n) : ‖w.yvals i ^ k‖ ≤ K^(2*n) := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (r.y_bound i) _).trans
      (pow_le_pow_right₀ r.strip.one hk)
  rcases j with j|j
  · rw [evaluate,fromCols_apply_inl,vandermonde_apply]
    exact hh j.val (by omega)
  exact hh (2*q+j.val) (by omega)

theorem target : Entry (output w n) ((K^n)^8) := by
  intro j i
  let x := fun j => (normalize (c w n) * evaluate w.yvals (2*b)) j (w.vi i)
  have hx (j) : ‖x j‖ ≤ (K^n)^7 := by
    unfold x
    rw [Step70.Volume.normalize,diagonal_mul,norm_mul,←neg_inv,norm_neg]
    have hp := zero_le_one.trans r.size_one
    exact (mul_le_mul (r.c_bound n le_rfl j).2 (r.eval j (w.vi i)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h := mix_bound w.pairs w.γ (fun _ => (K^n)^7) r.adjacent (fun _ => rfl) x hx j
  have hp := zero_le_one.trans r.size_one
  exact h.trans ((mul_le_mul_of_nonneg_right (r.huge.trans r.base_power)
    (by positivity)).trans_eq (by ring))

theorem estimate (hu : columns w.sourceMatrix ≠ 0) (hv : rows (output w n) ≠ 0) (J : ℝ) :
    |log J-mainTerm w n| ≤ |log J+log (columns w.sourceMatrix)+log (rows (output w n))| +
      10*n*log K + 11*n*b*log K := by
  have hz (i e) : ‖z w.η (w.v i) e‖ ≤ K := by
    linarith only [r.strip.z_bound i e,r.strip.size,Real.exp_pos (2*L)]
  have hr (j) : ‖w.r j‖ ≤ K := by linarith only [r.small j]
  have h := volume_error r.huge r.y_bound hz hr r.far r.equation r.injective r.center_ne hu hv J
  have hq : (q:ℝ) ≤ n := by exact_mod_cast r.q_le
  have hk := Real.log_nonneg r.strip.one
  linarith only [r.remainder,h,mul_le_mul_of_nonneg_right hq hk,
    mul_le_mul_of_nonneg_right hq (show 0 ≤ b*log K by positivity)]

end Data

end XXZ.Step68.Selected
