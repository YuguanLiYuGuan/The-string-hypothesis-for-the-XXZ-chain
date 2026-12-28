import XXZ.PhaseFourDetFixedPrice

/-! Keep a polynomial root bound when the lower coefficients move by at
most one. Multiplying throughout by |z| avoids subtracting 1 from the
degree, so the constant case is included. -/
noncomputable section
open Polynomial Finset Complex
namespace XXZ.Step65.Orbits.Rational
open Step61.Chart Nodes
variable {K : ℝ} {M : ℕ}

theorem lower_eval (u : Multiset ℂ) (z : ℂ)
    (h : ∀ w ∈ u, ‖w‖ ≤ K) (hz : K ≤ ‖z‖) :
    (‖z‖-K)^u.card ≤ ‖(u.map (z-·)).prod‖ := by
  induction u using Multiset.induction_on with
  | empty => simp
  | cons w u ih =>
    rw [Multiset.map_cons,Multiset.prod_cons,norm_mul,Multiset.card_cons,pow_succ']
    have hw : ‖z‖-K ≤ ‖z-w‖ := (sub_le_sub_left (h w (by simp)) _).trans
      (norm_sub_norm_le _ _)
    exact mul_le_mul hw (ih (fun y hy => h y (Multiset.mem_cons_of_mem hy)))
      (pow_nonneg (sub_nonneg.mpr hz) _) (norm_nonneg _)

theorem product_floor {x : ℝ} (hk : 0 ≤ K) (hx : K ≤ x) (M : ℕ) :
    (x-M*K)*x^M ≤ x*(x-K)^M := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hh := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx)
    rw [Nat.cast_succ,pow_succ,pow_succ]
    nlinarith only [hh,show (0:ℝ) ≤ M*K^2*x^M by have := hk.trans hx;positivity]

theorem lower_change {x y : Fin M → ℂ} (h : ∀ i, ‖y i-x i‖ ≤ 1)
    {z : ℂ} (hz : 1 ≤ ‖z‖) :
    ‖(Step61.Chart.monic y).eval z-(Step61.Chart.monic x).eval z‖*‖z‖ ≤ M*‖z‖^M := by
  have he : Step61.Chart.monic y-Step61.Chart.monic x=lower (y-x) := by
    ext j
    by_cases hj : j<M <;> simp [monic_coeff,lower_coeff,hj]
  have he' : (lower (y-x)).eval z=∑ j ∈ range M, (lower (y-x)).coeff j*z^j := by
    rw [eval_eq_sum,←sum_fin (fun i c => c*z^i) (by simp) (lower_degree _)]
    exact Fin.sum_univ_eq_sum_range (fun j => (lower (y-x)).coeff j*z^j) M
  rw [←eval_sub,he,he']
  apply (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)).trans
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _ ∈ range M, ‖z‖^M := by
      refine sum_le_sum fun j hj => ?_
      have hj' := mem_range.mp hj
      rw [norm_mul,norm_pow,mul_assoc,←pow_succ,lower_coeff,dite_eq_left hj']
      exact (mul_le_of_le_one_left (by positivity) (h ⟨j,hj'⟩)).trans
        (pow_le_pow_right₀ hz hj')
    _ = _ := by simp

theorem nearby_root {x y : Fin M → ℂ} (h : ∀ i, ‖y i-x i‖ ≤ 1)
    (hk : 0 ≤ K) (hr : ∀ a, (Step61.Chart.monic x).IsRoot a → ‖a‖ ≤ K)
    (z : ℂ) (hz : (Step61.Chart.monic y).IsRoot z) :
    ‖z‖ ≤ (M+1:ℝ)*(K+1) := by
  by_contra! hn
  have hm : 1 ≤ ‖z‖ := by nlinarith [show (0:ℝ) ≤ M*K by positivity]
  have hk' : K ≤ ‖z‖ := by nlinarith [show (0:ℝ) ≤ M*K by positivity]
  let Q := Step61.Chart.monic x
  have hQ := (monic_degree x).1
  have hl : (‖z‖-K)^M ≤ ‖Q.eval z‖ := by
    rw [(IsAlgClosed.splits Q).eval_eq_prod_roots_of_monic hQ,←(monic_degree x).2,
      (IsAlgClosed.splits Q).natDegree_eq_card_roots]
    exact lower_eval _ _ (fun a ha => hr _ ((mem_roots hQ.ne_zero).mp ha)) hk'
  have hc := lower_change h hm
  rw [show (Step61.Chart.monic y).eval z=0 from hz,zero_sub,norm_neg,mul_comm] at hc
  have hh := (product_floor hk hk' M).trans
    ((mul_le_mul_of_nonneg_left hl (norm_nonneg _)).trans hc)
  have hp : 0 < ‖z‖ := by linarith
  have ht := le_of_mul_le_mul_right hh (pow_pos hp _)
  nlinarith

end XXZ.Step65.Orbits.Rational

end

/-! Coefficient order of the residual site equation, with the fixed
leading coefficient omitted. The zero padding map is a contraction. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step65.Orbits.Rational
open Step61.Chart Step61.Auxiliary Nodes Annulus
variable {M n : ℕ} {P : ℂ[X]}

def trim (M : ℕ) (P : ℂ[X]) : Values M 0 :=
  fun i => P.coeff (baseIndex M i).val

theorem trim_size (M : ℕ) (P : ℂ[X]) : ‖trim M P‖ ≤ coeffSum P := by
  apply (pi_norm_le_iff_of_nonneg (coeffSum_nonneg _)).mpr
  intro i
  exact (coeff_euclidean _ _).trans (euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _)

theorem base_coeff (y : Values n 0) (j : ℕ) :
    (basePoly n y).coeff j=if h : j<2*n then y ((baseIndex n).symm ⟨j,h⟩) else 0 := by
  by_cases hj : j<2*n
  · simp [basePoly,Step61.Limit.monic_coeff,Step61.Limit.monicVar,
      Step61.Limit.variableAt,coeff_X_pow,hj,hj.ne,baseCoeffs]
  simp [basePoly,Step61.Limit.monic_coeff,Step61.Limit.monicVar,coeff_X_pow,hj]

theorem base_degree (y : Values n 0) : (basePoly n y).degree < ((2*n:ℕ):WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro j hj
  rw [base_coeff,dite_eq_right hj.not_gt]

theorem trim_base (y : Values M 0) : trim M (basePoly M y)=y := by
  funext j
  rw [trim,base_coeff,dite_eq_left (baseIndex M j).isLt]
  simp

theorem base_trim (hP : P.degree < ((2*n:ℕ):WithBot ℕ)) : basePoly n (trim n P)=P := by
  ext j
  rw [base_coeff]
  by_cases hj : j<2*n
  · simp [hj,trim]
  simp [hj,(degree_lt_iff_coeff_zero _ _).mp hP j (not_lt.mp hj)]

theorem extend_size (y : Values M 0) : ‖trim n (basePoly M y)‖ ≤ ‖y‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  rw [trim,base_coeff]
  split
  · exact norm_le_pi_norm _ _
  rw [norm_zero]
  exact norm_nonneg _

theorem lower_take (hP : P.degree < M) : lower (Step61.Chart.take M P)=P := by
  ext j
  rw [lower_coeff]
  by_cases hj : j<M
  · simp [hj,Step61.Chart.take]
  simp [hj,(degree_lt_iff_coeff_zero _ _).mp hP j (not_lt.mp hj)]

theorem trim_surj (hM : M ≤ n) (hP : P.IsMonicOfDegree (2*M)) (y : Values M 0) :
    trim M (basePoly n (trim n (basePoly M y)) %ₘ P) = y := by
  have hh := base_degree y
  rw [base_trim (hh.trans_le (WithBot.coe_le_coe.mpr (Nat.mul_le_mul_left 2 hM)))]
  have hd : (basePoly M y).degree < P.degree := by
    rw [degree_eq_natDegree hP.2.ne_zero,hP.1]
    exact hh
  rw [(modByMonic_eq_self_iff hP.2).mpr hd,trim_base]

theorem base_family {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {Y : E → Values n 0} (h : AnalyticAt ℂ Y x) :
    Family (fun z => basePoly n (Y z)) x :=
  Family.linear_poly h _ base_degree

theorem base_slope {Y : ℂ → Values n 0} {y : Values n 0}
    (ha : AnalyticAt ℂ Y 0) (h : HasDerivAt Y y 0) :
    Slope (fun z => basePoly n (Y z)) (basePoly n y) := by
  obtain ⟨U,hu,he⟩ := (base_family ha).slope
  have hh : U=basePoly n y := by
    ext j
    apply (he j).unique
    simp only [base_coeff]
    by_cases hj : j<2*n
    · simp only [dite_eq_left hj]
      exact (hasDerivAt_pi.mp h) _
    simp only [dite_eq_right hj]
    exact hasDerivAt_const _ _
  rwa [hh] at hu

end XXZ.Step65.Orbits.Rational
