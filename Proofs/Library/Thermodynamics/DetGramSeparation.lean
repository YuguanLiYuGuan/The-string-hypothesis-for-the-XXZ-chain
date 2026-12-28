import XXZ.PhaseFourDetGramStrip

/-! Step70_det §4.1. K will be exp(B log n). A polynomial lower bound
on selected-to-selected and selected-to-omitted distances suffices.
The omitted roots need not be separated from each other. -/
noncomputable section
open Complex Polynomial Finset
namespace XXZ.Step70.Volume
open Step68.Shift
variable {n q b p a : ℕ} {l M K : ℝ}

theorem reciprocal_distance {x y : ℂ} (hK : 1 ≤ K) (h : K⁻¹ ≤ ‖x-y‖) :
    x ≠ y ∧ ‖(x-y)⁻¹‖ ≤ K := by
  have hk := zero_lt_one.trans_le hK
  have h₀ : 0 < K⁻¹ := by positivity
  refine ⟨sub_ne_zero.mp (norm_pos_iff.mp (h₀.trans_le h)),?_⟩
  rw [norm_inv]
  simpa using inv_anti₀ h₀ h

namespace Window
variable {w : Window n q b p a}

structure Regular (w : Window n q b p a) (l M K : ℝ) : Prop extends Strip w l M K where
  large : 1 ≤ n
  card : 2*n ≤ K
  angle_ne : sinh w.η ≠ 0
  height : Real.exp (omittedSum w.r) ≤ K^n
  degree : w.T.degree < n
  coeff : ∀ i, ‖w.T.coeff i‖ ≤ K^n
  selected : ∀ i j, i≠j → K⁻¹ ≤ ‖w.root i-w.root j‖
  outside : ∀ i j, K⁻¹ ≤ ‖w.root i-w.r j‖
  pair : ∀ t, ∃ i j, i ≠ j ∧ w.γ t = 2*(w.v i+w.η-w.v j)

namespace Regular
variable (r : w.Regular l M K)
include r

theorem base_power : K ≤ K^n := le_self_pow₀ r.toStrip.one (Nat.ne_of_gt r.large)

theorem size_one : 1 ≤ K^n := r.toStrip.one.trans r.base_power

theorem base_price : K ≤ (K^n)^5 :=
  r.base_power.trans (le_self_pow₀ r.size_one (by decide))

theorem square_price : K^2 ≤ (K^n)^5 :=
  (pow_le_pow_left₀ (zero_le_one.trans r.toStrip.one) r.base_power _).trans
    (pow_le_pow_right₀ r.size_one (by decide))

theorem root_size (i : Fin q) : ‖w.root i‖ ≤ K := by
  linarith only [r.toStrip.root_bound i,r.size,Real.exp_pos (2*M)]

theorem y_size (i : Fin q) (e : Bool) : 1+‖y w.η (w.v i) e‖ ≤ K := by
  linarith only [(r.toStrip.y_bound i e).1,r.size,Real.exp_pos (2*M)]

theorem eval_estimates (i : Fin q) :
    ‖w.t i‖ ≤ (K^n)^5 ∧ ‖motion w.speed w.t' i‖ ≤ (K^n)^5 := by
  have hn : (n:ℝ) ≤ K^n := by linarith only [r.base_power,r.card]
  obtain ⟨ht,ht'⟩ := transfer_eval r.degree r.toStrip.one (r.root_size i) hn r.coeff
  refine ⟨ht.trans (pow_le_pow_right₀ r.size_one (by decide)),?_⟩
  rw [motion,norm_mul,norm_neg]
  have h₀ := zero_le_one.trans r.size_one
  exact (mul_le_mul ht' ((r.toStrip.speed_bound i).1.trans r.base_power)
    (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem c_size (j : Fin (2*q)) :
    ‖w.cvals j‖ ≤ (K^n)^5 ∧ ‖(w.cvals j)⁻¹‖ ≤ (K^n)^5 := by
  have hu : ‖w.yvals j‖ ≤ K := by
    have h : 1+‖w.yvals j‖ ≤ K := r.y_size (w.enum j).1 (w.enum j).2
    linarith
  have hv : ‖(w.yvals j)⁻¹‖ ≤ K^2 := (r.toStrip.y_bound (w.enum j).1 (w.enum j).2).2
  rw [cvals,eval_pow,eval_X,norm_pow,←inv_pow,norm_pow]
  constructor
  · apply (pow_le_pow_left₀ (norm_nonneg _) hu _).trans
    rw [Nat.mul_comm 2,pow_mul]
    exact pow_le_pow_right₀ r.size_one (by decide)
  apply (pow_le_pow_left₀ (norm_nonneg _) hv _).trans
  rw [←pow_mul,show 2*(2*n)=n*4 by omega,pow_mul]
  exact pow_le_pow_right₀ r.size_one (by decide)

theorem injective : Function.Injective w.root := by
  intro i j he
  exact of_not_not fun h => (reciprocal_distance r.toStrip.one (r.selected i j h)).1 he

theorem center_ne : center w.η w.v ≠ 0 := by
  apply center_nonzero
  intro i h
  have hh (e : Bool) : y w.η (w.v i) e ≠ 0 := by
    let u := w.v i + if e then w.η/2 else -(w.η/2)
    have he : u.re=(w.v i).re := by cases e <;> simp [u,r.imag]
    have hn : l ≤ u.re := by rw [he];exact r.lower i
    have hm : u.re ≤ 2*M := by rw [he];linarith only [r.upper i,r.high]
    exact pow_ne_zero 2 (strip r.low r.high hn hm).1.1
  have he := mul_ne_zero (hh true) (hh false)
  rw [y_product,h,sub_self] at he
  exact he (by norm_num)

theorem separation : w.Separation K ((K^n)^5) := by
  have h := r.toStrip
  refine ⟨h.one,r.base_price,le_self_pow₀ r.size_one (by decide),r.card.trans r.base_price,
    r.root_size,r.y_size,?_,h.distance_bound,h.sum_bound,r.pair,
    r.height.trans (le_self_pow₀ r.size_one (by decide)),?_,?_,?_,?_,
    r.c_size,fun i => (r.eval_estimates i).1,fun i => (r.eval_estimates i).2⟩
  · intro i e
    linarith only [h.z_bound i e,r.size,Real.exp_pos (2*M)]
  · exact fun i j hij => (reciprocal_distance h.one (r.selected i j hij)).2
  · exact fun i j => reciprocal_distance h.one (r.outside i j)
  · exact fun i => (h.speed_bound i).2.trans r.base_price
  · exact fun i => (h.gap_bound i).trans r.square_price

theorem geometry {C B : ℝ} (he : w.Equations)
    (hh : omittedSum w.root ≤ C*n) (hb : remainderCost w.η l M ≤ B) :
    w.Geometry C B :=
  ⟨he,r.injective,r.center_ne,r.imag,r.angle_ne,hh,l,M,r.low,r.high,r.lower,r.upper,hb⟩

theorem inverses (he : w.Equations) :
    w.left*w.sourceMatrix=1 ∧ w.targetMatrix*w.right=1 ∧
    Entry w.left ((K^n)^195) ∧ Entry w.right ((K^n)^195) := by
  have hg := (w.strip_bound r.low r.high r.imag r.angle_ne r.lower r.upper).2.2.1
  obtain ⟨hl,hl'⟩ := r.separation.input he r.injective hg r.center_ne
  obtain ⟨hr,hr'⟩ := r.separation.output he r.injective hg r.center_ne
  rw [show 195=5*39 by decide,pow_mul]
  exact ⟨hl,hr,hl',hr'⟩

end Regular

theorem interpolation_estimates {B : ℝ} (r : w.Regular l M (poly B n)) (he : w.Equations) :
    w.left*w.sourceMatrix=1 ∧ w.targetMatrix*w.right=1 ∧
    Entry w.left (scale (195*B) n) ∧ Entry w.right (scale (195*B) n) := by
  have hh : scale (195*B) n=(poly B n^n)^195 := by
    rw [scale,poly,←Real.exp_nat_mul,←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hh]
  exact r.inverses he

end Window
end XXZ.Step70.Volume
