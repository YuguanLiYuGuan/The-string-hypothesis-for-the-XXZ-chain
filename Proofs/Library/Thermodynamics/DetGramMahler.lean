import XXZ.PhaseFourDetGramRate
import XXZ.PhaseFourDetGramPolyBounds
import Mathlib.Analysis.Polynomial.MahlerMeasure
import XXZ.PhaseFourDetGramBridge
import XXZ.PhaseFourGAngleWindowEndpoint
import XXZ.FcWronskianArguments

/-! Step70_det (13), with zeros counted with multiplicity. The lower
bound follows by applying Mathlib's Landau inequality to the successive
Gram–Schmidt remainders. The upper bound sums Mignotte's inequalities. -/
noncomputable section
open Polynomial Finset
namespace XXZ.Step70.Volume
variable {d h : ℕ} {F : ℂ[X]}

def rootSum (F : ℂ[X]) := (F.roots.map (fun z => Real.log (max 1 ‖z‖))).sum

theorem log_measure (hF : F.Monic) :
    Real.log F.mahlerMeasure=rootSum F := by
  rw [mahlerMeasure_eq_leadingCoeff_mul_prod_roots,hF.leadingCoeff,norm_one,one_mul,
    Real.log_multiset_prod,Multiset.map_map]
  · rfl
  intro x hx
  obtain ⟨z,_,rfl⟩ := Multiset.mem_map.mp hx
  exact (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem measure_1 (hF : F.Monic) : 1 ≤ F.mahlerMeasure :=
  one_le_mahlerMeasure_of_one_le_norm_leadingCoeff (by rw [hF.leadingCoeff,norm_one])

theorem euclid_measure (F : ℂ[X]) : euclid F ≤ 2^F.natDegree * F.mahlerMeasure := by
  have hs : euclid F ≤ F.sum (fun _ c => ‖c‖) := by
    rw [euclid,Polynomial.sum]
    apply Real.sqrt_le_iff.mpr
    exact ⟨sum_nonneg fun _ _ => norm_nonneg _,
      sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _⟩
  apply hs.trans
  rw [sum_over_range _ (by simp)]
  apply le_trans (b:=∑ j ∈ range (F.natDegree+1), (F.natDegree.choose j:ℝ)*F.mahlerMeasure)
  · exact sum_le_sum fun j _ => norm_coeff_le_choose_mul_mahlerMeasure j F
  rw [←sum_mul,←Nat.cast_sum,Nat.sum_range_choose]
  push_cast
  exact le_rfl

theorem columns_measure (hF : F.IsMonicOfDegree d) (h : ℕ) :
    F.mahlerMeasure^h ≤ columns (multiply d h F) ∧
    columns (multiply d h F) ≤ (2^d * F.mahlerMeasure)^h := by
  apply multiply_estimates hF.1.le h (zero_lt_one.trans_le (measure_1 hF.2))
  · intro P hP
    apply le_trans _ ((F*P).mahlerMeasure_le_sqrt_sum_sq_norm_coeff)
    rw [mahlerMeasure_mul]
    exact le_mul_of_one_le_right F.mahlerMeasure_nonneg (measure_1 hP)
  rw [←hF.1]
  exact euclid_measure F

theorem columns_one (hF : F.IsMonicOfDegree d) (h : ℕ) :
    1 ≤ columns (multiply d h F) :=
  (one_le_pow₀ (measure_1 hF.2)).trans (columns_measure hF h).1

theorem log_volume (hF : F.IsMonicOfDegree d) (h : ℕ) :
    0 ≤ Real.log (columns (multiply d h F)) - h*rootSum F ∧
    Real.log (columns (multiply d h F)) - h*rootSum F ≤ h*d*Real.log 2 := by
  have hm := zero_lt_one.trans_le (measure_1 hF.2)
  obtain ⟨hl,hu⟩ := columns_measure hF h
  have h₁ := Real.log_le_log (pow_pos hm _) hl
  have h₂ := Real.log_le_log (zero_lt_one.trans_le (columns_one hF h)) hu
  rw [Real.log_pow,log_measure hF.2] at h₁
  rw [Real.log_pow,Real.log_mul (by positivity) hm.ne',Real.log_pow,log_measure hF.2] at h₂
  exact ⟨sub_nonneg.mpr h₁, by linarith only [h₂]⟩

theorem product_measure (x : Fin d → ℂ) :
    (monicProduct x).mahlerMeasure = ∏ i, max 1 ‖x i‖ := by
  unfold monicProduct
  induction (univ : Finset (Fin d)) using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [prod_insert hi,prod_insert hi,mahlerMeasure_mul,ih,mahlerMeasure_X_sub_C]

theorem product_rootSum (x : Fin d → ℂ) :
    rootSum (monicProduct x) = omittedSum x := by
  rw [←log_measure (monic_product x).2,product_measure,Real.log_prod]
  · rfl
  exact fun _ _ => (zero_lt_one.trans_le (le_max_left _ _)).ne'

theorem multiplication_estimate : MultiplicationEstimate := by
  intro d x h
  have hx := log_volume (monic_product x) h
  rw [product_rootSum] at hx
  exact hx

theorem selected_height (x : Fin d → ℂ) {Q₀ Q : ℂ[X]} (hm : Q₀.Monic)
    (he : Q=Q₀*monicProduct x) {t : ℝ} (ht : euclid Q ≤ Real.exp t) :
    omittedSum x ≤ t := by
  have hu : (monicProduct x).mahlerMeasure ≤ Q.mahlerMeasure := by
    rw [he,mahlerMeasure_mul]
    exact le_mul_of_one_le_left (mahlerMeasure_nonneg _) (measure_1 hm)
  rw [←product_rootSum,←log_measure (monic_product x).2]
  exact (Real.log_le_log (zero_lt_one.trans_le (measure_1 (monic_product x).2))
    (hu.trans (Q.mahlerMeasure_le_sqrt_sum_sq_norm_coeff.trans ht))).trans_eq (Real.log_exp t)

end XXZ.Step70.Volume

end

/-! Plug the original Baxter coordinates into the selected root equations
and the height bounds of Step70_det §4.1. -/
noncomputable section
open Polynomial Complex
namespace XXZ.Step70.Volume
open Step68.Shift Step37.FcWronskian Angles
variable {n q b p a : ℕ} {A B K l M : ℝ}

theorem sinh_nonzero {z : ℂ} (h : 0 < z.re) : sinh z ≠ 0 :=
  (Window.strip (z:=z) h h.le le_rfl (by linarith)).1.1

namespace Window
variable {w : Window n q b p a} {x : Index n → ℂ}

theorem shift_ne {η v : ℂ} (him : η.re=0) (hs : sinh η ≠ 0) (hv : 0 < v.re) :
    s (v+η) ≠ s v := by
  change z η v true ≠ base v
  rw [←sub_ne_zero,←norm_ne_zero_iff,shifted_difference,
    show v+η-v=η by ring]
  exact mul_ne_zero (norm_ne_zero_iff.mpr (sinh_nonzero (by simp [him];linarith)))
    (norm_ne_zero_iff.mpr hs)

theorem equations_of_site (hη : w.η.re=0) (hs : sinh w.η ≠ 0)
    (hv : ∀ i, 0 < (w.v i).re)
    (hQ : Q n x=w.Q₀*block w.v) (hT : Step37.FcWronskian.T n x=w.T)
    (hsite : site n (cosh w.η) x=X^(2*n)) : w.Equations := by
  intro i e
  have hf : Q n x=(X-C (s (w.v i)))*(w.Q₀*omitted w.v i) := by
    rw [hQ,split_block w.v i,mul_left_comm]
    rfl
  have hz : (Q n x).eval (s (w.v i))=0 := by rw [hf];simp
  rw [←hsite]
  cases e
  · have hn := shift_ne (η:=-w.η) (by simp [hη]) (by rw [sinh_neg];exact neg_ne_zero.mpr hs) (hv i)
    rw [←sub_eq_add_neg] at hn
    simp only [U,y,z,ite_false,Bool.false_eq_true,←sub_eq_add_neg,
      show ∀ t : ℂ, base t=s t from fun _ => rfl]
    rw [site_minus n x _ _ hz (Ne.symm hn),hT,hf,eval_mul,eval_sub,eval_C,eval_X,
      div_eq_iff (sub_ne_zero.mpr (Ne.symm hn))]
    ring
  have hn := shift_ne hη hs (hv i)
  simp only [U,y,z,ite_true,show ∀ t : ℂ, base t=s t from fun _ => rfl]
  rw [site_plus n x _ _ hz hn,hT,hf,eval_mul,eval_sub,eval_C,eval_X,
    div_eq_iff (sub_ne_zero.mpr hn)]
  ring

theorem selected_monic (w : Window n q b p a) : (block w.v).Monic :=
  (monic_product w.root).2

theorem physical_heights (hQ : Q n x=w.Q₀*block w.v)
    (h : euclid (Q n x) ≤ Real.exp B) :
    omittedSum w.root ≤ B ∧ omittedSum w.r ≤ B := by
  refine ⟨selected_height w.root (monic_product w.r).2 hQ h,?_⟩
  rw [mul_comm] at hQ
  exact selected_height w.r w.selected_monic hQ h

theorem weights_of_site (r : w.Regular l M K)
    (hQ : Q n x=w.Q₀*block w.v)
    (h : euclid (Q n x) ≤ Real.exp ((A-1)*n)) (ha : 66 ≤ A)
    (ht : ∀ i, ‖w.T.coeff i‖ ≤ Real.exp (A*n))
    (hd : ∀ i, ‖(Volume.denominator w.root i)⁻¹‖ ≤ Real.exp (A*n))
    (hx : Fin q → ℝ) (h₀ : ∀ i, 0 < hx i)
    (h₁ : ∀ i, hx i/4 ≤ (w.v i).re) (h₂ : ∀ i, (w.v i).re ≤ hx i)
    (hp : ∀ i, ‖w.γ i‖ ≤ 1)
    (he : ∀ i, hx (w.enum (w.pairs (.inl (.inl i)))).1 =
      hx (w.enum (w.pairs (.inl (.inr i)))).1) :
    w.Weights (endpointWeight ∘ hx) A := by
  obtain ⟨hl,hr⟩ := physical_heights hQ h
  have hlow (i) : 1+hx i ≤ endpointWeight (hx i) :=
    le_add_of_nonneg_right (le_max_right _ _)
  refine ⟨r.large,ha,r.imag,r.injective,?_,?_,hl,hr,hd,r.degree,ht,hp,?_⟩
  · intro i
    exact (le_add_of_nonneg_right (h₀ i).le).trans (hlow i)
  · intro i
    refine ⟨hx i,h₀ i,h₁ i,h₂ i,?_,?_⟩
    · exact (le_add_of_nonneg_left zero_le_one).trans (hlow i)
    simp only [Function.comp_apply,endpointWeight,logMinus,abs_of_pos (h₀ i)]
    exact (le_max_left _ _).trans (le_add_of_nonneg_left (by linarith only [h₀ i]))
  · intro i
    exact congrArg endpointWeight (he i)

end Window
end XXZ.Step70.Volume
