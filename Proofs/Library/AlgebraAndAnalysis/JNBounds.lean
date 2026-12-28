import XXZ.Paper93BJNWronskian

/-! Appendix A, Proposition 3.7, before reduction of the transverse
polynomial. The normal vector is estimated by the fixed complement in
Frame.vector_size. The other term in preH contains the ordinary
Wronskian, evaluated at λ(z) on |z| = 1. -/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.JN
open Step37 FcWronskian Step61 Step61.Auxiliary Step61.Chart
  Step65.Orbits.Annulus Step65.Orbits.Nodes
open Step65.Orbits.Rational (vector)

def price (L : ℝ) (f : Frame) :=
  f.highSum + total f * wr f * L + (value f ^ 2 + wr f) + f.height

theorem price_control (L : ℝ) (hL : 0 ≤ L) : Controlled Frame.growth (price L) := by
  have hs := Frame.growth_scale
  exact ((Frame.highSum_control.add ((total_control.mul wr_control).mul (hs.const L hL)) hs).add
    ((value_control.pow 2).add wr_control hs) hs).add (Frame.level Frame.height_control) hs

variable (f : Frame) (y : Param f.n f.m f.k 0)

theorem coordinates (hy : ‖y‖ ≤ f.height) :
    (∀ i, ‖(Chart.monic y.1).coeff i‖ ≤ f.height) ∧
    (∀ i, ‖(first y.2.1).coeff i‖ ≤ f.height) ∧
    (∀ i, ‖(second ordinary y.2.1).coeff i‖ ≤ f.height) ∧
    (∀ i, ‖(companion f.d y).coeff i‖ ≤ f.height) := by
  have h₁ : 1 ≤ f.height := by unfold Frame.height; linarith [Frame.central_control.nonneg f]
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hy
  have h₂ (i : ℕ) : ‖(second ordinary y.2.1).coeff i‖ ≤ f.height := by
    rw [second_eq,lower_coeff]
    split
    · rename_i hi
      exact (norm_le_pi_norm y.2.1 (.inr ⟨i,hi⟩)).trans hy.2.1
    rw [norm_zero]
    exact zero_le_one.trans h₁
  refine ⟨monic_size h₁ _ hy.1,?_,h₂,?_⟩
  · rw [first_eq]
    apply monic_size h₁
    exact (pi_norm_le_iff_of_nonneg (zero_le_one.trans h₁)).mpr fun i =>
      (norm_le_pi_norm y.2.1 (.inl i)).trans hy.2.1
  intro i
  rw [companion_half f.positive f.base.bound,← second_eq,coeff_C_mul,norm_mul,sign_norm,one_mul]
  exact h₂ i

theorem center_coeff (hy : ‖y‖ ≤ f.height) (i : ℕ) :
    ‖(centerPolynomial y.2.1).coeff i‖ ≤ value f ^ 2 + wr f := by
  obtain ⟨_,hp,hs,_⟩ := coordinates f y hy
  have hd : (first y.2.1).natDegree ≤ f.k := (Nearby.first_monic _).2.le
  have he : (second ordinary y.2.1).natDegree ≤ f.k := by
    rw [second_eq]
    exact natDegree_le_of_degree_le (lower_degree _).le
  apply (coeff_euclidean _ _).trans
  apply euclidean_le (add_nonneg (sq_nonneg _) (wr_control.nonneg _))
  intro z hz
  have ht : ‖z‖ ≤ 2^f.m := hz.trans_le (one_le_pow₀ (by norm_num))
  rw [centerPolynomial,scalar_one _ rfl,map_one,one_mul,eval_sub,eval_pow,eval_mul,eval_X]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow,norm_mul,hz,one_mul]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (values f hd hp ht).1 _)
    (wronskian_value f hd he hp hs ht)

theorem pre_coeff {U : ℂ[X]} {L : ℝ} (hu : U.degree < f.m) (hs : coeffSum U ≤ L)
    (hy : ‖y‖ ≤ f.height) (i : ℕ) :
    ‖(preH f.w f.d U y).coeff i‖ ≤ f.highSum + total f * wr f * L := by
  obtain ⟨hr,hp,_,ht⟩ := coordinates f y hy
  have hd : (first y.2.1).natDegree ≤ f.k := (Nearby.first_monic _).2.le
  have he : (companion f.d y).natDegree ≤ f.k := companion_deg _ _
  have hR : coeffSum (Chart.monic y.1) ≤ total f :=
    sum_of_coeff ((monic_degree y.1).2.trans_le (Nat.sub_le _ _)) hr
  have h₀ := total_control.nonneg f
  have h₁ := wr_control.nonneg f
  have h₂ := Frame.highSum_control.nonneg f
  have hL := (coeffSum_nonneg U).trans hs
  apply (coeff_euclidean _ _).trans
  apply euclidean_le (by positivity)
  intro z hz
  change ‖((vector f.w f.d y) -
    corr f.m f.d (Chart.monic y.1) (first y.2.1) (companion f.d y) U).eval z‖ ≤ _
  rw [eval_sub]
  refine (norm_sub_le _ _).trans (add_le_add
    ((value_unit hz _).trans (f.vector_size hy).2) ?_)
  have hl := (disc f.positive f.d).upper z
  rw [hz,one_add_one_eq_two] at hl
  have hU : ‖U.eval z‖ ≤ L :=
    (show ‖U.eval z‖ ≤ coeffSum U by
      simpa using eval_growth (natDegree_le_of_degree_le hu.le) le_rfl hz.le).trans hs
  rw [corr,eval_mul,eval_mul,eval_comp,norm_mul,norm_mul]
  exact mul_le_mul (mul_le_mul ((value_unit hz _).trans hR)
    (wronskian_value f hd he hp ht hl) (norm_nonneg _) h₀) hU
    (norm_nonneg _) (mul_nonneg h₀ h₁)

theorem estimates (L : ℝ) (hL : 0 ≤ L) (f : Frame) {U : ℂ[X]}
    (hu : U.degree < f.m) (hs : coeffSum U ≤ L) (y : Param f.n f.m f.k 0)
    (hy : ‖y-f.u‖ ≤ 1) (i : ℕ) :
    ‖(preH f.w f.d U y).coeff i‖ ≤ price L f ∧
    ‖(centerPolynomial y.2.1).coeff i‖ ≤ price L f ∧
    ‖(Chart.monic y.1).coeff i‖ ≤ price L f := by
  have he : ‖y‖ ≤ f.height := by
    apply (norm_le_norm_sub_add y f.u).trans
    unfold Frame.height
    linarith [f.origin]
  have h₀ : 0 ≤ f.highSum + total f * wr f * L := add_nonneg
    (Frame.highSum_control.nonneg _) (mul_nonneg
      (mul_nonneg (total_control.nonneg _) (wr_control.nonneg _)) hL)
  have h₁ := add_nonneg (sq_nonneg (value f)) (wr_control.nonneg f)
  have h₂ := Frame.height_control.nonneg f
  unfold price
  exact ⟨(pre_coeff f y hu hs he i).trans ((le_add_of_nonneg_right h₁).trans
    (le_add_of_nonneg_right h₂)), (center_coeff f y he i).trans
      ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂)),
    ((coordinates f y he).1 i).trans (le_add_of_nonneg_left (add_nonneg h₀ h₁))⟩

end XXZ.Paper93B.JN
