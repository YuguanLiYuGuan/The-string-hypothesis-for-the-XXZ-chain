import XXZ.PhaseFourDetNodePolynomial

/-! The differential of the map (R,P,T₀) ↦ (R P(λ), R T₀(λ))
takes values in the kernel of the centre differential. Thus the
third coordinate of a variation is controlled by projection. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable (f : Frame) (v : Param f.n f.m f.k 0)

def firstMove := moved f.d f.x v f.P (leftChange v)
def nextMove := moved f.d f.x v f.T (rightChange f.d v)
def shiftLow := low f.n (f.firstMove v) (f.nextMove v)
def normLow := low f.n (leftMap f.w v.2.2) (rightMap f.w v.2.2)

theorem degree_R : f.R.natDegree = f.n-f.k*f.m := (monic_degree _).2
theorem degree_P : f.P.natDegree = f.k := (Step61.Nearby.first_monic f.x.2.1).2
theorem degree_T : f.T.natDegree ≤ f.k := companion_deg _ _

theorem degree_move {a b : ℂ[X]} (ha : a.natDegree ≤ f.k) (hb : b.degree < f.k) :
    (moved f.d f.x v a b).degree < f.n := by
  have hp : (a.comp (orbitLambda f.m f.d)).natDegree ≤ f.k*f.m := by
    rw [natDegree_comp,(lambda_lead f.positive _).2]
    exact Nat.mul_le_mul_right _ ha
  have h₁ := small_mul hp (lower_degree v.1)
  have h₂ := small_mul f.degree_R.le (comp_short f.positive hb f.d)
  have h := f.base.bound
  rw [Nat.add_sub_of_le h,mul_comm _ (lower v.1)] at h₁
  rw [Nat.sub_add_cancel h] at h₂
  exact (degree_add_le _ _).trans_lt (max_lt h₁ h₂)

theorem degree_firstMove : (f.firstMove v).degree < f.n :=
  f.degree_move v f.degree_P.le (lower_degree _)

theorem degree_nextMove : (f.nextMove v).degree < f.n :=
  f.degree_move v f.degree_T (small_mul_left (lower_degree _) _)

theorem move_zero : f.centre.linear (f.firstMove v) (f.nextMove v) = 0 := by
  rw [f.centre.linear_eq]
  apply positive_ext
  intro t ht
  apply mul_left_cancel₀ (shifted_ne f.centre.regular_angle ht)
  rw [eval_zero,mul_zero,W_eval]
  change (1+s t) * _ = 0
  simp only [Centre.p,Centre.q,Centre.α,centre,firstMove,nextMove,moved,R,
    eval_sub,eval_mul,eval_add,eval_comp,(orbit_values (angle_eq f.positive f.d) t).1,
    (orbit_values (angle_eq f.positive f.d) t).2]
  ring

theorem DMap_eq : f.DMap v = f.shiftLow v+f.normLow v := by
  rw [DMap,α,raw_derivative f.positive f.base.bound]
  funext i
  rcases i with j|j <;> simp [shiftLow,normLow,low,firstMove,nextMove,P,T]

theorem normal_projection : ‖v.2.2‖ ≤ (2*f.n:ℝ) * ‖f.DMap v‖ := by
  rw [DMap,α,raw_derivative f.positive f.base.bound]
  apply f.project.2
  · exact (degree_add_le _ _).trans_lt (max_lt (f.degree_firstMove v) (left_degree _ _))
  · exact (degree_add_le _ _).trans_lt (max_lt (f.degree_nextMove v) (right_degree _ _))
  obtain ⟨L,hL⟩ := W_linear f.centre.regular_angle f.centre.b₀ f.centre.a
  let q := (f.firstMove v,f.nextMove v)
  let b := (leftMap f.w v.2.2,rightMap f.w v.2.2)
  change f.centre.linear (q+b).1 (q+b).2 = f.centre.linear b.1 b.2
  have he (p : ℂ[X] × ℂ[X]) : f.centre.linear p.1 p.2 = L p := (hL _ _).symm
  rw [he,he,map_add,←he]
  have hz : f.centre.linear q.1 q.2=0 := f.move_zero v
  rw [hz,zero_add]

theorem tangent_projection :
    ‖f.shiftLow v‖ ≤ (1+(2*f.n:ℝ)^2)*‖f.DMap v‖ := by
  have h := (f.project.1 v.2.2).trans (mul_le_mul_of_nonneg_left
    (f.normal_projection v) (by positivity : 0 ≤ (2*f.n:ℝ)))
  rw [←mul_assoc,←pow_two] at h
  rw [add_mul,one_mul]
  have he : f.shiftLow v = f.DMap v-f.normLow v := eq_sub_of_add_eq (f.DMap_eq v).symm
  exact he.symm ▸ (norm_sub_le _ _).trans (add_le_add le_rfl h)

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Bound the differential of the inverse of the raw chart in the
sup norm of the coordinates. The two coefficient sums contribute
only the factor 2(n+1). -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable {n : ℕ} {U V : ℂ[X]} {H : ℝ}

theorem coeff_total (hU : U.degree < n) (hV : V.degree < n) :
    coeffSum U+coeffSum V ≤ (2*(n+1:ℝ))*‖low n U V‖ := by
  rw [mul_assoc,two_mul]
  refine add_le_add (sum_of_coeff (natDegree_le_of_degree_le hU.le) ?_)
    (sum_of_coeff (natDegree_le_of_degree_le hV.le) ?_)
  · intro j
    by_cases hj : j<n
    · exact norm_le_pi_norm (low n U V) (.inl ⟨j,hj⟩)
    rw [(degree_lt_iff_coeff_zero _ _).mp hU j (le_of_not_gt hj),norm_zero]
    exact norm_nonneg _
  intro j
  by_cases hj : j<n
  · exact norm_le_pi_norm (low n U V) (.inr ⟨j,hj⟩)
  rw [(degree_lt_iff_coeff_zero _ _).mp hV j (le_of_not_gt hj),norm_zero]
  exact norm_nonneg _

theorem fields_size {x : Values n 0} (d : ℕ)
    (h : 0 ≤ H)
    (h₁ : ∀ j, ‖(lower (x ∘ Sum.inl)).coeff j‖ ≤ H)
    (h₂ : ∀ j, ‖(C (sign d)*lower (x ∘ Sum.inr)).coeff j‖ ≤ H) : ‖x‖ ≤ H := by
  apply (pi_norm_le_iff_of_nonneg h).mpr
  rintro (i|i)
  · simpa only [lower_low,Function.comp_apply] using h₁ i.val
  simpa only [coeff_C_mul,lower_low,norm_mul,sign_norm,one_mul,Function.comp_apply] using h₂ i.val

namespace Frame

variable (f : Frame) (v : Param f.n f.m f.k 0)
def rawPrice := f.tangent*((2*(f.n+1:ℝ))*(1+(2*f.n:ℝ)^2)) + (2*f.n:ℝ)

theorem raw_control : Controlled scale rawPrice :=
  (tangent_control.mul ((two.mul (n_size.cast.add one scale_one)).mul
    (one.add (count.pow 2) scale_one))).add count scale_one

theorem raw_lower : ‖v‖ ≤ f.rawPrice * ‖f.DMap v‖ := by
  have hf : (leftChange v).degree < f.centre.P.natDegree := by
    change _ < (f.P.natDegree:WithBot ℕ)
    rw [f.degree_P]
    exact lower_degree _
  have hg : (rightChange f.d v).degree < f.centre.P.natDegree := by
    change _ < (f.P.natDegree:WithBot ℕ)
    rw [f.degree_P]
    exact small_mul_left (lower_degree _) _
  have hr : (lower v.1).natDegree ≤ f.centre.M := by
    change _ ≤ f.R.natDegree
    rw [f.degree_R]
    exact natDegree_le_of_degree_le (lower_degree _).le
  have ht := Centre.uniform_tangent.choose_spec.2 f.centre (f.firstMove v) (f.nextMove v)
    (lower v.1) (leftChange v) (rightChange f.d v)
    (natDegree_le_of_degree_le (f.degree_firstMove v).le)
    (natDegree_le_of_degree_le (f.degree_nextMove v).le) hr hf hg rfl rfl
  have hs := coeff_total (f.degree_firstMove v) (f.degree_nextMove v)
  have hn := tangent_control.nonneg f
  have hp : f.tangent*(coeffSum (f.firstMove v)+coeffSum (f.nextMove v)) ≤
      f.rawPrice*‖f.DMap v‖ := by
    rw [rawPrice,add_mul,mul_assoc,mul_assoc (2*(f.n+1:ℝ))]
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact mul_le_mul_of_nonneg_left
      (hs.trans (mul_le_mul_of_nonneg_left (f.tangent_projection v) (by positivity))) hn
  have h : 0 ≤ f.rawPrice*‖f.DMap v‖ := mul_nonneg (raw_control.nonneg f) (norm_nonneg _)
  rw [Prod.norm_def,Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h).mpr ?_)
    (max_le (fields_size f.d h (fun j => (ht j).2.1.trans hp) (fun j => (ht j).2.2.trans hp)) ?_)
  · intro i
    simpa only [lower_low] using (ht i.val).1.trans hp
  rw [rawPrice,add_mul]
  exact le_add_of_nonneg_of_le (by positivity) (f.normal_projection v)

end Frame
end XXZ.Step65.Orbits.Nodes
