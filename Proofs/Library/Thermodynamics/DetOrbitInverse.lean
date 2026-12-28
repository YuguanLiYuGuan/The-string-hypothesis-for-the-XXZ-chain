import XXZ.PhaseFourDetOrbitDiff
import XXZ.PhaseFourDetShiftDerivative

/-! The quantitative local inverse used in step65_orbit.md §3.
Apply Mathlib's ApproximatesLinearOn inverse function theorem in
the full Banach space. Only the first parameter will then move. -/
noncomputable section
open Metric Filter Set
open scoped Topology NNReal
namespace XXZ.Step65.Orbits
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → E} {x : E} {K : ℝ}

def linearEquiv (A : E →L[ℂ] E) (h : Function.Injective A) : E ≃L[ℂ] E :=
  (LinearEquiv.ofBijective A.toLinearMap
    ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp h⟩).toContinuousLinearEquiv

theorem derivative_variation (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) {p : E} (hp : p ∈ ball x (1/(2*K^2))) :
    ‖fderiv ℂ f p - fderiv ℂ f x‖ ≤ 1/(2*K) := by
  have hK : 0 < K := by linarith
  have hc (q) (hq : q ∈ closedBall x (1+1)) : ‖fderiv ℂ f q‖ ≤ K := by
    apply derivative_bound hf hK.le _ hq
    rwa [show (1:ℝ)+1+1=3 by norm_num]
  have hd (q) (hq : q ∈ closedBall x 1) : ‖fderiv ℂ (fderiv ℂ f) q‖ ≤ K :=
    derivative_bound (fun u => (hf u).fderiv) hK.le hc hq
  have hi : 1/(2*K^2) ≤ 1 := by apply (div_le_iff₀ (by positivity)).mpr;nlinarith
  have hp' := (mem_ball.mp hp).le
  have ht : p ∈ closedBall x 1 := mem_closedBall.mpr (hp'.trans hi)
  apply ((convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hf y).fderiv.differentiableAt) hd
    (mem_closedBall_self zero_le_one) ht).trans
  rw [←dist_eq_norm]
  apply (mul_le_mul_of_nonneg_left hp' hK.le).trans
  exact le_of_eq (by field_simp)

theorem injective_near (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) (hl : ∀ v, ‖v‖ ≤ K * ‖fderiv ℂ f x v‖)
    {p : E} (hp : p ∈ ball x (1/(2*K^2))) :
    Function.Injective (fderiv ℂ f p) := by
  have hK : 0 < K := by linarith
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have ha := (fderiv ℂ f p - fderiv ℂ f x).le_of_opNorm_le (derivative_variation hf hk h hp) v
  rw [sub_apply,hv,zero_sub,norm_neg] at ha
  have hb := (hl v).trans (mul_le_mul_of_nonneg_left ha hK.le)
  rw [show K*(1/(2*K)*‖v‖) = ‖v‖/2 by field_simp] at hb
  exact norm_le_zero_iff.mp (by linarith)

theorem inverse_disk [Nontrivial E]
    (hf : ∀ p, AnalyticAt ℂ f p) (hk : 1 ≤ K)
    (h : ∀ p ∈ closedBall x 3, ‖f p‖ ≤ K) (hl : ∀ v, ‖v‖ ≤ K * ‖fderiv ℂ f x v‖) :
    ∃ g : E → E, (∀ᶠ p in 𝓝 x, g (f p) = p) ∧
      ∀ y ∈ ball (f x) (1/(8*K^3)), AnalyticAt ℂ g y ∧ f (g y) = y ∧
        Function.Injective (fderiv ℂ f (g y)) := by
  have hK : 0 < K := by linarith
  let r := 1/(2*K^2)
  have hr : 0 < r := by unfold r;positivity
  let c : ℝ≥0 := ⟨1/(2*K),by positivity⟩
  have h0 : x ∈ ball x r := mem_ball_self hr
  let e := linearEquiv _ (injective_near hf hk h hl h0)
  have he : ‖e.symm.toContinuousLinearMap‖ ≤ K := by
    apply ContinuousLinearMap.opNorm_le_bound _ hK.le
    intro v
    have hv := hl (e.symm v)
    change ‖e.symm v‖ ≤ K * ‖e (e.symm v)‖ at hv
    rwa [e.apply_symm_apply] at hv
  have he' : 0 < ‖e.symm.toContinuousLinearMap‖ := by
    apply norm_pos_iff.mpr
    obtain ⟨v,hv⟩ := exists_ne (0:E)
    intro ha
    apply hv
    apply e.symm.injective
    rw [map_zero]
    exact DFunLike.congr_fun ha v
  have hc : c < ‖e.symm.toContinuousLinearMap‖₊⁻¹ := by
    rw [←NNReal.coe_lt_coe,NNReal.coe_inv]
    change 1/(2*K) < ‖e.symm.toContinuousLinearMap‖⁻¹
    rw [one_div]
    exact (inv_lt_inv₀ (by positivity) he').mpr (by linarith)
  have ha : ApproximatesLinearOn f e.toContinuousLinearMap (ball x r) c := by
    intro p hp q hq
    exact (convex_ball x r).norm_image_sub_le_of_norm_fderiv_le'
      (fun u _ => (hf u).differentiableAt)
      (fun u hu => derivative_variation hf hk h hu) hq hp
  let u := ha.toOpenPartialHomeomorph f (ball x r) (Or.inr hc) isOpen_ball
  refine ⟨u.symm,?_,?_⟩
  · filter_upwards [ball_mem_nhds x hr] with p hp
    exact u.left_inv hp
  intro y hy
  have ht : y ∈ u.target := by
    have hsub : closedBall x (r/2) ⊆ ball x r :=
      closedBall_subset_ball (by linarith)
    apply Set.image_mono hsub
    apply ha.surjOn_closedBall_of_nonlinearRightInverse e.toNonlinearRightInverse
      (by positivity) hsub
    apply (mem_closedBall.mpr ((mem_ball.mp hy).le.trans _))
    change 1/(8*K^3) ≤ (‖e.symm.toContinuousLinearMap‖⁻¹-1/(2*K))*(r/2)
    calc
      _ = (K⁻¹-1/(2*K))*(r/2) := by unfold r;field_simp;ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (sub_le_sub_right ((inv_le_inv₀ hK he').mpr he) _) (by positivity)
  have hi := injective_near hf hk h hl (show u.symm y ∈ ball x r from u.map_target ht)
  exact ⟨u.analyticAt_symm (i:=linearEquiv _ hi) ht (hf _) rfl,u.right_inv ht,hi⟩

end XXZ.Step65.Orbits

end

/-! Step 65. Pass from bounds for the entries of a right inverse of
J to a bound on the inverse of the full derivative in (X,w). -/
noncomputable section
open Matrix Metric Filter
open scoped Topology
namespace XXZ.Step65.Orbits
open Step37 Step37.FcWronskian Step65.Det Step65.Det.Isotropic
variable {n : ℕ} {x : ℂ} {w : Index n → ℂ} {K : ℝ} {D : Square n}

def total (n : ℕ) (p : Inputs n) := (p.1,equation n p)

theorem total_analytic (n : ℕ) (p : Inputs n) : AnalyticAt ℂ (total n) p :=
  analyticAt_fst.prod (equation_analytic n p)

theorem total_deriv (n : ℕ) (p v : Inputs n) :
    fderiv ℂ (total n) p v = (v.1,fderiv ℂ (equation n) p v) := by
  have h : HasFDerivAt (total n)
      ((ContinuousLinearMap.fst ℂ ℂ (Index n → ℂ)).prod (fderiv ℂ (equation n) p)) p :=
    hasFDerivAt_fst.prodMk (equation_analytic n p).differentiableAt.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem partial_action (x : ℂ) (w v : Index n → ℂ) :
    J (x/2) w *ᵥ vector n v = vector n (fderiv ℂ (equation n) (x,w) (0,v)) := by
  have h : HasFDerivAt (mapCoeff n (x/2))
      (Step61.Chart.Jac.partialMap (equation n) (x,w)) w :=
    Step61.Chart.Jac.partial_has (equation_analytic n _)
  rw [Det.J,vector,reindex_mul,←fderiv_mapCoeff,h.fderiv]
  rfl

theorem inv_inequality (hk : 1 ≤ K) (hD : J (x/2) w * D = 1)
    (hd : ∀ i j, ‖D i j‖ ≤ K) (v : Index n → ℂ) :
    ‖v‖ ≤ (2*(n:ℝ)*K)*‖fderiv ℂ (equation n) (x,w) (0,v)‖ := by
  let u := fderiv ℂ (equation n) (x,w) (0,v)
  have h : D *ᵥ vector n u = vector n v := by
    unfold u
    rw [←partial_action,mulVec_mulVec,mul_eq_one_comm.mp hD,one_mulVec]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  let j := finSumFinEquiv i
  have he : (D *ᵥ vector n u) j = v i := by rw [h];simp [vector,j]
  rw [←he,mulVec,dotProduct]
  apply (norm_sum_le _ _).trans
  apply le_trans (b:=∑ _ : Fin (n+n), K*‖u‖)
  · refine Finset.sum_le_sum fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (hd _ _) (norm_le_pi_norm u _) (norm_nonneg _) (by linarith)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add]
  change _ ≤ _*‖u‖
  exact le_of_eq (by ring)

def limitSize (n : ℕ) (K : ℝ) := 384 * 256^n * K^2
def inverseSize (n : ℕ) (K : ℝ) := (2*(n:ℝ)+1)*K*(1+limitSize n K)

theorem size_ge (n : ℕ) (hk : 1 ≤ K) :
    5 ≤ limitSize n K ∧ limitSize n K ≤ inverseSize n K := by
  have ht : (1:ℝ) ≤ 256^n*K^2 := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) (one_le_pow₀ hk)
  constructor
  · rw [limitSize,mul_assoc]
    linarith
  have he : 1 ≤ (2*(n:ℝ)+1)*K := one_le_mul_of_one_le_of_one_le (by linarith [Nat.cast_nonneg (α:=ℝ) n]) hk
  have hp : 0 ≤ limitSize n K := by unfold limitSize; positivity
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_mul_of_one_le_left (by positivity) he)

theorem total_size (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K) (hw : ∀ i, ‖w i‖ ≤ K)
    (p : Inputs n) (hp : p ∈ closedBall (x,w) 3) : ‖total n p‖ ≤ inverseSize n K := by
  apply le_trans _ (size_ge n hk).2
  rw [total,Prod.norm_def,max_le_iff]
  refine ⟨?_,equation_bound hx hk hw hp⟩
  apply le_trans _ (size_ge n hk).1
  have ht : dist p.1 x ≤ 3 := (max_le_iff.mp (show max (dist p.1 x) (dist p.2 w) ≤ 3
    from by simpa only [mem_closedBall,Prod.dist_eq] using hp)).1
  rw [dist_eq_norm] at ht
  linarith [norm_sub_norm_le p.1 x]

theorem total_lower (hx : ‖x‖ ≤ 2) (hk : 1 ≤ K) (hw : ∀ i, ‖w i‖ ≤ K)
    (hD : J (x/2) w * D = 1) (hd : ∀ i j, ‖D i j‖ ≤ K) (v : Inputs n) :
    ‖v‖ ≤ inverseSize n K * ‖fderiv ℂ (total n) (x,w) v‖ := by
  let L := fderiv ℂ (equation n) (x,w)
  let A := fderiv ℂ (total n) (x,w)
  have hn : 1 ≤ inverseSize n K := by
    have h := (size_ge n hk).1.trans (size_ge n hk).2
    linarith
  have h₁ : ‖v.1‖ ≤ ‖A v‖ := by
    rw [show A v = (v.1,L v) from total_deriv n (x,w) v]
    exact le_max_left _ _
  have h₂ : ‖L v‖ ≤ ‖A v‖ := by
    rw [show A v = (v.1,L v) from total_deriv n (x,w) v]
    exact le_max_right _ _
  rw [Prod.norm_def]
  refine max_le (h₁.trans (le_mul_of_one_le_left (norm_nonneg _) hn)) ?_
  have hL : ‖L‖ ≤ limitSize n K :=
    (equation_derivatives hx hk hw (mem_closedBall_self zero_le_one)).1
  have hp : 0 ≤ limitSize n K := by unfold limitSize;positivity
  have hr : ‖L (0,v.2)‖ ≤ (1+limitSize n K)*‖A v‖ := by
    rw [show ((0,v.2) : Inputs n) = v-(v.1,0) by ext <;> simp,map_sub,add_mul,one_mul]
    apply (norm_sub_le _ _).trans
    refine add_le_add h₂ ((L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left ?_ hp))
    simpa [Prod.norm_def] using h₁
  apply (inv_inequality hk hD hd v.2).trans
  rw [inverseSize,mul_assoc _ (1+_)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by linarith : 0 ≤ K)) hr (norm_nonneg _) (by positivity)

theorem det_ne (p : Inputs n) (hi : Function.Injective (fderiv ℂ (total n) p)) :
    (J (p.1/2) p.2).det ≠ 0 := by
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v he
  let a := u ∘ finSumFinEquiv
  let b := v ∘ finSumFinEquiv
  have ht : J (p.1/2) p.2 *ᵥ vector n a = J (p.1/2) p.2 *ᵥ vector n b := by
    simpa only [a,b,vector,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id] using he
  rw [partial_action,partial_action] at ht
  have hab : ((0,a) : Inputs n) = (0,b) := by
    apply hi
    rw [total_deriv,total_deriv]
    refine Prod.ext rfl (funext fun j => ?_)
    simpa only [vector,Function.comp_apply,Equiv.symm_apply_apply] using
      congrFun ht (finSumFinEquiv j)
  funext j
  simpa [a,b] using congrFun (congrArg Prod.snd hab) (finSumFinEquiv.symm j)

end XXZ.Step65.Orbits
