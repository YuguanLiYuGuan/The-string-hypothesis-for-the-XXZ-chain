import XXZ.PhaseFourSiteDirections
import XXZ.PhaseFourDetMatrices

/-! The unscaled coefficient map in the chart is the same map whose
Jacobian is used in step 65, with both index sets reindexed together. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary

variable {n m d k : ℕ} {A B : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0} {a : ℂ → Param n m k 0}

theorem coord_input (x : FcWronskian.Index n → ℂ) :
    coord n n 1 (Q n x) (FcWronskian.T n x) = x := by
  funext i
  rcases i with j|j
  · exact input_low n 1 _ j
  rw [coord,Sum.elim_inr,ite_eq_right j.isLt.ne,FcWronskian.T,input_low];rfl

theorem full_site {z : ℂ} (hs : sinh z ≠ 0) (x : FcWronskian.Index n → ℂ) :
    full (prodK (cosh z)) (diffK (cosh z)) (p:=n) (b:=n) x = site n (cosh z) x := by
  have hh := ordinary_second (a:=n) rfl z (Q n x) (FcWronskian.T n x) 1
    (natDegree_le_iff_coeff_eq_zero.mpr fun i hi => input_high n 0 _ i hi) (input_top _ 0 _)
  unfold Nearby.secondAt at hh
  rw [coord_input] at hh
  have he := coord_first (Q_leading n x).1 (Q_leading n x).2 1 n (FcWronskian.T n x)
  rw [coord_input] at he
  have ha : Auxiliary.scalar (p:=n) (b:=n) x = 1 := scalar_one (k:=n) (r:=0) x rfl
  rw [Nearby.full_eq (le_refl n) hs,ha,he,hh,map_one,one_mul]
  apply positive_ext
  intro u hu
  have hn := shifted_ne hs hu
  rw [site_eval_rapidity _ _ _ _ (sub_ne_zero.mp hn),eval_add,
    Limit.prod_eval (argSum_eval u z) (argProd_eval u z) _ (Q_leading n x).2]
  congr 1
  rw [←mul_div_assoc,←W_eval,mul_div_cancel_left₀ _ hn]

theorem original_eq (n : ℕ) {z : ℂ} (hs : sinh z ≠ 0) :
    original n z = mapCoeff n (cosh z) := by
  have h : exp z * exp (-z) = 1 := by rw [←exp_add,add_neg_cancel,exp_zero]
  have he : exp z ≠ exp (-z) := by intro e;exact hs (by rw [sinh,e];ring)
  have hf := fun i j => (prodK_head (two_cosh z) h i j).1
  have hg := fun i j => (diffK_head (two_cosh z) h he i j).1
  funext x i
  rw [mapCoeff,←full_site hs]
  exact (full_coeff _ _ hf hg x (eqIndex i)).symm

theorem origJ_det {z : ℂ} (hs : sinh z ≠ 0) (x : FcWronskian.Index n → ℂ) :
    Jac.origJ n z x = (Step65.Det.J (cosh z) x).det := by
  have he : (fderiv ℂ (mapCoeff n (cosh z)) x).toLinearMap =
      Matrix.toLin' (WeightedMap.jacobianAt (coordinate (cosh z)) x) :=
    LinearMap.ext fun v => fderiv_mapCoeff _ _ v
  rw [Jac.origJ,original_eq _ hs,he,LinearMap.det_toLin',Step65.Det.det_J]

theorem Lift.jacobian (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m) (hv : SiteVariation n m d A B)
    {v : ℂ → FcWronskian.Index n → ℂ}
    (he : ∀ᶠ z in 𝓝[≠] angle d m, A z = Q n (v z) ∧
      B z = C (δ m z) * FcWronskian.T n (v z)) :
    meromorphicOrderAt (fun z => (Step65.Det.J (cosh z) (v z)).det) (angle d m) =
      ((-((m:ℤ)-2)*k : ℤ) : WithTop ℤ) := by
  have hj := (Lift.order h ha hm hd (Lift.directions h ha hm hd hv)).2
  refine Eq.trans (meromorphicOrderAt_congr ?_) hj
  filter_upwards [Jac.delta_event hm hd,he] with z hz hh
  have hw : unscaled n (δ m z)⁻¹ (data n A B z) = v z := by
    funext i
    rw [unscaled_apply]
    rcases i with j|j
    · simp [data,coord,hh.1,Q,input_low]
    have hn : j.val ≠ n := (show j.val < n from j.isLt).ne
    simp [data,coord,hn,hh.2,FcWronskian.T,input_low,coeff_C_mul,inv_mul_cancel_left₀ hz.2]
  rw [hw,origJ_det hz.1]

end XXZ.Step61.Site
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary

variable {n m d : ℕ} {A B : ℂ → ℂ[X]}

theorem RegularPair.jacobian (h : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : SiteVariation n m d A B)
    {v : ℂ → FcWronskian.Index n → ℂ}
    (he : ∀ᶠ z in 𝓝[≠] angle d m, A z = Q n (v z) ∧
      B z = C (δ m z) * FcWronskian.T n (v z)) :
    ∃ R P V : ℂ[X], A (angle d m) = R * P.comp (orbitLambda m d) ∧
      B (angle d m) = R * V.comp (orbitLambda m d) ∧
      meromorphicOrderAt (fun z => (Step65.Det.J (cosh z) (v z)).det) (angle d m) =
        ((-((m:ℤ)-2)*P.natDegree : ℤ) : WithTop ℤ) := by
  obtain ⟨k,w,x,a,hx,ha,-⟩ := h.regularAt hm hd hv
  refine ⟨Chart.monic x.1,Auxiliary.first x.2.1,companion d x,
    hx.first_eq,hx.second_eq,?_⟩
  rw [(Nearby.first_monic x.2.1).2]
  exact Lift.jacobian hx ha hm hd hv he

end XXZ.Step61.Site

end
