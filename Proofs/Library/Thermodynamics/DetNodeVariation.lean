import XXZ.PhaseFourDetNodeCore
import XXZ.PhaseFourDetNodeNormal

/-! The division by δ in Step 61 §4 preserves the tangential part
of the first variation. This is the estimate implicit in
PhaseFourSiteDirections.Lift.directions, retaining the vector there. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {K : ℝ}
    {w : Normal n m k 0} {x : Param n m k 0} {a : ℂ → Param n m k 0}

theorem partial_chart (hm : 2 ≤ m) (hd : d.Coprime m)
    (w : Normal n m k 0) (u v : Param n m k 0) :
    baseEquiv n (Jac.partialMap (atChart w d) (angle d m,u) v) =
      Jac.partialMap (output w d) (angle d m,u) v := by
  let L := (baseEquiv n).toLinearMap.toContinuousLinearMap
  have hs := Jac.partial_has (chart_analytic hm hd w u)
  have ht := (Jac.partial_has (output_at w hm hd u)).sub_const (baseOffset n)
  have he : (fun p => output w d (angle d m,p)-baseOffset n) =
      L ∘ fun p => atChart w d (angle d m,p) := by
    funext p
    exact ((baseEquiv n).apply_symm_apply _).symm
  rw [he] at ht
  exact DFunLike.congr_fun ((L.hasFDerivAt.comp u hs).unique ht) v

set_option maxHeartbeats 550000 in
theorem variations (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m) (hv : NodeVariation n m d K A B)
    (y : Values n 0) :
    ∃ v u : Param n m k 0, Jac.partialMap (atChart w d) (angle d m,a (angle d m)) v = y ∧
      scaleParam 0 v = scaleParam 0 u ∧
      ‖Jac.partialMap (baseRaw w d) (angle d m,x) u‖ ≤ K*‖y‖ := by
  let α := angle d m
  let l := fun z => (z,scaleParam (δ m z) (a z))
  let q := fun z => (z,a z)
  let L := fun z => Jac.partialMap (baseRaw w d) (l z)
  let F := fun z => Jac.partialMap (output w d) (q z)
  have hm' : 0 < m := by omega
  have hl : AnalyticAt ℂ l α := Jac.scaled_analytic hm hd ha.analytic
  have hl' : l α = (α,x) := by simp only [l,α,delta_zero hm',ha.initial]
  have hR : AnalyticAt ℂ (baseRaw w d) (l α) := by rw [hl'];exact baseRaw_at w hm' d x
  have hQ : AnalyticAt ℂ q α := analyticAt_id.prod ha.analytic
  have hO : AnalyticAt ℂ (output w d) (q α) := output_at w hm hd _
  have hL : DifferentiableAt ℂ L α := partial_diff hl hR
  have hF : DifferentiableAt ℂ F α := partial_diff hQ hO
  have hi : Function.Injective (L α) := by unfold L;rw [hl'];exact h.regular hm'
  have hdim : finrank ℂ (Param n m k 0) = finrank ℂ (Values n 0) := by
    rw [param_dim hm' h.bound (Nat.zero_le k)]
    simp [Values,Var,Idx,two_mul]
  obtain ⟨e,he,he',hsize⟩ := hv y
  obtain ⟨u,hu,hu'⟩ := solve_diff hL he hdim hi
  let b := fun z => multiply (δ m z) (u z)
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  have hδ : DifferentiableAt ℂ (δ m) α :=
    (Family.delta (η:=id) analyticAt_id hs m).differentiableAt
  have hb : DifferentiableAt ℂ b α :=
    (hδ.smul hu.fst).prodMk ((hδ.smul hu.snd.fst).prodMk hu.snd.snd)
  have hE : ∀ᶠ z in 𝓝[≠] α, F z (b z) = δ m z • baseEquiv n y := by
    filter_upwards [Jac.delta_event hm hd,he',hu'.filter_mono nhdsWithin_le_nhds,
      ha.decoded.filter_mono nhdsWithin_le_nhds,
      (hl.continuousAt.eventually hR.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hQ.continuousAt.eventually hO.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
      with z hz h1 h2 h3 h4 h5
    change Jac.partialMap (baseRaw w d) (z,scaleParam (δ m z) (a z)) (u z) = e z at h2
    change Jac.partialMap (output w d) (z,a z) (multiply (δ m z) (u z)) = _
    rw [partial_output _ _ hm' hz.1 hz.2 h.bound h5 h4,h2,h3,h1]
  have hc : F α (b α) = δ m α • baseEquiv n y :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hF.clm_apply hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hδ.continuousAt.smul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) hE
  have hb0 : b α = 0 := by
    unfold b
    unfold b at hc
    rw [show δ m α = 0 from delta_zero hm' d,zero_smul] at hc
    rw [show δ m α = 0 from delta_zero hm' d]
    exact normal_inj h ha hm hd (u α) hc
  have hh : ∀ᶠ z in 𝓝 α, F z (b z) = δ m z • baseEquiv n y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hE] with z hz
    by_cases hn : z = α
    · subst z;exact hc
    exact hz hn
  have h₁ := (hF.hasDerivAt.clm_apply hb.hasDerivAt).unique
    ((hδ.hasDerivAt.smul_const (baseEquiv n y)).congr_of_eventuallyEq hh)
  rw [hb0,map_zero,zero_add] at h₁
  let v := (deriv (δ m) α)⁻¹ • deriv b α
  refine ⟨v,u α,?_,?_,?_⟩
  · apply (baseEquiv n).injective
    rw [partial_chart hm hd]
    change F α v = _
    unfold v
    rw [map_smul,h₁,inv_smul_smul₀ (delta_deriv hm hd)]
  · have hder := hb.hasDerivAt.unique ((hδ.hasDerivAt.smul hu.fst.hasDerivAt).prodMk
      ((hδ.hasDerivAt.smul hu.snd.fst.hasDerivAt).prodMk hu.snd.snd.hasDerivAt))
    unfold v
    rw [hder]
    have hhδ : deriv (δ m) α ≠ 0 := delta_deriv hm hd
    simp only [scaleParam,Prod.smul_fst,Prod.smul_snd,show δ m α = 0 from delta_zero hm' d,
      zero_smul,zero_add,inv_smul_smul₀ hhδ]
  · have hh' := hu'.self_of_nhds
    unfold L at hh'
    rw [hl'] at hh'
    rw [show Jac.partialMap (baseRaw w d) (angle d m,x) (u α) = e α from hh']
    exact hsize

end XXZ.Step65.Orbits.Nodes

end

/-! Recover (9) in the exact coordinates used by the inverse function
theorem. Values of the samples enter only through identities. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary Annulus
variable {n m d k : ℕ} {A B : ℂ → ℂ[X]} {K : ℝ}
    {w : Normal n m k 0} {x : Param n m k 0} {a : ℂ → Param n m k 0}

theorem sample_size {P : ℂ[X]} (hp : P.natDegree < 2*n) {y : Values n 0}
    (h : sample n P = baseEquiv n y) : euclidean P ≤ (2*n+1:ℝ)*‖y‖ := by
  have htop (j) (hj : 2*n ≤ j) : (basePoly n y).coeff j = 0 := by
    simp [basePoly,Step61.Limit.monic_coeff,Step61.Limit.monicVar,coeff_X_pow,hj.not_gt]
  have he : P = basePoly n y := by
    apply Step61.Chart.recover hp.le (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => htop j hj.le)
    · rw [coeff_eq_zero_of_natDegree_lt hp,htop _ le_rfl]
    exact h
  apply (euclidean_le (coeffSum_nonneg P) fun _ hz => value_unit hz _).trans
  rw [show (2*n+1:ℝ) = ((2*n:ℕ):ℝ)+1 by push_cast;rfl]
  apply sum_of_coeff hp.le
  intro j
  rw [he]
  by_cases hj : j<2*n
  · simpa [basePoly,Step61.Limit.monic_coeff,Step61.Limit.monicVar,
      Step61.Limit.variableAt,coeff_X_pow,hj,hj.ne,baseCoeffs] using
      norm_le_pi_norm y ((baseIndex n).symm ⟨j,hj⟩)
  rw [htop j (le_of_not_gt hj),norm_zero]
  exact norm_nonneg _

theorem normal_effect (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m)
    (v : Param n m k 0) :
    sample n (linearW (angle d m) (B (angle d m)) (A (angle d m))
      (leftMap w v.2.2) (rightMap w v.2.2)) =
    baseEquiv n (Jac.partialMap (atChart w d) (angle d m,a (angle d m)) (multiply 0 v)) := by
  let α := angle d m
  let p := a α
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hl : HasDerivAt (fun t : ℂ => p+t • multiply 0 v) (multiply 0 v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const (multiply 0 v)).const_add p
  have ht := (Jac.partial_has (output_at w hm hd p)).comp_hasDerivAt_of_eq (0:ℂ) hl (by simp)
  have he (t : ℂ) : output w d (α,p+t • multiply 0 v) =
      part w d (α,x) + normalMap w d (α,x) (p.2.2+t • v.2.2) := by
    rw [linear_output hs,show δ m α = 0 from delta_zero (by omega) d]
    have h0 : scaleParam 0 (p+t • multiply 0 v) = x := by
      simpa only [scaleParam,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,multiply,
        zero_smul,smul_zero,add_zero] using (show scaleParam 0 p = x from ha.initial)
    rw [h0];rfl
  let L := (normalMap w d (α,x)).toContinuousLinearMap
  have hL := (L.hasFDerivAt.comp_hasDerivAt (0:ℂ)
    (line_has_deriv p.2.2 v.2.2)).const_add (part w d (α,x))
  rw [partial_chart hm hd]
  have hv : normalMap w d (α,x) v.2.2 = Jac.partialMap (output w d) (α,p) (multiply 0 v) :=
    (hL.congr_of_eventuallyEq (Eventually.of_forall he)).unique ht
  rw [normal_apply w d (α,x) hs] at hv
  simpa only [α,p,qMove,h.origin,map_zero,mul_zero,add_zero,h.first_eq,h.second_eq] using hv

theorem normal_size (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (v : Param n m k 0) :
    euclidean (linearW (angle d m) (B (angle d m)) (A (angle d m))
      (leftMap w v.2.2) (rightMap w v.2.2)) ≤
    (2*n+1:ℝ)*‖Jac.partialMap (atChart w d) (angle d m,a (angle d m)) (multiply 0 v)‖ := by
  apply sample_size _ (normal_effect h ha hm hd v)
  have hs := xi_sinh hm hd
  have hm' : 0 < m := by omega
  have hU {P : ℂ[X]} (hp : P.degree < n) : P.natDegree < n := by
    by_cases hz : P=0
    · rw [hz,natDegree_zero];omega
    exact (natDegree_lt_iff_degree_lt hz).mpr hp
  have h₁ := hU (left_degree w v.2.2)
  have h₂ := hU (right_degree w v.2.2)
  have h₃ : (A (angle d m)).natDegree = n := by
    rw [h.first_eq];simpa using (qdata hm' h.bound (Nat.zero_le k) x d).2
  have h₄ : (B (angle d m)).natDegree ≤ n := by
    rw [h.second_eq];simpa using (tdata hm' h.bound (Nat.zero_le k) x d (angle d m)).1
  apply (natDegree_add_le _ _).trans_lt
  exact max_lt ((W_le hs _ _).trans_lt (by omega)) ((W_le hs _ _).trans_lt (by omega))

end XXZ.Step65.Orbits.Nodes
