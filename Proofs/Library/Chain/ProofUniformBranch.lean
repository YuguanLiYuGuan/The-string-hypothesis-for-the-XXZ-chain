import ProofPropagationTrace
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Varying Δ and b in the complex-field expansion. Continuity in the real
parameters transfers to both field derivatives by Weierstrass' theorem. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original.Uniform
open Filter Metric Gibbs Gibbs.Bond Propagation
open scoped Topology
set_option maxHeartbeats 1100000

abbrev Pair := ℝ × ℝ
variable {q : Pair} {z : ℝ} {p A : Pair → ℂ → ℂ}

theorem continuous_deriv₂ {w : ℂ}
    (h : ∀ᶠ x : Pair × ℂ in 𝓝 (q,w),
      ContinuousAt (Function.uncurry p) x ∧ AnalyticAt ℂ (p x.1) x.2) :
    ContinuousAt (fun x : Pair × ℂ => deriv (deriv (p x.1)) x.2) (q,w) := by
  obtain ⟨U,V,hu,hq,hv,hw,hUV⟩ := mem_nhds_prod_iff'.mp h
  have ha : ∀ᶠ r in 𝓝 q, AnalyticOnNhd ℂ (p r) V := by
    filter_upwards [hu.mem_nhds hq] with r hr y hy
    exact (hUV (show (r,y) ∈ U ×ˢ V from ⟨hr,hy⟩)).2
  have hp : TendstoLocallyUniformlyOn p (p q) (𝓝 q) V := by
    refine hv.tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr ?_
    intro y hy
    rw [← nhds_prod_eq]
    have hc := (hUV (show (q,y) ∈ U ×ˢ V from ⟨hq,hy⟩)).1
    have hd : ContinuousAt (fun x : Pair × ℂ => p q x.2) (q,y) :=
      (ha.self_of_nhds y hy).continuousAt.comp continuous_snd.continuousAt
    exact (hd.tendsto.prodMk_nhds hc.tendsto).mono_right (nhds_le_uniformity _)
  have hp' := hp.deriv (ha.mono fun _ hc => hc.differentiableOn) hv
  have hp'' := hp'.deriv (ha.mono fun _ hc => fun y hy =>
    (hc y hy).deriv.differentiableAt.differentiableWithinAt) hv
  have hconv := hv.tendstoLocallyUniformlyOn_iff_forall_tendsto.mp hp'' w hw
  rw [← nhds_prod_eq] at hconv
  have hc : ContinuousAt (fun x : Pair × ℂ => deriv (deriv (p q)) x.2) (q,w) :=
    (ha.self_of_nhds w hw).deriv.deriv.continuousAt.tendsto.comp
      (continuous_snd.tendsto (q,w))
  exact hc.tendsto.congr_uniformity hconv

structure Family (q : Pair) (z : ℝ) (p A : Pair → ℂ → ℂ) : Prop where
  reg : ∀ᶠ x : Pair × ℂ in 𝓝 (q,(z:ℂ)),
    ContinuousAt (Function.uncurry p) x ∧ AnalyticAt ℂ (p x.1) x.2
  amp : ContinuousAt (Function.uncurry A) (q,(z:ℂ))
  ne : A q z ≠ 0
  real_eq : ∀ᶠ x : Pair × ℝ in 𝓝 (q,z), p x.1 x.2 = (pressure x.1.2 x.1.1 x.2 : ℂ)
  est : ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ᶠ x : Pair × ℂ in 𝓝 (q,(z:ℂ)), ∀ n : ℕ, 0 < n →
    ‖prefactor x.1.2 x.1.1 (p x.1) n x.2 - A x.1 x.2‖ ≤ C * Real.exp (-γ*n)

private theorem amp_cont {u : RealParams} {t : Operator → ℂ} {P : Operator → Operator}
    (h : Branch u t P) :
    ContinuousAt (fun q : Mixed => amplitude t P q.1 q.2) (toMixed u) := by
  have ht : ContinuousAt (fun q : Mixed => t (pairStep q.1 q.2)) (toMixed u) :=
    h.root.continuousAt.tendsto.comp (step_at u)
  have hP : ContinuousAt (fun q : Mixed => P (pairStep q.1 q.2)) (toMixed u) :=
    h.projection.continuousAt.tendsto.comp (step_at u)
  have hL : ContinuousAt (fun q : Mixed => pairLeft q.2) (toMixed u) :=
    (analytic_pairLeft _).continuousAt.comp continuous_snd.continuousAt
  exact (ht.inv₀ h.near.self_of_nhds.1).mul (hL.clm_apply (hP.clm_apply continuousAt_const))

private theorem press_cont {u : RealParams} {t : Operator → ℂ} {P : Operator → Operator}
    (h : Branch u t P) : ∀ᶠ v : Mixed in 𝓝 (toMixed u),
      ContinuousAt (fun q : Mixed => branchPressure t q.1 q.2) v := by
  have he : t (Propagation.transfer (point u)) ∈ Complex.slitPlane := by
    rw [h.center]
    exact Or.inl (lambda_pos _ _ _)
  have ht : ContinuousAt (fun q : Mixed => t (pairStep q.1 q.2)) (toMixed u) :=
    h.root.continuousAt.tendsto.comp (step_at u)
  have hS : Continuous (fun x : Mixed => pairStep x.1 x.2) := by
    change Continuous (Propagation.transfer ∘ toComplex)
    exact continuous_transfer.comp (show Continuous toComplex by unfold toComplex; fun_prop)
  filter_upwards [(step_at u).eventually h.root.eventually_analyticAt,
    ht.tendsto.eventually (Complex.isOpen_slitPlane.eventually_mem he)] with v hv hs
  have htv : ContinuousAt (fun q : Mixed => t (pairStep q.1 q.2)) v :=
    hv.continuousAt.tendsto.comp (hS.tendsto v)
  exact (htv.clog hs).sub
    (show ContinuousAt (fun x : Mixed => x.2.2/2) v by fun_prop)

theorem family (q : Pair) (z : ℝ) : ∃ p A, Family q z p A := by
  let u : RealParams := (q.1,q.2,z)
  obtain ⟨t,P,h⟩ := op_branch u
  let p (r : Pair) (w : ℂ) := branchPressure t r.1 (r.2,w)
  let A (r : Pair) (w : ℂ) := amplitude t P r.1 (r.2,w)
  let m (x : Pair × ℂ) : Mixed := (x.1.1,x.1.2,x.2)
  have hc : Continuous m := by unfold m; fun_prop
  have hm : Tendsto m (𝓝 (q,(z:ℂ))) (𝓝 (toMixed u)) := hc.tendsto _
  have ha : ContinuousAt (Function.uncurry A) (q,(z:ℂ)) := by
    change ContinuousAt ((fun q : Mixed => amplitude t P q.1 q.2) ∘ m) (q,(z:ℂ))
    exact (amp_cont h).tendsto.comp hm
  have hn : A q z ≠ 0 := by
    change amplitude t P u.1 (toMixed u).2 ≠ 0
    exact (regular h).self_of_nhds.2.2
  refine ⟨p,A,?_,ha,hn,?_,?_⟩
  · filter_upwards [hm.eventually (regular h),hm.eventually (press_cont h)] with x hx hr
    refine ⟨?_,?_⟩
    · change ContinuousAt ((fun q : Mixed => branchPressure t q.1 q.2) ∘ m) x
      exact hr.tendsto.comp (hc.tendsto x)
    have hk : AnalyticAt ℂ (branchPressure t x.1.1) (x.1.2,x.2) := hx.1
    change AnalyticAt ℂ (branchPressure t x.1.1 ∘ (fun w : ℂ => ((x.1.2:ℂ),w))) x.2
    exact hk.comp_of_eq
      (show AnalyticAt ℂ (fun w : ℂ => ((x.1.2:ℂ),w)) x.2 by fun_prop) rfl
  · let m' (r : Pair × ℝ) : RealParams := (r.1.1,r.1.2,r.2)
    have hm' : Tendsto m' (𝓝 (q,z)) (𝓝 u) :=
      (show Continuous m' by unfold m'; fun_prop).tendsto _
    exact hm'.eventually (pressure_real h)
  obtain ⟨C,γ,hC,hγ,herr⟩ := uniform_error h
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [hm.eventually herr] with x hx n hn'
  unfold prefactor
  rw [← pairTrace_real _ _ _ hn']
  exact hx n hn'

theorem Family.extensions (h : Family q z p A) :
    ∀ᶠ x : Pair × ℝ in 𝓝 (q,z),
      deriv (p x.1) x.2 = ((deriv (pressure x.1.2 x.1.1) x.2 : ℝ) : ℂ) ∧
      deriv (deriv (p x.1)) x.2 = ((deriv (deriv (pressure x.1.2 x.1.1)) x.2 : ℝ) : ℂ) := by
  have hc : Continuous (fun x : Pair × ℝ => (x.1,(x.2:ℂ))) := by fun_prop
  filter_upwards [h.real_eq.eventually_nhds,(hc.tendsto (q,z)).eventually h.reg]
    with x hx ha
  have hi : Tendsto (fun y : ℝ => (x.1,y)) (𝓝 x.2) (𝓝 x) :=
    (show Continuous (fun y : ℝ => (x.1,y)) by fun_prop).tendsto _
  have hd := deriv_extension (f:=p x.1) (g:=pressure x.1.2 x.1.1)
    (z:=x.2) ha.2 (hi.eventually hx)
  exact ⟨hd.self_of_nhds,(deriv_extension ha.2.deriv hd).self_of_nhds⟩

theorem Family.curvature (h : Family q z p A) :
    Tendsto (fun x : Pair × ℂ => deriv (deriv (p x.1)) x.2) (𝓝 (q,(z:ℂ)))
      (𝓝 ((deriv (deriv (pressure q.2 q.1)) z : ℝ) : ℂ)) := by
  rw [← h.extensions.self_of_nhds.2]
  exact continuous_deriv₂ h.reg

#print axioms family
#print axioms Family.curvature
end XXZ.AnnalsGibbs.Original.Uniform
end
