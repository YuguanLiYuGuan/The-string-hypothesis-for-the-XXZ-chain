import XXZ.PhaseFourSiteResponse
import XXZ.PhaseThreeFreeExclusion
import XXZ.FcSiteAnalyticDense
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Resolve §4. Vanishing of the Laurent coefficients, first on the
imaginary site locus and then in the independent site directions.
Only the first derivative in the site coefficients is needed. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Free.Reflection Orbit Chart Auxiliary

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {n k : ℕ} {α : ℂ} {F : ℂ × Values n 0 → V}
  {p : Shifts (2*n) → ℂ}

def direction (F : ℂ × Values n 0 → V) (v : ℂ × Values n 0) (x : ℂ × Values n 0) :=
  fderiv ℂ F x v

theorem direction_analytic {x : ℂ × Values n 0} (h : AnalyticAt ℂ F x)
    (v : ℂ × Values n 0) : AnalyticAt ℂ (direction F v) x :=
  ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp h.fderiv

theorem direction_fderiv {x : ℂ × Values n 0} (h : AnalyticAt ℂ F x)
    (v w : ℂ × Values n 0) :
    direction (direction F v) w x = fderiv ℂ (fderiv ℂ F) x w v := by
  have hd := (ContinuousLinearMap.apply ℂ V v).hasFDerivAt.comp x
    h.fderiv.differentiableAt.hasFDerivAt
  exact DFunLike.congr_fun hd.fderiv w

omit [FiniteDimensional ℂ V] in
theorem direction_deriv {z : ℂ} {y : Values n 0} (h : AnalyticAt ℂ F (z,y)) :
    deriv (fun w => F (w,y)) z = direction F (1,0) (z,y) := by
  have ht : HasDerivAt (fun w : ℂ => (w,y)) (1,0) z :=
    (hasDerivAt_id' z).prodMk (hasDerivAt_const z y)
  exact (h.differentiableAt.hasFDerivAt.comp_hasDerivAt z ht).deriv

theorem direction_commute {z : ℂ} {y : Values n 0} (h : AnalyticAt ℂ F (z,y))
    (v : Values n 0) :
    deriv (fun w => direction F (0,v) (w,y)) z = direction (direction F (1,0)) (0,v) (z,y) := by
  rw [direction_deriv (direction_analytic h _),direction_fderiv h,direction_fderiv h]
  exact (h.contDiffAt.isSymmSndFDerivAt_of_omega _ _)

theorem outside_sites {f : Values n 0 → V} (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0)
    (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (hz : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → f (fcSiteCoordinates n θ) = 0) :
    ∀ᶠ y in 𝓝 0, f y = 0 := by
  have hg : AnalyticAt ℂ (fun θ => f (fcSiteCoordinates n θ)) 0 :=
    hf.comp_of_eq (fcSiteCoordinates_analyticAt n _) (fcSiteCoordinates_zero _)
  have he := outside_zero hg hp hn hz
  filter_upwards [fcSiteCoordinates_image_mem_nhds n he] with y hy
  obtain ⟨θ,hθ,rfl⟩ := hy
  exact hθ

theorem site_order (hF : AnalyticAt ℂ F (α,0)) (hp : AnalyticAt ℂ p 0)
    (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (h : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,fcSiteCoordinates n θ)) α)
    (v : Values n 0) :
    (k : ℕ∞) ≤ analyticOrderAt (fun z => direction F (0,v) (z,0)) α := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have he : ∀ᶠ y in 𝓝 0, F (α,y) = 0 := by
      apply outside_sites (f:=fun y => F (α,y)) (hF.comp (f:=fun y => (α,y))
        (analyticAt_const.prod analyticAt_id)) hp hn
      filter_upwards [h] with θ hθ hi hn'
      exact apply_eq_zero_of_analyticOrderAt_ne_zero (f:=fun z => F (z,fcSiteCoordinates n θ)) (z₀:=α)
        (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) (hθ hi hn')))
    have hd : direction F (0,v) (α,0) = 0 := by
      have h0 : HasFDerivAt (𝕜:=ℂ) (fun y => F (α,y)) 0 0 :=
        (hasFDerivAt_const (0 : V) (0 : Values n 0)).congr_of_eventuallyEq he
      have hh := (Jac.partial_has hF).unique h0
      exact DFunLike.congr_fun hh v
    have ha : AnalyticAt ℂ (fun z => direction F (0,v) (z,0)) α :=
      (direction_analytic hF (0,v)).comp (f:=fun z => (z,(0:Values n 0)))
      (analyticAt_id.prod analyticAt_const)
    rw [Nat.cast_succ,←analyticOrderAt_deriv_ge_iff ha hd]
    have hs : deriv (fun z => direction F (0,v) (z,0)) =ᶠ[𝓝 α]
        (fun z => direction (direction F (1,0)) (0,v) (z,0)) := by
      have ht : Tendsto (fun z => (z,(0 : Values n 0))) (𝓝 α) (𝓝 (α,0)) :=
        tendsto_id.prodMk_nhds tendsto_const_nhds
      filter_upwards [ht.eventually hF.eventually_analyticAt] with z hz
      exact direction_commute hz v
    rw [analyticOrderAt_congr hs]
    apply ih (direction_analytic hF (1,0))
    have ht : Tendsto (fun θ => (α,fcSiteCoordinates n θ)) (𝓝 0) (𝓝 (α,0)) := by
      simpa only [fcSiteCoordinates_zero] using
        (tendsto_const_nhds (x:=α)).prodMk_nhds (fcSiteCoordinates_analyticAt n 0).continuousAt.tendsto
    filter_upwards [h,ht.eventually hF.eventually_analyticAt] with θ hθ hθ' hi hn'
    let y := fcSiteCoordinates n θ
    have hu : Tendsto (fun z => (z,y)) (𝓝 α) (𝓝 (α,y)) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    have he' : deriv (fun z => F (z,y)) =ᶠ[𝓝 α] (fun z => direction F (1,0) (z,y)) := by
      filter_upwards [hu.eventually hθ'.eventually_analyticAt] with z hz
      exact direction_deriv hz
    have hh := hθ hi hn'
    have h0 : F (α,y) = 0 := apply_eq_zero_of_analyticOrderAt_ne_zero (f:=fun z => F (z,y)) (z₀:=α)
      (ne_of_gt (lt_of_lt_of_le (by exact_mod_cast Nat.succ_pos k) hh))
    have hA : AnalyticAt ℂ (fun z => F (z,y)) α :=
      hθ'.comp (f:=fun z => (z,y)) (analyticAt_id.prod analyticAt_const)
    rw [←analyticOrderAt_congr he',analyticOrderAt_deriv_ge_iff hA h0,←Nat.cast_succ]
    exact hh

end XXZ.Step61.Site

end

/-! For each fixed generic imaginary site tuple, one convergent
subsequence of the scaled operators rules out a negative Laurent
coefficient. Apply the preceding argument to their site derivatives. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Free.Reflection Orbit Chart Auxiliary

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {k n : ℕ} {α : ℂ} {F M : ℂ × Values n 0 → V}

omit [FiniteDimensional ℂ V] in
theorem order_subsequence {f : ℂ → V} (hf : AnalyticAt ℂ f α) {z : ℕ → ℂ}
    (hz : Tendsto z atTop (𝓝[≠] α)) {x : ℕ → V} {a : V} (hx : Tendsto x atTop (𝓝 a))
    (he : ∀ᶠ i in atTop, f (z i) = (z i - α)^k • x i) :
    (k : ℕ∞) ≤ analyticOrderAt f α := by
  by_contra! h
  have ht : analyticOrderAt f α ≠ ⊤ := (h.trans_le le_top).ne
  let j := analyticOrderNatAt f α
  have hj : analyticOrderAt f α = j := (Nat.cast_analyticOrderNatAt ht).symm
  have hjk : j < k := by rw [hj] at h;exact_mod_cast h
  obtain ⟨g,hg,hg₀,hg'⟩ := hf.analyticOrderAt_eq_natCast.mp hj
  have hz' := hz.mono_right nhdsWithin_le_nhds
  have ht' : Tendsto (fun i => (z i-α)^(k-j) • x i) atTop (𝓝 0) := by
    simpa only [sub_self,zero_pow (Nat.sub_ne_zero_of_lt hjk),zero_smul] using
      (((hz'.sub_const α).pow (k-j)).smul hx)
  apply hg₀
  apply tendsto_nhds_unique_of_eventuallyEq (hg.continuousAt.tendsto.comp hz') ht'
  filter_upwards [he,hz'.eventually hg',hz.eventually self_mem_nhdsWithin] with i hi hi' hz₁
  apply smul_right_injective _ (pow_ne_zero j (sub_ne_zero.mpr (show z i ≠ α from hz₁)))
  change (z i - α)^j • g (z i) = (z i - α)^j • ((z i - α)^(k-j) • x i)
  rw [smul_smul,←pow_add,Nat.add_sub_of_le hjk.le]
  exact hi'.symm.trans hi

def NoPole (α : ℂ) (M : ℂ × Values n 0 → V) :=
  ∃ (k : ℕ) (F : ℂ × Values n 0 → V) (p : Shifts (2*n) → ℂ),
    AnalyticAt ℂ F (α,0) ∧
    (∀ᶠ x in 𝓝 (α,(0 : Values n 0)), x.1 ≠ α → F x = (x.1-α)^k • M x) ∧
    AnalyticAt ℂ p 0 ∧ (∃ᶠ θ in 𝓝 0, p θ ≠ 0) ∧
    ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 → ∃ z : ℕ → ℂ,
      Tendsto z atTop (𝓝[≠] α) ∧ ∃ a : V,
      Tendsto (fun i => M (z i,fcSiteCoordinates n θ)) atTop (𝓝 a)

theorem NoPole.response (h : NoPole α M) (v : Values n 0) :
    ∃ e : ℂ → V, AnalyticAt ℂ e α ∧ ∀ᶠ z in 𝓝[≠] α,
      DifferentiableAt ℂ (fun y => M (z,y)) 0 ∧ fderiv ℂ (fun y => M (z,y)) 0 v = e z := by
  obtain ⟨k,F,p,hF,he,hp,hn,hb⟩ := h
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp he
  have ho : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,fcSiteCoordinates n θ)) α := by
    have ht : Tendsto (fcSiteCoordinates n) (𝓝 0) (𝓝 0) := by
      simpa only [fcSiteCoordinates_zero] using (fcSiteCoordinates_analyticAt n 0).continuousAt.tendsto
    have ht' : Tendsto (fun θ => (α,fcSiteCoordinates n θ)) (𝓝 0) (𝓝 (α,0)) :=
      tendsto_const_nhds.prodMk_nhds ht
    filter_upwards [hb,ht hW,ht'.eventually hF.eventually_analyticAt] with θ hb' hθ ha hi hh
    obtain ⟨z,hz,a,hx⟩ := hb' hi hh
    have ha' : AnalyticAt ℂ (fun w => F (w,fcSiteCoordinates n θ)) α :=
      ha.comp (f:=fun w => (w,fcSiteCoordinates n θ)) (analyticAt_id.prod analyticAt_const)
    apply order_subsequence ha' hz hx
    filter_upwards [hz.mono_right nhdsWithin_le_nhds hU,hz.eventually self_mem_nhdsWithin]
      with i hi hu
    exact huw (show (z i,fcSiteCoordinates n θ) ∈ U ×ˢ W from ⟨hi,hθ⟩) hu
  have hd : AnalyticAt ℂ (fun z => direction F (0,v) (z,0)) α :=
    (direction_analytic hF (0,v)).comp (f:=fun z => (z,(0:Values n 0)))
      (analyticAt_id.prod analyticAt_const)
  obtain ⟨e,he',hde⟩ := (natCast_le_analyticOrderAt hd).mp (site_order hF hp hn ho v)
  refine ⟨e,he',?_⟩
  have ht : Tendsto (fun z => (z,(0 : Values n 0))) (𝓝 α) (𝓝 (α,0)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  filter_upwards [hde.filter_mono nhdsWithin_le_nhds,ht.eventually
    hF.eventually_analyticAt |>.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds hU,self_mem_nhdsWithin] with z hz hf hu hz'
  have hn' := pow_ne_zero k (sub_ne_zero.mpr (show z ≠ α from hz'))
  have hM : (fun y => M (z,y)) =ᶠ[𝓝 0] (z-α)⁻¹ ^ k • (fun y => F (z,y)) := by
    filter_upwards [hW] with y hy
    have h' : F (z,y) = (z-α)^k • M (z,y) := huw (show (z,y) ∈ U ×ˢ W from ⟨hu,hy⟩) hz'
    rw [Pi.smul_apply,h',inv_pow,inv_smul_smul₀ hn']
  have hh := ((Jac.partial_has hf).const_smul ((z-α)⁻¹ ^ k)).congr_of_eventuallyEq hM
  refine ⟨hh.differentiableAt,?_⟩
  rw [hh.fderiv,_root_.smul_apply]
  change (z-α)⁻¹ ^ k • direction F (0,v) (z,0) = _
  rw [hz,inv_pow,inv_smul_smul₀ hn']

end XXZ.Step61.Site

end

/-! The necessary regularity in the site directions follows from
finite poles and subsequential bounds at generic imaginary shifts. -/
noncomputable section
open Polynomial Complex Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Fixed.Comparison

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

structure MatrixFamily (m d : ℕ) (H : ℂ → Sq n ℂ)
    (A B : Word n → ℂ → ℂ[X]) (M : ℂ × Values n 0 → Var n 0 → Sq n ℂ) : Prop where
  extension : ∀ j, NoPole (angle d m) (fun p => M p j)
  homogeneous : ∀ᶠ z in 𝓝[≠] angle d m, M (z,0) = siteMatrix H A B z
  equation : ∀ᶠ z in 𝓝[≠] angle d m, ∀ᶠ y in 𝓝 (0 : Values n 0), ∀ j,
    (expressions n (cosh z) j).matrix (scaleMatrix n (δ m z)⁻¹ (M (z,y))) =
      y j • (1 : Sq n ℂ)

variable {M : ℂ × Values n 0 → Var n 0 → Sq n ℂ}

theorem MatrixFamily.directions (h : MatrixFamily m d H A B M)
    (hp : PhysicalFrame (center d m) U H) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) : SiteVariation n m d (A i) (B i) := by
  apply Responses.directions (M:=M) _ h.homogeneous h.equation hp hm hd i
  intro v j
  obtain ⟨e,he,hh⟩ := (h.extension j).response v
  exact ⟨e,he.differentiableAt,hh⟩

end XXZ.Step61.Site

end


