import XXZ.PhaseFourSitePhysical
import XXZ.FcJetDirection

/-! Resolve §4. Mixed derivatives of a cleared numerator. The
Taylor coefficient in an ordered site curve is analytic after
the common pole in η is removed. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site
open Step37 Step60.Free.Reflection

variable {E V : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  {α : ℂ} {k l : ℕ}

def D (v : E) (F : E → V) (x : E) := fderiv ℂ F x v

theorem analytic_D {F : E → V} {x : E} (ha : AnalyticAt ℂ F x) (v : E) :
    AnalyticAt ℂ (D v F) x :=
  ((ContinuousLinearMap.apply ℂ V v).analyticAt _).comp ha.fderiv

theorem D_commute {F : E → V} {x : E} (h : AnalyticAt ℂ F x) (v w : E) :
    D w (D v F) x = D v (D w F) x := by
  have he (a b : E) : D b (D a F) x = fderiv ℂ (fderiv ℂ F) x b a :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℂ V a).hasFDerivAt.comp x
      h.fderiv.differentiableAt.hasFDerivAt).fderiv b
  rw [he,he]
  exact h.contDiffAt.isSymmSndFDerivAt_of_omega _ _

def Z (k : ℕ) (F : ℂ × E → V) (p : ℂ × E) :=
  iteratedDeriv k (fun z => F (z,p.2)) p.1

omit [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace V] in
theorem Z_zero (F : ℂ × E → V) : Z 0 F = F := by
  funext p
  rw [Z,iteratedDeriv_zero]

omit [CompleteSpace V] in
theorem Z_succ (k : ℕ) (F : ℂ × E → V) (p : ℂ × E) (h : DifferentiableAt ℂ (Z k F) p) :
    Z (k+1) F p = D (1,0) (Z k F) p := by
  have hp : HasDerivAt (fun z : ℂ => (z,p.2)) (1,0) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
  rw [Z,iteratedDeriv_succ]
  exact (h.hasFDerivAt.comp_hasDerivAt _ hp).deriv
theorem analytic_Z {F : ℂ × E → V} {p : ℂ × E} (h : AnalyticAt ℂ F p) (k : ℕ) :
    AnalyticAt ℂ (Z k F) p := by
  induction k with
  | zero => rwa [Z_zero]
  | succ k ih =>
    apply (analytic_D ih (1,0)).congr
    filter_upwards [ih.eventually_analyticAt] with q hq
    exact (Z_succ k F q hq.differentiableAt).symm

theorem Z_commute {F : ℂ × E → V} {p : ℂ × E} (h : AnalyticAt ℂ F p)
    (v : ℂ × E) (k : ℕ) : Z k (D v F) p = D v (Z k F) p := by
  induction k generalizing p with
  | zero => rw [Z_zero,Z_zero]
  | succ k ih =>
    have he : Z k (D v F) =ᶠ[𝓝 p] D v (Z k F) :=
      h.eventually_analyticAt.mono fun _ hq => ih hq
    have hf : Z (k+1) F =ᶠ[𝓝 p] D (1,0) (Z k F) :=
      (analytic_Z h k).eventually_analyticAt.mono fun q hq =>
        Z_succ k F q hq.differentiableAt
    rw [Z_succ k (D v F) p (analytic_Z (analytic_D h v) k).differentiableAt]
    unfold D at *
    rw [he.fderiv_eq,hf.fderiv_eq]
    exact D_commute (analytic_Z h k) v (1,0)

theorem shifts_order {n : ℕ} {F : ℂ × Shifts n → V} {p : Shifts n → ℂ}
    (hF : AnalyticAt ℂ F (α,0)) (hp : AnalyticAt ℂ p 0)
    (hn : ∃ᶠ θ in 𝓝 0, p θ ≠ 0)
    (h : ∀ᶠ θ in 𝓝 0, Imaginary θ → p θ ≠ 0 →
      (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,θ)) α) :
    ∀ᶠ θ in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,θ)) α := by
  have ht : Tendsto (fun θ => (α,θ)) (𝓝 (0:Shifts n)) (𝓝 (α,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  have hs := ht.eventually hF.eventually_analyticAt
  have ha (θ : Shifts n) (hθ : AnalyticAt ℂ F (α,θ)) :
      AnalyticAt ℂ (fun z => F (z,θ)) α :=
    hθ.comp (f:=fun z => (z,θ)) (analyticAt_id.prod analyticAt_const)
  have he (i : Fin k) : ∀ᶠ θ in 𝓝 0, Z i.val F (α,θ) = 0 := by
    apply outside_zero ((analytic_Z hF i.val).comp (f:=fun θ => (α,θ))
      (analyticAt_const.prod analyticAt_id)) hp hn
    filter_upwards [h,hs] with θ hθ h₁ h₂ h₃
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha θ h₁)).mp
      (hθ h₂ h₃) i.val i.isLt
  filter_upwards [hs,eventually_all.mpr he] with θ hs' he'
  exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (ha θ hs')).mpr
    (fun i hi => he' ⟨i,hi⟩)

theorem slope_order {F : ℂ × ℂ → V} (hF : AnalyticAt ℂ F (α,0))
    (h : ∀ᶠ t in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,t)) α) :
    ∀ᶠ t in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => D (0,1) F (z,t)) α := by
  have ht : Tendsto (fun t => (α,t)) (𝓝 (0:ℂ)) (𝓝 (α,0)) :=
    tendsto_const_nhds.prodMk_nhds tendsto_id
  filter_upwards [ht.eventually hF.eventually_analyticAt,eventually_eventually_nhds.mpr h]
    with t ht' h'
  have ha : AnalyticAt ℂ (fun z => D (0,1) F (z,t)) α :=
    (analytic_D ht' _).comp (f:=fun z => (z,t)) (analyticAt_id.prod analyticAt_const)
  apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr
  intro i hi
  change Z i (D (0,1) F) (α,t) = 0
  rw [Z_commute ht']
  have he : (fun s => Z i F (α,s)) =ᶠ[𝓝 t] (fun _ => 0) := by
    have hu : Tendsto (fun s => (α,s)) (𝓝 t) (𝓝 (α,t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h',hu.eventually ht'.eventually_analyticAt] with s hs hs'
    have hf : AnalyticAt ℂ (fun z => F (z,s)) α :=
      hs'.comp (f:=fun z => (z,s)) (analyticAt_id.prod analyticAt_const)
    exact (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf).mp hs i hi
  have hu : HasDerivAt (fun s => (α,s)) (0,1) t :=
    (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
  exact ((analytic_Z ht' i).differentiableAt.hasFDerivAt.comp_hasDerivAt _ hu).unique
    ((hasDerivAt_const t (0:V)).congr_of_eventuallyEq he)

end XXZ.Step61.Site

end

/-! Taylor coefficients at t = 0 for a varying η. -/
noncomputable section
open Complex Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {α : ℂ} {F : ℂ × ℂ → V} {k l : ℕ}

def Y (k : ℕ) (F : ℂ × ℂ → V) (p : ℂ × ℂ) := iteratedDeriv k (fun t => F (p.1,t)) p.2

theorem analytic_Y {p : ℂ × ℂ} (ha : AnalyticAt ℂ F p) (k : ℕ) : AnalyticAt ℂ (Y k F) p :=
  (analytic_Z (ha.comp (f:=Prod.swap) (x:=p.swap) (analyticAt_snd.prod analyticAt_fst)) k).comp
    (f:=Prod.swap) (analyticAt_snd.prod analyticAt_fst)

theorem coeff_order (hF : AnalyticAt ℂ F (α,0))
    (h : ∀ᶠ t in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,t)) α) (l : ℕ) :
    ∀ᶠ t in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => Y l F (z,t)) α := by
  induction l with
  | zero => simpa only [Y,iteratedDeriv_zero] using h
  | succ l ih =>
    have hp := (analytic_Y hF l).eventually_analyticAt
    rw [nhds_prod_eq] at hp
    obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp hp
    filter_upwards [slope_order (analytic_Y hF l) ih,hW] with t ht hw
    refine le_trans ht (le_of_eq (analyticOrderAt_congr ?_).symm)
    filter_upwards [hU] with z hz
    have hh : HasDerivAt (fun t => (z,t)) (0,1) t :=
      (hasDerivAt_const _ _).prodMk (hasDerivAt_id' t)
    have ha : AnalyticAt ℂ (Y l F) (z,t) := huw (show (z,t) ∈ U ×ˢ W from ⟨hz,hw⟩)
    rw [Y,iteratedDeriv_succ]
    exact (ha.differentiableAt.hasFDerivAt.comp_hasDerivAt _ hh).deriv

def term (l : ℕ) (F : ℂ × ℂ → V) (z : ℂ) :=
  (l.factorial : ℂ)⁻¹ • Y l F (z,0)

theorem term_analytic (h : AnalyticAt ℂ F (α,0)) (l : ℕ) : AnalyticAt ℂ (term l F) α :=
  analyticAt_const.smul ((analytic_Y h l).comp (f:=fun z => (z,(0:ℂ)))
    (analyticAt_id.prod analyticAt_const))

omit [CompleteSpace V] in
theorem split_one {A : ℂ → V} (h : AnalyticAt ℂ A 0) (hz : A 0 = 0) :
    ∃ B : ℂ → V, AnalyticAt ℂ B 0 ∧ ∀ t : ℂ, A t = t • B t := by
  refine ⟨dslope A 0, ?_, fun t => ?_⟩
  · obtain ⟨p,hp⟩ := h
    exact hp.dslope_fslope.analyticAt
  simpa only [sub_zero,hz] using (sub_smul_dslope A 0 t).symm

theorem term_of_factor {z : ℂ} (hf : AnalyticAt ℂ (fun t => F (z,t)) 0)
    {B : ℂ → V} (hb : AnalyticAt ℂ B 0) (he : ∀ t, F (z,t) = (t^l) • B t) :
    term l F z = B 0 := by
  let g := fun t : ℂ => t^l • B 0
  have hg : AnalyticAt ℂ g 0 := (analyticAt_id.pow l).smul analyticAt_const
  obtain ⟨R,hR,e⟩ := split_one (hb.sub (analyticAt_const (v:=B 0))) (by simp)
  have ha : AnalyticAt ℂ (fun t => F (z,t)-g t) 0 := hf.sub hg
  have ho : ((l+1 : ℕ) : ℕ∞) ≤ analyticOrderAt (fun t => F (z,t)-g t) 0 := by
    refine (natCast_le_analyticOrderAt ha).mpr ⟨R,hR,Eventually.of_forall fun t => ?_⟩
    have he' : B t - B 0 = t • R t := e t
    rw [he,sub_zero,pow_succ,mul_smul,←he',smul_sub]
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp ho l (by omega)
  rw [iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt] at hz
  rw [term,Y,sub_eq_zero.mp hz]
  unfold g
  have ht : ContDiffAt ℂ (l : ℕ) (fun t : ℂ => t^l) 0 := by fun_prop
  rw [iteratedDeriv_smul_const ht,iteratedDeriv_fun_pow_zero,ite_eq_left rfl,
    inv_smul_smul₀ (by exact_mod_cast Nat.factorial_ne_zero l)]

def Cleared (α : ℂ) (M : ℂ × ℂ → V) :=
  ∃ (k : ℕ) (F : ℂ × ℂ → V), AnalyticAt ℂ F (α,0) ∧
    (∀ᶠ x in 𝓝 (α,(0:ℂ)), x.1 ≠ α → F x = (x.1-α)^k • M x) ∧
      ∀ᶠ t in 𝓝 0, (k : ℕ∞) ≤ analyticOrderAt (fun z => F (z,t)) α

theorem Cleared.term {M : ℂ × ℂ → V} (h : Cleared α M) (l : ℕ) :
    ∃ e : ℂ → V, AnalyticAt ℂ e α ∧ ∀ᶠ z in 𝓝[≠] α, Site.term l M z = e z := by
  obtain ⟨k,F,hF,he,ho⟩ := h
  have hh := (coeff_order hF ho l).self_of_nhds
  have ha : AnalyticAt ℂ (fun z => Y l F (z,0)) α :=
    (analytic_Y hF l).comp (f:=fun z => (z,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
  obtain ⟨g,hg,he'⟩ := (natCast_le_analyticOrderAt ha).mp hh
  refine ⟨fun z => (l.factorial:ℂ)⁻¹ • g z,analyticAt_const.smul hg,?_⟩
  rw [nhds_prod_eq] at he
  obtain ⟨U,hU,W,hW,huw⟩ := mem_prod_iff.mp he
  filter_upwards [he'.filter_mono nhdsWithin_le_nhds,mem_nhdsWithin_of_mem_nhds hU,
    self_mem_nhdsWithin] with z hz hu hn
  have he'' : (fun t => M (z,t)) =ᶠ[𝓝 0] (fun t => ((z-α)^k)⁻¹ • F (z,t)) := by
    filter_upwards [hW] with t ht
    have h' : F (z,t) = (z-α)^k • M (z,t) := huw (show (z,t) ∈ U ×ˢ W from ⟨hu,ht⟩) hn
    rw [h',inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ α from hn)))]
  unfold Site.term Y
  rw [(he''.iteratedDeriv l).eq_of_nhds,iteratedDeriv_fun_const_smul_field]
  change _ • (((z-α)^k)⁻¹ • Y l F (z,0)) = _
  rw [hz,inv_smul_smul₀ (pow_ne_zero _ (sub_ne_zero.mpr (show z ≠ α from hn)))]

end XXZ.Step61.Site

end

