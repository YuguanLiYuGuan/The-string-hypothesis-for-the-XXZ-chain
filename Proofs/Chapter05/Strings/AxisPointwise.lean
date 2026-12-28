import StringsIX.AxisDiagonal
import StringsIX.AxisMotion

/-! At singular evaluations the matrix identity still holds, as does
the equation obtained by multiplying by Q. To divide back, only Q on
the specified line at w-it needs to be nonzero. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 300000
namespace Model
variable (c : Model) {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem punctured_regular (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i, (c.slide z).RegularAt (a i) (c.slide z).w := by
  have hn (i : c.Site) (d : ℂ) : ∀ᶠ z in 𝓝[≠] (0:ℂ), c.poly (a i) (c.w+z+d) ≠ 0 := by
    have ha : AnalyticOnNhd ℂ (fun z => c.poly (a i) (c.w+z+d)) Set.univ := by
      intro z _
      exact (c.a_poly _ (c.w+z+d)).comp (f:=fun z => c.w+z+d) (by fun_prop)
    have he : ¬ Set.EqOn (fun z => c.poly (a i) (c.w+z+d)) 0 Set.univ := by
      intro h
      apply (hf i).2.1
      rw [c.poly_eval]
      funext u
      have h' := h (Set.mem_univ (u-d-c.w))
      change c.poly (a i) (c.w+(u-d-c.w)+d) = 0 at h'
      rw [show c.w+(u-d-c.w)+d = u by ring] at h'
      exact h'
    have hh := (ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ).resolve_left he
    exact (eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp hh 0
      (Set.mem_univ _)).mono fun _ h => h (Set.mem_univ _)
  have h (i) (j : Fin (c.s+2)) := hn i ((2*(j.val:ℂ)-1)*(I*c.t))
  filter_upwards [c.good.filter_mono nhdsWithin_le_nhds,
    eventually_all.mpr fun i => eventually_all.mpr (h i)] with z hz hh i j hj
  change j ≤ c.s+1 at hj
  change c.poly (a i) (c.center z + (2*(j:ℂ)-1)*(I*c.t)) ≠ 0
  rw [hz]
  exact hh i ⟨j,by omega⟩

theorem punctured (hf : AtAngle c.per c.L c.N c.t c.b c.d V f a) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a :=
  (c.punctured_regular hf.fixed).mono fun z h => (c.slide z).axis_at_angle hf h

theorem punctured_selected (S : c.Choice) (hR : Rellich c.Site) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion S.B S.τ S.q := by
  by_cases hn : Nonresonant c.per c.L c.p c.s c.t c.b c.d
  · exact c.punctured (S.chosen.1 hn)
  obtain ⟨B,g,q,hg⟩ := Selection.select_angle (L:=c.L) (M:=c.N) hR c.hn c.per c.b c.d
  exact (c.punctured hg).mono fun z h => h.transfer ((c.slide z).resonance_m hn) S

theorem cont_spec {τ : ℂ → ℂ} (ht : ∀ u, AnalyticAt ℂ τ u) (i n : ℕ) :
    ContinuousAt (fun z => (c.slide z).spec c.t τ 0 i n) 0 := by
  have hx : ContinuousAt c.x 0 := by unfold x; fun_prop
  have h : ContinuousAt (fun z => c.spec c.t τ z i n) 0 := by
    unfold spec
    by_cases hp : c.per
    · simp only [ite_eq_left hp]
      exact (Twisted.spec_analytic c.t c.b c.x0_off ht c.L i n).continuousAt.comp' hx
    simp only [ite_eq_right hp]
    exact ((c.ends c.t).spec_analytic c.x0_off ht c.L i n).continuousAt.comp' hx
  apply h.congr
  filter_upwards [c.good] with z hz
  simp only [spec,slide,ends,x,hz,add_zero]

theorem cont_product {τ : ℂ → ℂ} (ht : ∀ u, AnalyticAt ℂ τ u) :
    ContinuousAt (fun z => (c.slide z).product τ) 0 := by
  simp only [product_spec]
  exact ((c.cont_spec ht 0 c.s).mul (c.cont_spec ht 1 c.s)).div
    ((c.cont_h 0).mul (c.cont_h c.s))
    (mul_ne_zero ((c.slide 0).h_ne 0) ((c.slide 0).h_ne c.s))

theorem at_zero {X : Type} [TopologicalSpace X] [T2Space X] {g h : ℂ → X}
    (hg : ContinuousAt g 0) (hh : ContinuousAt h 0) (he : ∀ᶠ z in 𝓝[≠] (0:ℂ), g z = h z) :
    g 0 = h 0 :=
  tendsto_nhds_unique ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' he)
    (hh.tendsto.mono_left nhdsWithin_le_nhds)

theorem cleared (h : c.Conclusion V f a) (i : c.Site)
    (hn : c.poly (a i) (c.w-I*c.t) ≠ 0) :
    c.poly (a i) (c.w-I*c.t) • (c.op *ᵥ (V i).ofLp) =
      ((1-c.m)*c.product (f i)*deriv (c.poly (a i)) (c.w-I*c.t)) • (V i).ofLp := by
  rw [h.2.1 i,smul_smul,P,mul_left_comm,mul_div_cancel₀ _ hn]

def Pointwise (B : c.Basis) (g : c.Eigenvalues) (q : c.Polys) : Prop :=
  c.M 0 = (1+c.m) • 1 ∧
  (∀ i, c.poly (q i) (c.w-I*c.t) • (c.op *ᵥ (B i).ofLp) =
    ((1-c.m)*c.product (g i)*deriv (c.poly (q i)) (c.w-I*c.t)) • (B i).ofLp) ∧
  (¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d → c.op = 0)

theorem center_zero : c.center 0 = c.w := by simp [center]

theorem at_center (g : ∀ d : Model, d.Mat) : (g (c.slide 0) : c.Mat) = g c := by
  let F : {v : ℂ // v.re ≠ 0} → c.Mat := fun v => g (c.observe v.1 v.2)
  have he : (⟨c.center 0,(c.slide 0).hw⟩ : {v : ℂ // v.re ≠ 0}) = ⟨c.w,c.hw⟩ :=
    Subtype.ext c.center_zero
  exact congrArg F he

theorem M_at_center : ((c.slide 0).M 0 : c.Mat) = c.M 0 :=
  c.at_center (fun d => d.M 0)

theorem op_at_center : ((c.slide 0).op : c.Mat) = c.op :=
  c.at_center (fun d => d.op)

theorem scalar_at_center (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a) :
    c.M 0 = (1+c.m) • 1 := by
  have hr : ContinuousAt (fun z => (1+(c.slide z).m) • (1:c.Mat)) 0 :=
    (continuousAt_const.add c.cont_m).smul continuousAt_const
  have he : ((c.slide 0).M 0 : c.Mat) = (1+(c.slide 0).m) • (1:c.Mat) :=
    at_zero c.cont_M hr (h.mono fun _ hz => hz.1)
  rw [c.M_at_center,show (c.slide 0).m = c.m by rw [slide_zero]] at he
  exact he

theorem resonant_at_center (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a)
    (hn : ¬ Nonresonant c.per c.L c.p c.s c.t c.b c.d) : c.op = 0 := by
  have he : ((c.slide 0).op : c.Mat) = 0 :=
    at_zero c.cont_op (show ContinuousAt (fun _ : ℂ => (0:c.Mat)) 0 from
      continuousAt_const) (h.mono fun z hz => hz.2.2 ((c.slide z).resonance_m hn))
  exact c.op_at_center.symm.trans he

theorem action_limit {ι : Type} [Fintype ι] {A : ℂ → Matrix ι ι ℂ}
    {q p m d : ℂ → ℂ} {X : Matrix ι ι ℂ} {q₀ p₀ m₀ d₀ : ℂ} (y : ι → ℂ)
    (ha : ContinuousAt A 0) (hq : ContinuousAt q 0) (hp : ContinuousAt p 0)
    (hm : ContinuousAt m 0) (hd : ContinuousAt d 0) (h0 : A 0 = X)
    (hq0 : q 0 = q₀) (hp0 : p 0 = p₀) (hm0 : m 0 = m₀) (hd0 : d 0 = d₀)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), q z • (A z *ᵥ y) = ((1-m z)*p z*d z) • y) :
    q₀ • (X *ᵥ y) = ((1-m₀)*p₀*d₀) • y := by
  rw [← h0,← hq0,← hp0,← hm0,← hd0]
  funext l
  have hv : Continuous (fun M : Matrix ι ι ℂ => (M *ᵥ y) l) := by fun_prop
  have hl : ContinuousAt (fun z => q z * (A z *ᵥ y) l) 0 :=
    hq.mul (hv.continuousAt.comp' (f:=A) ha)
  have hr : ContinuousAt (fun z => ((1-m z)*p z*d z) * y l) 0 :=
    (((continuousAt_const.sub hm).mul hp).mul hd).mul continuousAt_const
  exact at_zero hl hr (h.mono fun _ hz => congrFun hz l)

theorem clear_near (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a) (i : c.Site) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), c.poly (a i) (c.center z-I*c.t) •
      (((c.slide z).op : c.Mat) *ᵥ (V i).ofLp) =
      ((1-(c.slide z).m)*(c.slide z).product (f i)*
        deriv (c.poly (a i)) (c.center z-I*c.t)) • (V i).ofLp := by
  filter_upwards [h,c.punctured_regular hf] with z hz hn
  have hq : (c.slide z).poly (a i) ((c.slide z).w-I*(c.slide z).t) ≠ 0 := by
    simpa [sub_eq_add_neg] using hn i 0 (by omega)
  exact (c.slide z).cleared (V:=V) (f:=f) (a:=a) hz i hq

theorem line_at_center (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a) (i : c.Site) :
    c.poly (a i) (c.w-I*c.t) • (c.op *ᵥ (V i).ofLp) =
      ((1-c.m)*c.product (f i)*deriv (c.poly (a i)) (c.w-I*c.t)) • (V i).ofLp := by
  have hu : ContinuousAt (fun z => c.center z-I*c.t) 0 := by
    have ht : ContinuousAt (fun z : ℂ => c.w+z-I*c.t) 0 := by fun_prop
    apply ht.congr
    filter_upwards [c.good] with z hz
    rw [hz]
  have hq := (c.a_poly (a i) (c.center 0-I*c.t)).continuousAt.comp'
    (f:=fun z => c.center z-I*c.t) (x:=(0:ℂ)) hu
  have hd := (c.a_poly (a i) (c.center 0-I*c.t)).deriv.continuousAt.comp'
    (f:=fun z => c.center z-I*c.t) (x:=(0:ℂ)) hu
  have hu0 : c.center 0-I*c.t = c.w-I*c.t := by rw [center_zero]
  have hp0 : (c.slide 0).product (f i) = c.product (f i) := by rw [slide_zero]
  have hm0 : (c.slide 0).m = c.m := by rw [slide_zero]
  exact action_limit (ι:=c.Site) (A:=fun z => (c.slide z).op) (X:=c.op)
    (q:=fun z => c.poly (a i) (c.center z-I*c.t))
    (d:=fun z => deriv (c.poly (a i)) (c.center z-I*c.t))
    (p:=fun z => (c.slide z).product (f i)) (m:=fun z => (c.slide z).m)
    (V i).ofLp c.cont_op hq (c.cont_product (hf.analytic i)) c.cont_m hd c.op_at_center
    (congrArg (c.poly (a i)) hu0) hp0 hm0 (congrArg (deriv (c.poly (a i))) hu0)
    (c.clear_near hf h i)

theorem pointwise (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).Conclusion V f a) : c.Pointwise V f a :=
  ⟨c.scalar_at_center h,c.line_at_center hf h,c.resonant_at_center h⟩

theorem angle_pointwise (h : AtAngle c.per c.L c.N c.t c.b c.d V f a) :
    c.Pointwise V f a :=
  c.pointwise h.fixed (c.punctured h)

theorem selected_pointwise (S : c.Choice) (hR : Rellich c.Site) :
    c.Pointwise S.B S.τ S.q :=
  c.pointwise S.joint (c.punctured_selected S hR)

theorem eigenvalue (h : c.Pointwise V f a) (i : c.Site)
    (hn : c.poly (a i) (c.w-I*c.t) ≠ 0) :
    c.op *ᵥ (V i).ofLp = ((1-c.m)*c.product (f i)*c.P (a i)) • (V i).ofLp := by
  rw [← inv_smul_smul₀ hn (c.op *ᵥ (V i).ofLp),h.2.1 i,smul_smul,P,div_eq_inv_mul,
    mul_left_comm]

#print axioms XXZ.StringsIX.Resonance.Model.angle_pointwise
#print axioms XXZ.StringsIX.Resonance.Model.selected_pointwise
#print axioms XXZ.StringsIX.Resonance.Model.eigenvalue
end Model
end XXZ.StringsIX.Resonance
end
