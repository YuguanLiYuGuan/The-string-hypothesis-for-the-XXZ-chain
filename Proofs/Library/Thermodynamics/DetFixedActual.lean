import XXZ.PhaseFourDetFixedControl

/-! Identify h with the formula in step68_jacobian §2. The derivative
is taken with respect to η, so the linear change to δ divides by δ'. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes.Frame
open Annulus Step37 FcWronskian Step60.Fusion Step61.Chart Step61.Auxiliary Step61.Orbit
  Step65.Orbits.Rational Step65.Det
variable (f : Frame)

def residue := (f.centre.delta⁻¹ • f.centre.D) %ₘ f.R

theorem top_slope {A : ℂ → ℂ[X]} {U : ℂ[X]} {a t : ℂ} {n : ℕ} (hd : PolySlope A a U)
    (h : ∀ᶠ z in 𝓝 a, (A z).natDegree ≤ n ∧ (A z).coeff n=t) :
    U.degree < n := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  rcases hi.eq_or_lt with h'|h'
  · subst i
    exact (hd.coeff n).unique
      ((hasDerivAt_const _ t).congr_of_eventuallyEq (h.mono fun _ hz => hz.2))
  exact coeff_eq_zero_of_natDegree_lt ((hd.bound (h.mono fun _ hz => hz.1)).trans_lt h')

theorem raw_values : ∃ v : Param f.n f.m f.k 0,
    v.2.2=f.centre.delta • f.u.2.2 ∧
    f.U=f.firstMove v+leftMap f.w v.2.2 ∧ f.V=f.nextMove v+rightMap f.w v.2.2 := by
  obtain ⟨v,hv,he⟩ := f.derivative_at
  rw [DMap,α,raw_derivative f.positive f.base.bound] at he
  have ha := top_slope f.du f.first_coeff
  have hb := top_slope f.dv f.second_coeff
  have hu := (degree_add_le _ _).trans_lt (max_lt (f.degree_firstMove v) (left_degree f.w v.2.2))
  have ht := (degree_add_le _ _).trans_lt (max_lt (f.degree_nextMove v) (right_degree f.w v.2.2))
  refine ⟨v,hv,?_,?_⟩
  · ext i
    by_cases hi : i<f.n
    · exact (congrFun he (.inl ⟨i,hi⟩)).symm
    rw [(degree_lt_iff_coeff_zero _ _).mp ha i (not_lt.mp hi),
      (degree_lt_iff_coeff_zero _ _).mp hu i (not_lt.mp hi)]
  ext i
  by_cases hi : i<f.n
  · exact (congrFun he (.inr ⟨i,hi⟩)).symm
  rw [(degree_lt_iff_coeff_zero _ _).mp hb i (not_lt.mp hi),
    (degree_lt_iff_coeff_zero _ _).mp ht i (not_lt.mp hi)]

theorem scale_cancel (t : ℂ) (ht : t ≠ 0) (p q r d a b u v : ℂ[X]) :
    t⁻¹ • (p*(d*q+r*b+t • v) - q*(d*p+r*a+t • u)) - (p*v-q*u) =
      r*(C t⁻¹ * (p*b-q*a)) := by
  simp only [smul_eq_C_mul]
  have hh : C t⁻¹*C t=1 := by rw [←map_mul,inv_mul_cancel₀ ht,map_one]
  linear_combination (p*v-q*u)*hh

set_option maxHeartbeats 550000 in
theorem residue_eq : f.residue=vector f.w f.d f.u %ₘ f.R := by
  obtain ⟨v,hv,hu,ht⟩ := f.raw_values
  have hz : f.centre.delta ≠ 0 := Step61.Site.delta_deriv f.hm f.hd
  have he := congrArg (fun p => p.2.1) f.lift.initial
  change f.u.2.1=f.x.2.1 at he
  apply modByMonic_eq_of_dvd_sub f.centre.monic
  let l := orbitLambda f.m f.d
  refine ⟨C f.centre.delta⁻¹ * (f.centre.p*(rightChange f.d v).comp l -
    f.centre.q*(leftChange v).comp l),?_⟩
  change f.centre.delta⁻¹ • (f.centre.p*f.V-f.centre.q*f.U)-vector f.w f.d f.u=_
  have hc : companion f.d f.u=companion f.d f.x := by
    rw [companion_half f.positive f.base.bound,companion_half f.positive f.base.bound,he]
  rw [hu,ht,hv,map_smul,map_smul,vector,he,hc]
  change f.centre.delta⁻¹ • (f.centre.p*(lower v.1*f.centre.q+
    f.R*(rightChange f.d v).comp l+f.centre.delta • rightMap f.w f.u.2.2) -
    f.centre.q*(lower v.1*f.centre.p+f.R*(leftChange v).comp l+
      f.centre.delta • leftMap f.w f.u.2.2)) -
    (f.centre.p*rightMap f.w f.u.2.2-f.centre.q*leftMap f.w f.u.2.2)=f.R*_
  exact scale_cancel _ hz _ _ _ _ _ _ _ _

theorem chosen_eq : f.chosen=low f.M₀ f.R f.residue := by
  have he := congrArg Prod.fst f.lift.initial
  change f.u.1=f.x.1 at he
  rw [chosen,select,he,residue_eq]
  funext i
  rcases i with j|j
  · exact (congrFun (take_monic f.x.1) j).symm
  rfl

theorem residue_degree : f.residue.degree < f.M₀ := by
  have h := degree_modByMonic_lt (f.centre.delta⁻¹ • f.centre.D) f.centre.monic
  change f.residue.degree < f.R.degree at h
  rw [degree_eq_natDegree (show f.R ≠ 0 from f.centre.monic.ne_zero),f.degree_R] at h
  exact h

theorem residue_bound (hb : f.bounded) (i : ℕ) : ‖f.residue.coeff i‖ ≤ f.selectPrice := by
  by_cases hi : i<f.M₀
  · have he : ‖f.chosen‖ ≤ f.selectPrice :=
      f.select_ball hb f.u (Metric.mem_closedBall_self zero_le_one)
    rw [chosen_eq] at he
    exact (norm_le_pi_norm _ (.inr ⟨i,hi⟩)).trans he
  rw [(degree_lt_iff_coeff_zero _ _).mp f.residue_degree i (not_lt.mp hi),norm_zero]
  exact select_control.nonneg _

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Uniform estimates for the actual homogeneous solutions at a fixed
rational angle. The constants in the exponential budget are uniform
in the branch and the sector. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step65.Orbits
open Step33 Step34 Step37 Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
  Arithmetic Arithmetic.Near
variable {n m d : ℕ} {S : ℝ}

theorem actual_frame (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) (hS : (n:ℝ) ≤ S)
    {O : Mat n} {H : ℂ → FcMat n} {A B : Word n → ℂ → Polynomial ℂ}
    {τ : Word n → ℂ → ℂ → ℂ} (h : Homogeneous n m d O H A B τ)
    (i : Word n) (ha : NodeValues n m d (exp S) (A i) (B i))
    (hb : NodeVariation n m d (exp S) (A i) (B i)) :
    ∃ f : Nodes.Frame, f.n=n ∧ f.m=m ∧ f.d=d ∧ f.scale=S ∧ f.A=A i ∧ f.B=B i ∧
      f.bounded := by
  obtain ⟨v,b,j,hv⟩ := at_node h hm hd
  obtain ⟨k,w,x,hx⟩ := (h.solution i).base hm hd
  obtain ⟨w',hx',hp⟩ := Nodes.projected hm hd hx
  obtain ⟨a,hl⟩ := hx'.rescaled (h.solution i) hm hd
  let f : Nodes.Frame :=
    ⟨n,m,d,k,S,hm,hn,hd,h₀,h₁,hS,A i,B i,v i,w',x,a,h.solution i,hx',hp,hl,
      ha,hb,hv.polynomials.mono fun _ hz => hz i⟩
  refine ⟨f,rfl,rfl,rfl,rfl,rfl,rfl,fun r hr => ?_⟩
  have hh : (A i (angle d m)).IsRoot r := by
    change (f.A f.α).IsRoot r
    have he : f.A f.α=f.R * f.centre.p := f.centre.first
    rw [he,Polynomial.IsRoot,Polynomial.eval_mul,show f.R.eval r=0 from hr,zero_mul]
  exact (Node.Fine.root hm hn hd h i (h.solution i).center.monic
    (h.solution i).center.degree hh).le

def ActualResidual (n m d : ℕ) (K : ℝ) : Prop :=
  ∃ O H A B τ, Homogeneous n m d O H A B τ ∧
    ∀ i, ∃ f : Nodes.Frame, f.n=n ∧ f.m=m ∧ f.d=d ∧ f.A=A i ∧ f.B=B i ∧
      f.bounded ∧ (∀ j, ‖f.residue.coeff j‖ ≤ K) ∧
      ‖f.dResidual‖ ≤ K ∧ ∀ v, ‖v‖ ≤ K*‖f.dResidual v‖

theorem uniform_actual : ∃ C : ℝ, 0 ≤ C ∧ ∀ {n m d : ℕ} {S : ℝ},
    2 ≤ m → m ≤ n → d.Coprime m → 0 < d → d < m → (n:ℝ) ≤ S →
    NodeData n m d (exp S) → ActualResidual n m d (exp (C*(S*(1+log n)))) := by
  have hcost := Nodes.Frame.select_control.add
    (Nodes.Frame.residual_control.add Nodes.Frame.inverse_control Nodes.Frame.growth_scale)
    Nodes.Frame.growth_scale
  obtain ⟨C,hC,hc⟩ := hcost
  refine ⟨C,hC,?_⟩
  intro n m d S hm hn hd h₀ h₁ hS h
  obtain ⟨O,H,A,B,τ,h,hb⟩ := h
  refine ⟨O,H,A,B,τ,h,fun i => ?_⟩
  obtain ⟨f,hf,hm',hd',hs,ha,hb',hh⟩ :=
    actual_frame hm hn hd h₀ h₁ hS h i (hb i).1 (hb i).2
  refine ⟨f,hf,hm',hd',ha,hb',hh,?_⟩
  have ht := (hc f).2
  rw [Nodes.Frame.growth,Nodes.Frame.logScale,hf,hs] at ht
  have h₂ := Nodes.Frame.select_control.nonneg f
  have h₃ := Nodes.Frame.inverse_control.nonneg f
  have h₄ := Nodes.Frame.residual_control.nonneg f
  refine ⟨fun j => (f.residue_bound hh j).trans ?_,(f.direct_bound hh).trans ?_,
    fun v => (f.inverse_bound hh v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
  all_goals linarith

theorem fixed_actual (hm : 2 ≤ m) (hd : d.Coprime m) (h₀ : 0 < d) (h₁ : d < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, ActualResidual n m d
      (exp (C*n*(1+log n))) := by
  obtain ⟨a,ha,h⟩ := Step65.Station.node_bounds
  obtain ⟨b,hb,h'⟩ := uniform_actual
  have hx : 1 ≤ cost (Near.node m d) := (Step61.Site.key_node hd h₀ h₁).2
  refine ⟨b*a*cost (Near.node m d),by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop m] with n hn hmn
  have hs : (n:ℝ) ≤ a*n*cost (Near.node m d) :=
    (le_mul_of_one_le_left (by positivity) ha).trans
      (le_mul_of_one_le_right (by positivity) hx)
  rw [show b*a*cost (Near.node m d)*n*(1+log n)=b*(a*n*cost (Near.node m d)*(1+log n)) by ring]
  exact h' hm hmn hd h₀ h₁ hs (hn m d hm hmn hd h₀ h₁)

end XXZ.Step65.Orbits
