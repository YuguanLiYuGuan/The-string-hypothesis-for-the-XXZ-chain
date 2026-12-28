import XXZ.PhaseFourDetNodeBall
import XXZ.PhaseFourDetNodeBranch

/-! Bound the inverse on the actual scaled chart. Any preimage of
a site direction has its tangential coordinates determined by the
first variation, so no mixed η/site derivative bound is needed. -/
noncomputable section
open Complex Polynomial Metric Filter Module
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable (f : Frame)

def sitePrice := f.rawPrice * Real.exp f.scale
def solvePrice := f.sitePrice + f.normalPrice*(1+(2*f.totalPrice)*f.sitePrice)
def size := 1+f.totalPrice+f.solvePrice

theorem site_control : Controlled scale sitePrice := raw_control.mul exp_scale
theorem solve_control : Controlled scale solvePrice :=
  site_control.add (normal_control.mul
    (one.add ((two.mul total_control).mul site_control) scale_one)) scale_one
theorem size_control : Controlled scale size :=
  (one.add total_control scale_one).add solve_control scale_one

theorem upper (v : Param f.n f.m f.k 0) :
    ‖f.CMap v‖ ≤ 2*f.totalPrice*‖v‖ := by
  let L := fderiv ℂ (transverse f.w f.d) (xi f.m f.d,f.u)
  have hL : ‖L‖ ≤ f.totalPrice := by
    apply derivative_bound (transverse_analytic f.hm f.hd f.base.bound f.w)
      (total_control.nonneg f) (r:=2) _ (mem_closedBall_self (by norm_num))
    rw [show (2:ℝ)+1=3 by norm_num]
    exact fun p hp => (le_max_right _ _).trans (f.total_le p hp)
  have h := L.le_of_opNorm_le hL (0,v)
  rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)] at h
  have ht := mul_le_mul (shift_inv f.hm f.hd) h (norm_nonneg _) (by norm_num)
  have hn := left_ne_zero_of_mul
    ((shift_deriv f.hm f.hd).trans_ne (delta_deriv f.hm f.hd))
  unfold L at ht
  rw [centre_deriv f.hm f.hd f.base.bound,norm_smul,inv_mul_cancel_left₀ (norm_pos_iff.mpr hn).ne',
    ←mul_assoc] at ht
  exact ht

theorem tangential (v : Param f.n f.m f.k 0) :
    ‖scaleParam 0 v‖ ≤ f.sitePrice * ‖f.CMap v‖ := by
  have he := variations f.base f.lift f.hm f.hd f.variation
  have hi : Function.Injective f.CMap := by
    have hdim : finrank ℂ (Param f.n f.m f.k 0) = finrank ℂ (Values f.n 0) := by
      exact (param_eq f.positive f.base.bound (Nat.zero_le f.k)).trans
        (congrArg (fun k => finrank ℂ (Values f.n k)) (Nat.zero_mul f.m))
    apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=f.CMap.toLinearMap) hdim).mpr
    intro y
    obtain ⟨w,_,hw,_⟩ := he y
    exact ⟨w,hw⟩
  obtain ⟨w,u,hw,hu,ht⟩ := he (f.CMap v)
  have hw' : w=v := hi hw
  rw [hw'] at hu
  have h : ‖scaleParam 0 u‖ ≤ ‖u‖ := by
    simp only [scaleParam,zero_smul,Prod.norm_def,norm_zero]
    exact max_le_max le_rfl (max_le_max le_rfl (norm_nonneg _))
  rw [hu,sitePrice,mul_assoc]
  exact h.trans ((f.raw_lower u).trans (mul_le_mul_of_nonneg_left ht (raw_control.nonneg f)))

theorem lower_bound (v : Param f.n f.m f.k 0) :
    ‖v‖ ≤ f.solvePrice*‖f.CMap v‖ := by
  let u := scaleParam 0 v
  have hv : multiply 0 v = v-u := by
    simp [u,multiply,scaleParam,Prod.ext_iff]
  have hu : ‖u‖ ≤ f.sitePrice * ‖f.CMap v‖ := f.tangential v
  have ht := f.normal_lower v
  rw [hv,map_sub] at ht
  have hb : ‖f.CMap v-f.CMap u‖ ≤ (1+2*f.totalPrice*f.sitePrice)*‖f.CMap v‖ := by
    rw [add_mul,one_mul,mul_assoc (2*f.totalPrice)]
    apply (norm_sub_le _ _).trans
    exact add_le_add le_rfl ((f.upper u).trans
      (mul_le_mul_of_nonneg_left hu (mul_nonneg (by norm_num) (total_control.nonneg f))))
  rw [solvePrice,add_mul,mul_assoc f.normalPrice]
  have he : ‖v‖ ≤ ‖u‖+‖v.2.2‖ := by
    have hh : ‖multiply 0 v‖ = ‖v.2.2‖ := by simp [multiply,Prod.norm_def]
    rw [←hh,hv,add_comm ‖u‖]
    exact norm_le_norm_sub_add _ _
  exact he.trans (add_le_add hu (ht.trans (mul_le_mul_of_nonneg_left hb (normal_control.nonneg f))))

theorem full : Branch f.m f.d (1/(8*inversePrice f.size^3)) f.v := by
  have ht := total_control.nonneg f
  have hs := solve_control.nonneg f
  apply branch f.hm f.hd f.base.bound (by unfold size;linarith) f.lift f.polynomials
  · intro p hp
    exact (f.total_le p hp).trans (by unfold size;linarith)
  intro v
  exact (f.lower_bound v).trans (mul_le_mul_of_nonneg_right
    (by unfold size;linarith) (norm_nonneg _))

theorem uniform : ∃ C : ℝ, 0 ≤ C ∧ ∀ g : Frame,
    Branch g.m g.d (Real.exp (-(C*g.scale))) g.v := by
  have ht : Controlled scale (fun f => inversePrice f.size) :=
    (two.mul size_control).mul (one.add size_control scale_one)
  obtain ⟨C,hC,h⟩ := (scale_one.const 8 (by norm_num)).mul (ht.pow 3)
  refine ⟨C,hC,fun g => ?_⟩
  obtain ⟨b,hb,ha⟩ := g.full
  have hp : 0 < g.size := by unfold size;linarith [total_control.nonneg g,solve_control.nonneg g]
  have hh : Real.exp (-(C*g.scale)) ≤ 1/(8*inversePrice g.size^3) := by
    rw [Real.exp_neg,one_div]
    apply inv_anti₀ _ (h g).2
    unfold inversePrice
    positivity
  exact ⟨b,hb,fun z hz => ha z (ball_subset_ball hh hz)⟩

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Step 65 orbit §3. The bound applies at each reduced fraction
simultaneously in the denominator, the numerator and the branch. -/
noncomputable section
open Real Filter
open scoped Topology
namespace XXZ.Step65.Orbits
open Step33 Step37 Step60.Fusion Step61.Orbit Step61.Site Step65.Det Step70.Shift
  Arithmetic Arithmetic.Near
variable {n m d : ℕ} {S : ℝ}

theorem NodeData.distance (hm : 2 ≤ m) (hn : m ≤ n) (hd : d.Coprime m)
    (h₀ : 0 < d) (h₁ : d < m) (hS : (n:ℝ) ≤ S) (h : NodeData n m d (exp S))
    (y : ℂ) (hy : y ∈ zeros n) :
    exp (-(Nodes.Frame.uniform.choose*S)) ≤ ‖(Near.node m d:ℂ)-y‖ := by
  obtain ⟨O,H,A,B,τ,h,hb⟩ := h
  obtain ⟨v,b,j,hv⟩ := at_node h hm hd
  have he : (Near.node m d:ℂ)=Nodes.xi m d := Step65.Det.node_eq m d
  rw [he]
  apply Nodes.disk hm hd hv _ y hy
  intro i
  obtain ⟨k,w,x,hx⟩ := (h.solution i).base hm hd
  obtain ⟨w',hx',hp⟩ := Nodes.projected hm hd hx
  obtain ⟨a,ha⟩ := hx'.rescaled (h.solution i) hm hd
  exact Nodes.Frame.uniform.choose_spec.2
    ⟨n,m,d,k,S,hm,hn,hd,h₀,h₁,hS,A i,B i,v i,w',x,a,h.solution i,hx',hp,ha,
      (hb i).1,(hb i).2,hv.polynomials.mono fun _ hz => hz i⟩

theorem NodeBounds.disks (h : NodeBounds) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ n in atTop, NodeDisks n C := by
  obtain ⟨c,hc,h⟩ := h
  let a := Nodes.Frame.uniform.choose
  have ha : 0 ≤ a := Nodes.Frame.uniform.choose_spec.1
  have hc' : 0 ≤ c := zero_le_one.trans hc
  refine ⟨a*c+1,le_add_of_nonneg_left (by positivity),?_⟩
  filter_upwards [h] with n hn
  intro x hx y hy
  obtain ⟨m,hm,hx⟩ := Finset.mem_biUnion.mp hx
  have hi : x ∈ Set.Ioo (-2:ℝ) 2 := ⟨(nodes_sigma hx).1,(nodes_sigma hx).2.1⟩
  apply (antitone hi (le_add_of_nonneg_right zero_le_one)).trans
  have hs : (n:ℝ) ≤ c*n*cost x :=
    (le_mul_of_one_le_left (by positivity) hc).trans
      (le_mul_of_one_le_right (by positivity) (one_cost hi))
  obtain ⟨d,h₀,h₁,hd,rfl⟩ := nodes_mem hx
  have hm' : 2 ≤ m := by omega
  have hm'' := Nat.le_of_lt_succ (Finset.mem_range.mp hm)
  rw [radius,mul_assoc a c,mul_assoc a]
  exact (hn m d hm' hm'' hd h₀ h₁).distance hm' hm'' hd h₀ h₁ hs y hy

end XXZ.Step65.Orbits
