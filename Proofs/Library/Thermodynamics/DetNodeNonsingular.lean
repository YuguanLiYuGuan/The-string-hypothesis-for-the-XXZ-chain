import XXZ.PhaseFourDetNodeCore
import XXZ.PhaseFourDetNodeInverse
import XXZ.PhaseFourDetOrbitDisks

/-! Control the entire transverse equation on a fixed ball. Only
the boundary |X−ξ|=3 is used for estimating the quotient. -/
noncomputable section
open Complex Polynomial Metric Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {x z : ℂ} {w : Normal n m k 0} {K : ℝ} {u : Param n m k 0}

def total (w : Normal n m k 0) (d : ℕ) (p : ℂ × Param n m k 0) :=
  (p.1,transverse w d p)

theorem total_analytic (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (p : ℂ × Param n m k 0) :
    AnalyticAt ℂ (total w d) p :=
  analyticAt_fst.prod (transverse_analytic hm hd hk w p)

theorem xi_bound (m d : ℕ) : ‖xi m d‖ ≤ 2 := by
  rw [xi,norm_mul,Complex.norm_ofNat]
  exact mul_le_of_le_one_right (by norm_num) (Annulus.imaginary_hyp (angle_re _ _)).2

theorem near_bound (hx : x ∈ closedBall (xi m d) 3) : ‖x‖ ≤ 6 := by
  rw [mem_closedBall,dist_eq_norm] at hx
  linarith [xi_bound m d,norm_sub_norm_le x (xi m d)]

theorem transverse_bound (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (hK : 1 ≤ K) (hb : ∀ z ∈ sphere (xi m d) 3, ‖pairAt w d (z,u)‖ ≤ K)
    (hx : x ∈ closedBall (xi m d) 3) :
    ‖transverse w d (x,u)‖ ≤ (8^m+2)*(24*(16^n*K)^2) := by
  have ha : Differentiable ℂ (fun z => transverse w d (z,u)) := fun z =>
    ((transverse_analytic hm hd hk w (z,u)).comp (f:=fun t => (t,u))
      (analyticAt_id.prod analyticAt_const)).differentiableAt
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_closedBall
    ha.diffContOnCl _ (subset_closure hx)
  intro y hy
  rw [frontier_closedBall'] at hy
  have hn := ne_of_mem_sphere hy (by norm_num)
  rw [transverse,ite_eq_right hn,norm_smul,norm_inv,mem_sphere_iff_norm.mp hy]
  apply (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (3:ℝ)⁻¹ ≤ 1)).trans
  exact scaled_bound (near_bound (sphere_subset_closedBall hy)) hK (hb y hy) m

def ballPrice (n m : ℕ) (K : ℝ) := 6 + (8^m+2)*(24*(16^n*K)^2)

theorem total_bound (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (hK : 1 ≤ K) (hb : ∀ p ∈ closedBall (xi m d,u) 3, ‖pairAt w d p‖ ≤ K)
    (p : ℂ × Param n m k 0) (hp : p ∈ closedBall (xi m d,u) 3) :
    ‖total w d p‖ ≤ ballPrice n m K := by
  rw [total,Prod.norm_def,max_le_iff]
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hp
  have hx := mem_closedBall.mpr hp.1
  refine ⟨(near_bound hx).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 6))
  apply transverse_bound hm hd hk hK _ hx
  intro y hy
  exact hb (y,p.2) (by rw [mem_closedBall,Prod.dist_eq,max_le_iff];exact
    ⟨(mem_sphere.mp hy).le,hp.2⟩)

end XXZ.Step65.Orbits.Nodes

end

/-! In the centre the transverse equation in X has a scalar
multiple of the original chart derivative. Use a single Banach
inverse for the pair (X,transverse). -/
noncomputable section
open Complex Polynomial Metric Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {w : Normal n m k 0} {K : ℝ} {u : Param n m k 0}

theorem total_deriv (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (p v : ℂ × Param n m k 0) :
    fderiv ℂ (total w d) p v = (v.1,fderiv ℂ (transverse w d) p v) := by
  have h : HasFDerivAt (total w d)
      ((ContinuousLinearMap.fst ℂ ℂ (Param n m k 0)).prod (fderiv ℂ (transverse w d) p)) p :=
    hasFDerivAt_fst.prodMk (transverse_analytic hm hd hk w p).differentiableAt.hasFDerivAt
  rw [h.fderiv]
  rfl

theorem centre_deriv (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (w : Normal n m k 0) (u v : Param n m k 0) :
    fderiv ℂ (transverse w d) (xi m d,u) (0,v) =
      deriv (shift m) (xi m d) • Jac.partialMap (atChart w d) (angle d m,u) v := by
  have ha := Jac.partial_has (transverse_analytic hm hd hk w (xi m d,u))
  have hb := (Jac.partial_has (chart_analytic hm hd w u)).const_smul
    (deriv (shift m) (xi m d))
  have he : (fun p => transverse w d (xi m d,p)) =
      fun p => deriv (shift m) (xi m d) • atChart w d (angle d m,p) := by
    funext p
    simp only [transverse,ite_true]
  rw [he] at ha
  exact DFunLike.congr_fun (ha.unique hb) v

def inversePrice (K : ℝ) := (2*K)*(1+K)

theorem total_lower (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) (hK : 1 ≤ K)
    (hb : ∀ p ∈ closedBall (xi m d,u) 3, ‖total w d p‖ ≤ K)
    (hl : ∀ v, ‖v‖ ≤ K*‖Jac.partialMap (atChart w d) (angle d m,u) v‖)
    (v : ℂ × Param n m k 0) :
    ‖v‖ ≤ inversePrice K * ‖fderiv ℂ (total w d) (xi m d,u) v‖ := by
  let L := fderiv ℂ (transverse w d) (xi m d,u)
  let A := fderiv ℂ (total w d) (xi m d,u)
  have hk' : 0 < K := zero_lt_one.trans_le hK
  have h₀ : A v = (v.1,L v) := total_deriv hm hd hk w _ _
  have h₁ : ‖v.1‖ ≤ ‖A v‖ := by rw [h₀];exact le_max_left _ _
  have h₂ : ‖L v‖ ≤ ‖A v‖ := by rw [h₀];exact le_max_right _ _
  have hn : 1 ≤ inversePrice K := by
    apply one_le_mul_of_one_le_of_one_le <;> linarith
  rw [Prod.norm_def]
  refine max_le (h₁.trans (le_mul_of_one_le_left (norm_nonneg _) hn)) ?_
  have hL : ‖L‖ ≤ K := by
    apply derivative_bound (transverse_analytic hm hd hk w) hk'.le (r:=2) _
      (mem_closedBall_self (by norm_num))
    rw [show (2:ℝ)+1=3 by norm_num]
    exact fun y hy => (le_max_right _ _).trans (hb y hy)
  have hr : ‖L (0,v.2)‖ ≤ (1+K)*‖A v‖ := by
    rw [show ((0,v.2) : ℂ × Param n m k 0) = v-(v.1,0) by ext <;> simp,map_sub,add_mul,one_mul]
    apply (norm_sub_le _ _).trans
    refine add_le_add h₂ ((L.le_of_opNorm_le hL _).trans (mul_le_mul_of_nonneg_left ?_ hk'.le))
    simpa [Prod.norm_def] using h₁
  have ht := mul_le_mul (shift_inv hm hd) hr (norm_nonneg _) (by norm_num)
  have hs := left_ne_zero_of_mul ((shift_deriv hm hd).trans_ne (delta_deriv hm hd))
  unfold L at ht
  rw [centre_deriv hm hd hk,norm_smul,inv_mul_cancel_left₀ (norm_pos_iff.mpr hs).ne'] at ht
  apply (hl v.2).trans
  apply (mul_le_mul_of_nonneg_left ht hk'.le).trans
  exact le_of_eq (by unfold inversePrice A;ring)

end XXZ.Step65.Orbits.Nodes

end

/-! At a nonreal output parameter the change of variables is
regular. Injectivity of the total derivative forces injectivity
of the middle derivative on the whole coefficient space. -/
noncomputable section
open Complex Polynomial Metric Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
variable {n m d k : ℕ} {x : ℂ} {w : Normal n m k 0} {p : Param n m k 0}

theorem param_size (hm : 0 < m) (hk : k*m ≤ n) :
    Module.finrank ℂ (ℂ × Param n m k 0) = Module.finrank ℂ (Inputs n) := by
  rw [Module.finrank_prod,param_dim hm hk (Nat.zero_le k)]
  simp [Inputs,FcWronskian.Index,two_mul]

theorem injective_middle {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (dim : Module.finrank ℂ E = Module.finrank ℂ F)
    {A : E → F} {B D : F → F} {f : E → F} {p : E}
    (ha : DifferentiableAt ℂ A p) (hb : DifferentiableAt ℂ B (A p))
    (hd : DifferentiableAt ℂ D (B (A p))) (he : f =ᶠ[𝓝 p] D ∘ B ∘ A)
    (hi : Function.Injective (fderiv ℂ f p)) :
    Function.Injective (fderiv ℂ B (A p)) := by
  rw [he.fderiv_eq,fderiv_comp (f:=B ∘ A) p hd (hb.comp _ ha),fderiv_comp _ hb ha] at hi
  have hv : Function.Injective (fderiv ℂ A p) := by
    intro u v h
    apply hi
    simp only [ContinuousLinearMap.comp_apply,h]
  have hs : Function.Surjective (fderiv ℂ A p) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f:=(fderiv ℂ A p).toLinearMap) dim).mp hv
  intro y z h
  obtain ⟨u,rfl⟩ := hs y
  obtain ⟨v,rfl⟩ := hs z
  apply congrArg _ (hi ?_)
  simp only [ContinuousLinearMap.comp_apply,h]

theorem nonsingular (hm : 2 ≤ m) (hk : k*m ≤ n)
    (hx : x ≠ xi m d) (hs : shift m x ≠ 0)
    (hi : Function.Injective (fderiv ℂ (total w d) (x,p))) :
    (Step65.Det.J (x/2) (ordinary w d (x,p))).det ≠ 0 := by
  let A := fun t : ℂ × Param n m k 0 => (t.1,ordinary w d t)
  let D := fun t : Inputs n => (t.1,((t.1-xi m d)⁻¹*shift m t.1) • t.2)
  have hm' : 0 < m := by omega
  have ha : AnalyticAt ℂ A (x,p) := analyticAt_fst.prod (ordinary_analytic hm' w d _ hs)
  have hd : AnalyticAt ℂ D (Orbits.total n (A (x,p))) := by
    have ht : AnalyticAt ℂ (fun t : Inputs n => (t.1-xi m d)⁻¹) (Orbits.total n (A (x,p))) :=
      (analyticAt_fst.sub analyticAt_const).inv (sub_ne_zero.mpr hx)
    exact analyticAt_fst.prod ((ht.mul ((shift_analytic m _).comp analyticAt_fst)).smul analyticAt_snd)
  have he : total w d =ᶠ[𝓝 (x,p)] D ∘ Orbits.total n ∘ A := by
    have hf : ContinuousAt (Prod.fst : ℂ × Param n m k 0 → _) (x,p) := continuous_fst.continuousAt
    filter_upwards [hf.eventually_ne hx,hf.eventually ((shift_analytic m x).continuousAt.eventually_ne hs)]
      with t ht hu
    exact Prod.ext rfl (transverse_eq ht hu w t.2)
  exact Orbits.det_ne (A (x,p)) (injective_middle (param_size hm' hk) ha.differentiableAt
    (Orbits.total_analytic n _).differentiableAt hd.differentiableAt he hi)

end XXZ.Step65.Orbits.Nodes
