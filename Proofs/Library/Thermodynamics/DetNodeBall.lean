import XXZ.PhaseFourDetNodeDraw
import XXZ.PhaseFourDetNodeNonsingular

/-! The normal parameter of a rescaled lift is recovered directly
from the η derivative of the two physical polynomials. At the node
no derivative in a site variable occurs in this estimate. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Nodes.Frame
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable (f : Frame)

def centralPrice := (coeffSum f.R +
  (2^f.n*coeffSum f.centre.p+2^f.n*coeffSum f.centre.q)) +
  ‖f.centre.delta‖⁻¹*((2*f.n:ℝ)*Real.exp f.scale)

theorem inherited {g : Centre → ℝ} (h : Controlled Centre.scale g) :
    Controlled scale (fun x => g x.centre) := by
  obtain ⟨C,hC,hg⟩ := h
  exact ⟨C,hC,fun x => hg x.centre⟩

theorem central_control : Controlled scale centralPrice := by
  have ht := n_size.power 2 (by norm_num)
  exact ((inherited Centre.R_control).add
    ((ht.mul (inherited Centre.p_control)).add (ht.mul (inherited Centre.q_control)) scale_one)
      scale_one).add ((inherited Centre.delta_inv_control).mul (count.mul exp_scale)) scale_one

theorem derivative_at : ∃ v : Param f.n f.m f.k 0,
    v.2.2 = f.centre.delta • f.u.2.2 ∧ f.DMap v = low f.n f.U f.V := by
  have hh := f.lift.analytic.differentiableAt
  have hδ : DifferentiableAt ℂ (δ f.m) f.α :=
    (Family.delta (η:=id) analyticAt_id f.centre.regular_angle f.m).differentiableAt
  have hp := hh.fst.hasDerivAt.prodMk
    (hh.snd.fst.hasDerivAt.prodMk (hδ.hasDerivAt.smul hh.snd.snd.hasDerivAt))
  let g (z : ℂ) := scaleParam (δ f.m z) (f.a z)
  have hg : g f.α = f.x := by unfold g;rw [α,delta_zero f.positive];exact f.lift.initial
  have hg' : HasDerivAt g (deriv g f.α) f.α :=
    (hh.fst.prodMk (hh.snd.fst.prodMk (hδ.smul hh.snd.snd))).hasDerivAt
  refine ⟨deriv g f.α,?_,?_⟩
  · rw [hg'.unique hp]
    simp only [α,delta_zero f.positive,zero_smul,zero_add]
    rfl
  have hc := (Jac.partial_has (baseRaw_at f.w f.positive f.d f.x)).comp_hasDerivAt_of_eq
    f.α hg' hg.symm
  have hd : HasDerivAt (data f.n f.A f.B) (low f.n f.U f.V) f.α := by
    apply hasDerivAt_pi.mpr
    rintro (i|i)
    · exact f.du.coeff i.val
    simp only [data,coord,Sum.elim_inr,ite_eq_right (show i.val ≠ f.n from i.isLt.ne)]
    exact f.dv.coeff i.val
  apply hc.unique
  apply hd.congr_of_eventuallyEq
  filter_upwards [f.lift.decoded] with z hz
  exact (stationary f.w f.d (g z) f.α z).trans hz

theorem normal_origin : ‖f.u.2.2‖ ≤ ‖f.centre.delta‖⁻¹*((2*f.n:ℝ)*Real.exp f.scale) := by
  obtain ⟨v,hv,he⟩ := f.derivative_at
  have h := f.normal_projection v
  rw [hv,norm_smul,he] at h
  have hb := low_norm (n:=f.n) (Real.exp_pos f.scale).le
    (fun j => f.centre.hu j.val) (fun j => f.centre.hv j.val)
  apply (le_inv_mul_iff₀ (norm_pos_iff.mpr
    (show f.centre.delta ≠ 0 from delta_deriv f.hm f.hd))).mpr
  exact h.trans (mul_le_mul_of_nonneg_left hb (by positivity))

theorem first_origin : ‖f.u.1‖ ≤ coeffSum f.R := by
  have he := congrArg Prod.fst f.lift.initial
  change f.u.1 = f.x.1 at he
  rw [he]
  apply (pi_norm_le_iff_of_nonneg (coeffSum_nonneg _)).mpr
  intro i
  have hi : f.R.coeff i.val = f.x.1 i := by simp [R,monic_coeff,i.isLt]
  rw [←hi]
  exact (coeff_euclidean _ _).trans (euclidean_le (coeffSum_nonneg _) fun _ hz => value_unit hz _)

set_option maxHeartbeats 500000 in
theorem second_origin : ‖f.u.2.1‖ ≤ 2^f.n*coeffSum f.centre.p+2^f.n*coeffSum f.centre.q := by
  have he := congrArg (fun v => v.2.1) f.lift.initial
  change f.u.2.1 = f.x.2.1 at he
  rw [he]
  have hP := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^f.n) (coeffSum_nonneg f.centre.p)
  have hT := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^f.n) (coeffSum_nonneg f.centre.q)
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hP hT)).mpr
  rintro (j|j)
  · have hh := Annulus.recover (P:=f.P) f.positive (disc f.positive f.d) f.centre.c_le j.val
    have hc : f.P.coeff j.val = f.x.2.1 (.inl j) := by
      have hj : j.val < f.k := j.isLt
      simp [P,Step61.Auxiliary.first_coeff,Step61.Auxiliary.P,hj]
    rw [hc] at hh
    exact le_add_of_le_of_nonneg hh hT
  have hl : (f.T.comp (orbitLambda f.m f.d)).natDegree ≤ f.n :=
    f.centre.reduced.bp.trans f.centre.c_le
  have hh := Annulus.recover f.positive (disc f.positive f.d) hl j.val
  have hc : ‖f.T.coeff j.val‖ = ‖f.x.2.1 (.inr j)‖ := by
    rw [T,companion_half f.positive f.base.bound,coeff_C_mul,lower_low _ j,norm_mul,
      sign_norm,one_mul]
    rfl
  rw [hc] at hh
  exact le_add_of_nonneg_of_le hP hh

theorem origin : ‖f.u‖ ≤ f.centralPrice := by
  rw [Prod.norm_def,Prod.norm_def,centralPrice]
  have hp := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^f.n) (coeffSum_nonneg f.centre.p)
  have ht := mul_nonneg (by positivity : 0 ≤ (2:ℝ)^f.n) (coeffSum_nonneg f.centre.q)
  have hs := coeffSum_nonneg f.R
  exact max_le (by linarith [f.first_origin,show 0 ≤ ‖f.centre.delta‖⁻¹*
    ((2*f.n:ℝ)*Real.exp f.scale) by positivity]) (max_le (by linarith [f.second_origin,
      show 0 ≤ ‖f.centre.delta‖⁻¹*((2*f.n:ℝ)*Real.exp f.scale) by positivity])
        (le_add_of_nonneg_of_le (by positivity) f.normal_origin))

end XXZ.Step65.Orbits.Nodes.Frame

end

/-! Uniform bounds on the fixed ball. The composition with λ
costs 2^(m*k), hence at most 2^n. -/
noncomputable section
open Polynomial Complex Metric
namespace XXZ.Step65.Orbits.Nodes
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step61.Auxiliary
  Step65.Det Annulus
variable {n m k d : ℕ} {H : ℝ}

theorem monic_size (hH : 1 ≤ H) (x : Fin k → ℂ) (hx : ‖x‖ ≤ H) (j : ℕ) :
    ‖(Step61.Chart.monic x).coeff j‖ ≤ H := by
  rw [monic_coeff]
  split
  · exact (norm_le_pi_norm x _).trans hx
  split <;> simp [hH,zero_le_one.trans hH]

theorem comp_size {R P : ℂ[X]} (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ)
    (hR : R.natDegree ≤ n) (hP : P.natDegree ≤ k)
    (h₁ : ∀ j, ‖R.coeff j‖ ≤ H) (h₂ : ∀ j, ‖P.coeff j‖ ≤ H) (j : ℕ) :
    ‖(R*P.comp (orbitLambda m d)).coeff j‖ ≤ ((n+1:ℝ)*H)^2 * 2^n := by
  have h₀ : 0 ≤ H := (norm_nonneg _).trans (h₁ 0)
  have h₃ : k ≤ n := (Nat.le_mul_of_pos_right k hm).trans hk
  apply (coeff_euclidean _ _).trans
  apply euclidean_le (by positivity)
  intro z hz
  rw [eval_mul,norm_mul,eval_comp,pow_two,mul_assoc]
  refine mul_le_mul ((value_unit hz R).trans (sum_of_coeff hR h₁)) ?_
    (norm_nonneg _) (by positivity)
  have ht := (disc hm d).upper z
  rw [hz,one_add_one_eq_two] at ht
  apply (eval_growth hP (one_le_pow₀ (by norm_num)) ht).trans
  rw [←pow_mul,Nat.mul_comm m k]
  exact mul_le_mul (sum_of_coeff (hP.trans h₃) h₂)
    (pow_le_pow_right₀ (by norm_num) hk) (by positivity) (by positivity)

set_option maxHeartbeats 500000 in
theorem pair_size (hm : 0 < m) (hk : k*m ≤ n) (d : ℕ) (hH : 1 ≤ H)
    (p : Param n m k 0) (hp : ‖p‖ ≤ H) :
    ‖low n (q0 d p) (t0 d (angle d m) p)‖ ≤ ((n+1:ℝ)*H)^2 * 2^n := by
  rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff] at hp
  have hR := monic_size hH _ hp.1
  have hr : (Step61.Chart.monic p.1).natDegree ≤ n :=
    (monic_degree p.1).2.trans_le (Nat.sub_le _ _)
  have hP (j : ℕ) : ‖(first p.2.1).coeff j‖ ≤ H := by
    rw [first_eq]
    have hi : ‖p.2.1 ∘ Sum.inl‖ ≤ H := (pi_norm_le_iff_of_nonneg (zero_le_one.trans hH)).mpr
      fun i => (norm_le_pi_norm p.2.1 (.inl i)).trans hp.2.1
    exact monic_size hH (p.2.1 ∘ Sum.inl) hi j
  have hT (j : ℕ) : ‖(companion d p).coeff j‖ ≤ H := by
    rw [companion_half hm hk,coeff_C_mul,lower_coeff,norm_mul,sign_norm,one_mul]
    split
    · rename_i h
      exact (norm_le_pi_norm p.2.1 (.inr ⟨j,h⟩)).trans hp.2.1
    rw [norm_zero];exact zero_le_one.trans hH
  apply low_norm (by positivity)
  · exact fun j => comp_size hm hk d hr (Step61.Nearby.first_monic p.2.1).2.le hR hP j.val
  exact fun j => comp_size hm hk d hr (companion_deg d p) hR hT j.val

namespace Frame
variable (f : Frame)
def height := f.centralPrice+3
def pairPrice := 1+(((f.n+1:ℝ)*f.height)^2*2^f.n + (2*f.n:ℝ)*(8^f.m*f.height))
def totalPrice := ballPrice f.n f.m f.pairPrice

theorem height_control : Controlled scale height :=
  central_control.add (scale_one.const 3 (by norm_num)) scale_one

theorem pair_control : Controlled scale pairPrice :=
  one.add (((((n_size.cast.add one scale_one).mul height_control).pow 2).mul
    (n_size.power 2 (by norm_num))).add (count.mul
      ((m_size.power 8 (by norm_num)).mul height_control)) scale_one) scale_one

theorem total_control : Controlled scale totalPrice :=
  (scale_one.const 6 (by norm_num)).add (((m_size.power 8 (by norm_num)).add two scale_one).mul
    ((scale_one.const 24 (by norm_num)).mul
      (((n_size.power 16 (by norm_num)).mul pair_control).pow 2))) scale_one

theorem pair_le {p : ℂ × Param f.n f.m f.k 0}
    (hp : p ∈ closedBall (xi f.m f.d,f.u) 3) : ‖pairAt f.w f.d p‖ ≤ f.pairPrice := by
  rw [mem_closedBall,Prod.dist_eq,max_le_iff] at hp
  have ht : 1 ≤ f.height := by unfold height;linarith [central_control.nonneg f]
  have hu : ‖p.2‖ ≤ f.height := by
    rw [height,add_comm f.centralPrice]
    exact (norm_le_norm_sub_add p.2 f.u).trans (add_le_add (by rw [←dist_eq_norm];exact hp.2)
      f.origin)
  have he : pairAt f.w f.d p =
      low f.n (q0 f.d p.2) (t0 f.d (angle f.d f.m) p.2) +
        low f.n (leftMap f.w (shift f.m p.1 • p.2.2.2))
          (rightMap f.w (shift f.m p.1 • p.2.2.2)) := by
    rw [pairAt,raw_low]
    funext i
    rcases i with j|j <;> simp [low,q0,t0,v0,scaleParam]
  rw [he,pairPrice]
  apply le_add_of_nonneg_of_le zero_le_one
  apply (norm_add_le _ _).trans
  refine add_le_add (pair_size f.positive f.base.bound _ ht _ hu) ((f.project.1 _).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [norm_smul]
  exact mul_le_mul (shift_bound (near_bound (mem_closedBall.mpr hp.1)) _)
    ((le_max_right _ _).trans ((le_max_right _ _).trans hu)) (norm_nonneg _) (by positivity)

theorem total_le (p) (hp : p ∈ closedBall (xi f.m f.d,f.u) 3) :
    ‖total f.w f.d p‖ ≤ f.totalPrice := by
  have hv := height_control.nonneg f
  have hk : 1 ≤ f.pairPrice := le_add_of_nonneg_right (by positivity)
  exact total_bound f.hm f.hd f.base.bound hk (fun _ hu => f.pair_le hu) p hp

end Frame
end XXZ.Step65.Orbits.Nodes
