import XXZ.PhaseFourDetOrbitCentre
import XXZ.PhaseFourDetOrbitPairBound
import XXZ.PhaseFourDetOrbitBezout

/-! Step 63 resonance §2 (5). Collect the estimates on the
two cofactors. Only the original bounds on A,B,U,V are used. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus.Centre
open Step60.Fusion Step61.Site

variable (x : Centre) {F G : Centre → ℂ[X]}

def l := x.P.comp (orbitEll x.m x.d)
def r := x.T.comp (orbitEll x.m x.d)
def left := x.l + ellD x.m x.d x.r
def right := ellD x.m x.d x.l
def J := cofactor x.m x.d x.R x.V x.left
def K := cofactor x.m x.d x.R x.U x.right
def separationPrice := 2*(lowerConstant x.c (x.n+x.M) x.delta x.J x.K)^2

theorem l_degree : x.l.natDegree ≤ x.c := ell_degree_le (P:=x.P) (m:=x.m) (d:=x.d) (le_refl x.p.natDegree)
theorem r_degree : x.r.natDegree ≤ x.c := ell_degree_le (P:=x.T) (m:=x.m) (d:=x.d) x.reduced.bp
theorem left_degree : x.left.natDegree ≤ x.c :=
  (natDegree_add_le _ _).trans (max_le x.l_degree (ellD_degree x.r_degree x.m x.d))
theorem right_degree : x.right.natDegree ≤ x.c := ellD_degree x.l_degree x.m x.d

theorem l_control : Controlled scale (fun x => coeffSum x.l) := by
  have hp := p_control.mul (c_size.power 11 (by norm_num))
  apply ((c_size.cast.add one scale_one).mul hp).of_bound (fun _ => coeffSum_nonneg _)
  intro y
  have := y.hm
  exact ell_comp_bound (P:=y.P) (d:=y.d) (by omega : 0 < y.m) (le_refl y.p.natDegree)

theorem r_control : Controlled scale (fun x => coeffSum x.r) := by
  have hp := q_control.mul (c_size.power 11 (by norm_num))
  apply ((c_size.cast.add one scale_one).mul hp).of_bound (fun _ => coeffSum_nonneg _)
  intro y
  have := y.hm
  exact ell_comp_bound (P:=y.T) (d:=y.d) (by omega : 0 < y.m) y.reduced.bp

theorem derivative_control (hf : ∀ x, (F x).natDegree ≤ x.c)
    (h : Controlled scale (fun x => coeffSum (F x))) :
    Controlled scale (fun x => coeffSum (ellD x.m x.d (F x))) := by
  have ht := (((scale_one.const 2 (by norm_num)).mul c_size.cast).mul h).mul
    (c_size.power 2 (by norm_num))
  apply ((c_size.cast.add one scale_one).mul ht).of_bound (fun _ => coeffSum_nonneg _)
  intro y
  have := y.hm
  exact ellD_bound (by omega : 0 < y.m) (hf y) y.d

theorem left_control : Controlled scale (fun x => coeffSum x.left) := by
  have ht := l_control.add (derivative_control r_degree r_control) scale_one
  apply ((c_size.cast.add one scale_one).mul ht).of_bound (fun _ => coeffSum_nonneg _)
  exact fun y => add_bound y.l_degree (ellD_degree y.r_degree y.m y.d)

theorem right_control : Controlled scale (fun x => coeffSum x.right) :=
  derivative_control l_degree l_control

theorem cofactor_control (hf : ∀ x, (F x).natDegree ≤ x.c)
    (hg : ∀ x, (G x).natDegree ≤ x.n)
    (ha : Controlled scale (fun x => coeffSum (F x)))
    (hb : Controlled scale (fun x => coeffSum (G x))) :
    Controlled scale (fun x => coeffSum (cofactor x.m x.d x.R (G x) (F x))) := by
  have ht := W_control n_size M_size hg (fun y => le_refl y.R.natDegree) hb R_control
  have hu := (delta_control.mul ((R_control.mul (M_size.power 11 (by norm_num))).pow 2)).mul ha
  have hc := (n_size.cast.add M_size.cast scale_one).add one scale_one
  apply (hc.mul (hu.add ht scale_one)).of_bound (fun _ => coeffSum_nonneg _)
  exact fun y => cofactor_bound y.hm y.hd y.monic y.size (hg y) (hf y)

theorem J_control : Controlled scale (fun x => coeffSum x.J) :=
  cofactor_control left_degree dv_degree left_control v_control

theorem K_control : Controlled scale (fun x => coeffSum x.K) :=
  cofactor_control right_degree du_degree right_control u_control

theorem pair_price : Controlled scale separationPrice := by
  have hN := n_size.add M_size
  have ha := (c_size.power 3 (by norm_num)).mul
    (((c_size.add hN).power 6 (by norm_num)).mul delta_inv_control)
  have hb := (J_control.add K_control scale_one).mul (hN.power 10 (by norm_num))
  exact (scale_one.const 2 (by norm_num)).mul ((ha.mul hb).pow 2)

theorem lower (z : ℂ) : (b 1 z^x.c)^2 ≤ x.separationPrice *
    (‖x.p.eval z‖^2+‖x.q.eval z‖^2) := by
  have hj : x.J.natDegree ≤ x.n+x.M :=
    cofactor_degree x.hm x.hd x.monic x.size x.dv_degree x.left_degree
  have hk : x.K.natDegree ≤ x.n+x.M :=
    cofactor_degree x.hm x.hd x.monic x.size x.du_degree x.right_degree
  have he : C x.delta * X^(x.c+(x.n+x.M)) =
      x.P.comp (orbitEll x.m x.d)*x.J - x.T.comp (orbitEll x.m x.d)*x.K := by
    have := x.size
    rw [show x.c+(x.n+x.M)=2*x.n by omega]
    exact center_pair x.hm x.hd x.regular x.first x.second x.du x.dv
  exact pair_lower x.hm x.hd (delta_deriv x.hm x.hd) hj hk he z

end XXZ.Step65.Orbits.Annulus.Centre

end

/-! Step 63 resonance §§2–3, equations (8) and (9). The image
element is given by any pair in the original coefficient space.
We find a second pair with the same image and controlled norm. -/
noncomputable section
open Complex Polynomial
namespace XXZ.Step65.Orbits.Annulus.Centre
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart
variable (x : Centre) {u v G : ℂ[X]}

def pairSize := coeffSum x.p+coeffSum x.q
def liftPrice := pairLoss (x.n-x.c) x.c (x.n-1) x.pairSize x.separationPrice * (x.N+1:ℝ)
def linear (U V : ℂ[X]) := linearW x.α x.b₀ x.a U V

theorem pairSize_control : Controlled scale pairSize := p_control.add q_control scale_one

theorem pairLoss_control {a c N : Centre → ℕ} {A K : Centre → ℝ}
    (ha : LinearSize scale a) (hc : LinearSize scale c) (hn : LinearSize scale N)
    (hA : Controlled scale A) (hK : Controlled scale K) :
    Controlled scale (fun y => pairLoss (a y) (c y) (N y) (A y) (K y)) := by
  have h₁ := one.add ((scale_one.const 4 (by norm_num)).mul hc.cast) scale_one
  have hC := (scale_one.const 2 (by norm_num)).mul ((h₁.mul hA).mul hK)
  exact (hC.mul (hn.power 2 (by norm_num))).add
    (hA.mul ((hC.pow 2).mul (ha.power 2 (by norm_num)))) scale_one

theorem lift_control : Controlled scale liftPrice := by
  have ha : LinearSize scale (fun y => y.n-y.c) := n_size.of_le fun _ => Nat.sub_le _ _
  have hn : LinearSize scale (fun y => y.n-1) := n_size.of_le fun _ => Nat.sub_le _ _
  exact (pairLoss_control ha c_size hn pairSize_control pair_price).mul
    (N_size.cast.add one scale_one)

theorem lift (hg : G.degree < x.N) :
    ∃ U V : ℂ[X], U.degree < x.n ∧ V.degree < x.n ∧ x.p*V-x.q*U=G ∧
      (∀ j, ‖U.coeff j‖ ≤ x.liftPrice*euclidean G) ∧
      (∀ j, ‖V.coeff j‖ ≤ x.liftPrice*euclidean G) := by
  have he := x.size_N
  have hg' : G.degree < ↑(x.c+x.n) := by rw [add_comm,←he];exact hg
  obtain ⟨U,V,hU,hV,h,h₁,h₂⟩ := bezout x.positive x.monic_p x.reduced.cop
    (show x.p.natDegree = x.c from rfl) x.reduced.bp x.c_le
    (pairSize_control.nonneg x) (pair_price.nonneg x)
    (le_add_of_nonneg_right (coeffSum_nonneg x.q))
    (le_add_of_nonneg_left (coeffSum_nonneg x.p)) x.lower hg'
  have hs : 0 ≤ pairLoss (x.n-x.c) x.c (x.n-1) x.pairSize x.separationPrice := by
    have hp := pairSize_control.nonneg x
    have hd := pair_price.nonneg x
    unfold pairLoss pairCost
    positivity
  have ht := mul_le_mul_of_nonneg_left (coeffSum_le (natDegree_le_of_degree_le hg.le)) hs
  rw [←mul_assoc] at ht
  exact ⟨U,V,hU,hV,h,fun j => (h₁ j).trans ht,fun j => (h₂ j).trans ht⟩

theorem linear_eq (u v : ℂ[X]) :
    x.linear u v = W x.α (x.p*v-x.q*u) x.R := by
  have hm := x.hm
  rw [linear,b₀,a,α,x.first,x.second,linearW,linear_term (by omega) x.regular_angle]
  <;> rfl

theorem discard (G F : ℂ[X]) :
    W x.α (G-F.comp (orbitLambda x.m x.d)*x.R) x.R = W x.α G x.R := by
  have hm : 0 < x.m := le_trans (by decide : 1≤2) x.hm
  apply positive_ext
  intro u hu
  have hs : s (u+x.α/2)-s (u-x.α/2) ≠ 0 := by
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*u) (by simp;linarith)) x.regular_angle
  apply mul_left_cancel₀ hs
  rw [W_eval,W_eval]
  simp only [α,eval_sub,eval_mul,eval_comp,(orbit_values (angle_eq hm x.d) u).1,
    (orbit_values (angle_eq hm x.d) u).2]
  ring

theorem difference_degree {F : ℂ[X]} (hg : G.degree < x.N)
    (hf : F.degree < ↑(2*x.P.natDegree)) :
    (G-F.comp (orbitLambda x.m x.d)*x.R).degree < x.N := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt hg
  rw [mul_comm]
  have he : x.N=x.R.natDegree+2*x.P.natDegree*x.m := by
    have := x.size
    rw [x.size_N,show x.R.natDegree=x.M from rfl,mul_assoc,←x.quota]
    omega
  rw [he]
  apply small_mul le_rfl
  by_cases hF : F = 0
  · rw [hF,zero_comp,degree_zero];exact WithBot.bot_lt_coe _
  apply lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr _)
  rw [natDegree_comp,lambda_deg]
  exact Nat.mul_lt_mul_of_pos_right ((natDegree_lt_iff_degree_lt hF).mpr hf)
    (le_trans (by decide : 1≤2) x.hm)

theorem input_degree (hu : u.degree < x.n) (hv : v.degree < x.n) :
    (x.p*v-x.q*u).degree < x.N := by
  rw [x.size_N,add_comm]
  exact (degree_sub_le _ _).trans_lt
    (max_lt (small_mul (P:=x.p) (le_refl x.c) hv) (small_mul (P:=x.q) x.reduced.bp hu))

theorem uniform_preimage : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (x : Centre) (u v : ℂ[X]), u.degree < x.n → v.degree < x.n →
      ∃ U V : ℂ[X], U.degree < x.n ∧ V.degree < x.n ∧ x.linear U V=x.linear u v ∧
        (∀ j, ‖U.coeff j‖ ≤ Real.exp (C*x.scale)*euclidean (x.linear u v)) ∧
        (∀ j, ‖V.coeff j‖ ≤ Real.exp (C*x.scale)*euclidean (x.linear u v)) := by
  obtain ⟨C,hC,h⟩ := lift_control.mul price_control
  refine ⟨C,hC,fun y u v hu hv => ?_⟩
  have hg := y.input_degree hu hv
  obtain ⟨F,hF,h₁⟩ := y.estimate _ hg
  obtain ⟨U,V,hU,hV,hg',h₂,h₃⟩ := y.lift (y.difference_degree hg hF)
  rw [←y.linear_eq] at h₁
  have h₄ := mul_le_mul_of_nonneg_left h₁ (lift_control.nonneg y)
  rw [←mul_assoc] at h₄
  have h₅ := h₄.trans (mul_le_mul_of_nonneg_right (h y).2 (Real.sqrt_nonneg _))
  refine ⟨U,V,hU,hV,?_,fun j => (h₂ j).trans h₅,fun j => (h₃ j).trans h₅⟩
  rw [y.linear_eq,y.linear_eq,hg',y.discard]

end XXZ.Step65.Orbits.Annulus.Centre
