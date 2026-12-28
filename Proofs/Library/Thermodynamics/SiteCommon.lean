import XXZ.PhaseFourSiteRegular

/-! Step 61 resolve §3. If both polynomials contained a whole common
orbit, their two shifted values would vanish together. Differentiate
the scaled equation at that point. The separate evaluation at y = -1
keeps the argument valid when the shifted arguments coincide. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart

variable {n m d : ℕ} {A B : ℂ → ℂ[X]} {v : ℂ}

theorem RegularPair.scaled (h : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∀ᶠ z in 𝓝[≠] angle d m, Scaled m z 1 (X^(2*n)) (A z) (B z) := by
  filter_upwards [h.equation,Jac.delta_event hm hd] with z hz he
  have hs := hz.scaled
  rw [←mul_assoc,←map_mul,mul_inv_cancel₀ he.2,map_one,one_mul] at hs
  exact hs

theorem RegularPair.endpoint (h : RegularPair n m d A B)
    (hv : s v = -1) :
    (A (angle d m)).eval (s (v+angle d m/2)) ≠ 0 := by
  let α := angle d m
  have ht := (h.first.pair_eval (η:=id) analyticAt_id v).continuousAt.tendsto
  have he : ∀ᶠ z in 𝓝[≠] α, pair z (A z) v = 1 := by
    filter_upwards [h.equation] with z hz
    have he := congrArg (fun P : ℂ[X] => P.eval (s v)) hz.eqn
    rw [eval_pow,eval_X,map_one,one_mul,eval_add,
      Limit.prod_eval (argSum_eval v z) (argProd_eval v z) _ hz.degree,hv,w_end,add_zero,
      pow_mul,neg_sq,one_pow,one_pow] at he
    exact he.symm
  have hh : pair α (A α) v = 1 := tendsto_nhds_unique_of_eventuallyEq
    (ht.mono_left nhdsWithin_le_nhds) tendsto_const_nhds he
  exact left_ne_zero_of_mul (hh.trans_ne one_ne_zero)

theorem delta_deriv (hm : 2 ≤ m) (hd : d.Coprime m) :
    deriv (δ m) (angle d m) ≠ 0 := by
  let α := angle d m
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hz : sinh (m*α) = 0 := by
    have h := delta_zero (by omega : 0 < m) d
    rw [δ,div_eq_zero_iff] at h
    exact h.resolve_right hs
  have hc : cosh (m*α) ≠ 0 := by
    intro e
    have h := cosh_sq_sub_sinh_sq (m*α)
    rw [e,hz] at h;norm_num at h
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hp := ((hasDerivAt_id' α).const_mul (m:ℂ)).csinh.div (hasDerivAt_sinh α) hs
  change deriv (fun t => sinh (m*t)/sinh t) α ≠ 0
  erw [hp.deriv]
  simp [hz,hs,hc,hn]

theorem vanishing_product {α : ℂ} {a b : ℂ → ℂ}
    (ha : AnalyticAt ℂ a α) (hb : AnalyticAt ℂ b α) (ea : a α = 0) (eb : b α = 0) :
    Tendsto (fun z => a z * b z / (z-α)) (𝓝[≠] α) (𝓝 0) := by
  have hd := ha.differentiableAt.hasDerivAt.mul hb.differentiableAt.hasDerivAt
  simp only [ea,eb,mul_zero,zero_mul,add_zero] at hd
  exact FirstOrder.slope_zero hd (by simp [ea])

theorem RegularPair.common_shift (h : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m)
    (ha : (A (angle d m)).eval (s (v+angle d m/2)) = 0)
    (hb : (A (angle d m)).eval (s (v-angle d m/2)) = 0)
    (hc : (B (angle d m)).eval (s (v+angle d m/2)) = 0)
    (he : (B (angle d m)).eval (s (v-angle d m/2)) = 0) : sinh v = 0 := by
  let α := angle d m
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hp := Family.plus (η:=id) (x:=α) analyticAt_id v
  have hn := Family.minus (η:=id) (x:=α) analyticAt_id v
  have H := ((vanishing_product (h.second.value hp) (h.first.value hn) hc hb).sub
    (vanishing_product (h.second.value hn) (h.first.value hp) he ha)).const_mul (1+s v)
  have hδ := FirstOrder.slope_zero (Family.delta (η:=id) analyticAt_id hs m).differentiableAt.hasDerivAt
    (delta_zero (by omega : 0 < m) d)
  have ht := ((hp.sub hn).mul ((analyticAt_const (v:=((X:ℂ[X])^(2*n)).eval (s v))).sub
    (((analyticAt_const (v:=(1:ℂ))).mul (h.first.value hp)).mul (h.first.value hn)))).continuousAt.tendsto
  have ht' := hδ.mul (ht.mono_left nhdsWithin_le_nhds)
  have hi : deriv (δ m) α * ((s (v+α/2)-s (v-α/2)) *
      (((X:ℂ[X])^(2*n)).eval (s v) -
       1*(A α).eval (s (v+α/2))*(A α).eval (s (v-α/2)))) =
      (1+s v)*(0-0) := by
    apply tendsto_nhds_unique_of_eventuallyEq ht' H
    filter_upwards [h.scaled hm hd] with z hz
    dsimp only [id,Pi.sub_apply,Pi.mul_apply]
    rw [div_mul_eq_mul_div,←mul_assoc,←sub_div,←mul_div_assoc,hz v]
    unfold angle
    ring
  simp only [α,ha,mul_zero,zero_mul,sub_zero,eval_pow,eval_X] at hi
  by_contra hv
  have hco : cosh v ≠ 0 := by
    intro hz
    apply h.endpoint (v:=v) _ ha
    have hh := cosh_shift v
    rw [hz,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    linear_combination hh
  rw [two_shifts] at hi
  exact (mul_ne_zero (delta_deriv hm hd) (mul_ne_zero
    (by exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hv) hco) hs)
    (pow_ne_zero _ (pow_ne_zero 2 hv)))) hi

theorem RegularPair.coprime (h : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m) {R P V : ℂ[X]}
    (hA : A (angle d m) = R * P.comp (orbitLambda m d))
    (hB : B (angle d m) = R * V.comp (orbitLambda m d)) :
    IsCoprime P V := by
  have hm' : 0 < m := by omega
  let α := angle d m
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_contra! hx
  have hx1 : P.eval x = 0 := by simpa using hx.1
  have hx2 : V.eval x = 0 := by simpa using hx.2
  have hy : (orbitEll m d - C x).degree ≠ 0 := by
    intro he
    have ht := natDegree_eq_of_degree_eq_some (n:=0) he
    rw [natDegree_sub_C] at ht
    exact (ell_pos hm' d).ne' ht
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_root _ hy
  rw [IsRoot.def,eval_sub,eval_C,sub_eq_zero] at hy
  obtain ⟨v,hv⟩ := sinh_sq_surj 0 y
  have hv' : s v = y := by simpa only [s,zero_div,add_zero] using hv
  have hv0 (w : ℂ) (hw : (orbitEll m d).eval (s w) = x) : sinh w = 0 := by
    obtain ⟨hm1,hm2⟩ := orbit_values (angle_eq hm' d) w
    refine h.common_shift hm hd ?_ ?_ ?_ ?_ <;>
      simp only [hA,hB,eval_mul,eval_comp,hm1,hm2,hw,hx1,hx2,mul_zero]
  have h1 := hv0 v (by rw [hv',hy])
  have h2 := hv0 (v+α) (by
    have h3 := orbitZ_shift (angle_eq hm' d) v 1
    rw [Nat.cast_one,one_mul] at h3
    rw [orbitEll,eval_mul,eval_C,eval_sub,eval_C]
    unfold α
    rw [h3,hv']
    simpa only [orbitEll,eval_mul,eval_sub,eval_C] using hy)
  apply hs
  calc
    _ = sinh ((v+α)-v) := by rw [add_sub_cancel_left]
    _ = 0 := by rw [sinh_sub,h1,h2];ring

end XXZ.Step61.Site


