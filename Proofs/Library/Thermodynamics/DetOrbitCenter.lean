import XXZ.PhaseFourDetOrbitSlope

/-! Step 65 orbit §2 (3). Take one derivative in η. Keeping the
factor δ'(α) makes the original η derivatives of the two analytic
families appear without any change of parameter. -/
noncomputable section
open Complex Polynomial Filter
open scoped Topology
namespace XXZ.Step65.Orbits.Annulus
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site Step65.Det
variable {n m d N : ℕ} {A B : ℂ → ℂ[X]} {U V R P T : ℂ[X]} {v : ℂ}

theorem center_value (hm : 0 < m) (hP : P.natDegree < N) (hT : T.natDegree < N)
    (d : ℕ) (v : ℂ) :
    pair (angle d m) (R*P.comp (orbitLambda m d)) v +
      partialW N m d R P T (angle d m) v = (base m d 1 R P T).eval (s v) := by
  rw [partialW_origin hm hP hT]
  simp only [pair,base,eval_mul,eval_add,eval_C,eval_comp,eval_pow,eval_one,eval_X,
    Step61.Limit.prod_eval (argSum_eval v (angle d m)) (argProd_eval v (angle d m)) R rfl,
    (orbit_values (angle_eq hm d) v).1,(orbit_values (angle_eq hm d) v).2]
  ring

theorem center_slope (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : RegularPair n m d A B)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V)
    (hp : P.natDegree < N) (ht : T.natDegree < N)
    (h₀ : 0 < v.re) :
    deriv (δ m) (angle d m) *
      ((s v)^(2*n) - pair (angle d m) (A (angle d m)) v -
        partialW N m d R P T (angle d m) v) =
      (linearW (angle d m) (B (angle d m)) (A (angle d m)) U V).eval (s v) := by
  let α := angle d m
  let e (z : ℂ) := s (v+z/2)-s (v-z/2)
  let F (z : ℂ) := (s v)^(2*n)-pair z (A z) v-partialW N m d R P T z v
  have hm' : 0 < m := by omega
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  have he : e α ≠ 0 := by
    unfold e
    rw [two_shifts,←sinh_two_mul]
    exact mul_ne_zero (sinh_right (v:=2*v) (by simp;linarith)) hs
  have ha' : AnalyticAt ℂ e α := by unfold e s;fun_prop
  have hf : AnalyticAt ℂ F α :=
    (analyticAt_const.sub (h.first.pair_eval (η:=id) analyticAt_id v)).sub
      (Family.part_at (η:=id) (Family.const _) (Family.const _) (Family.const _) analyticAt_id
        N m d v)
  have hδ : AnalyticAt ℂ (δ m) α := Family.delta (η:=id) analyticAt_id hs m
  have hh : (fun z => δ m z*(e z*F z)) =ᶠ[𝓝 α]
      (fun z => (1+s v)*(detShift z (B z) (A z) v-detShift z (B α) (A α) v)) := by
    filter_upwards [eventually_nhdsWithin_iff.mp (h.scaled hm hd),
      (continuous_sinh.continuousAt (x:=α)).eventually_ne hs] with z hz hs'
    by_cases hza : z=α
    · subst z
      simp only [α,delta_zero hm' d,zero_mul,sub_self,mul_zero]
    have h₁ := hz hza v
    rw [eval_pow,eval_X,one_mul] at h₁
    have h₂ := partialW_scaled (m:=m) (R:=R) (d:=d) hs' h₀ hp ht
    have h₃ := W_eval z (R*T.comp (orbitLambda m d)) (R*P.comp (orbitLambda m d)) v
    rw [←h₂] at h₃
    unfold e F pair detShift
    rw [show A α = _ from ha,show B α = _ from hb]
    linear_combination h₁ - h₃
  have h₁ := hδ.differentiableAt.hasDerivAt.mul (ha'.mul hf).differentiableAt.hasDerivAt
  have h₂ := varying_det h.first h.second hu hv v
  have ht' := h₁.unique (h₂.congr_of_eventuallyEq hh)
  rw [show δ m α = 0 from delta_zero hm' d,zero_mul,add_zero,Pi.mul_apply,mul_left_comm] at ht'
  exact mul_left_cancel₀ he ht'

theorem center_equation (hm : 2 ≤ m) (hd : d.Coprime m)
    (h : RegularPair n m d A B)
    (ha : A (angle d m) = R*P.comp (orbitLambda m d))
    (hb : B (angle d m) = R*T.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope B (angle d m) V) :
    C (deriv (δ m) (angle d m)) * (X^(2*n)-base m d 1 R P T) =
      linearW (angle d m) (B (angle d m)) (A (angle d m)) U V := by
  apply positive_ext
  intro v he
  have hp : P.natDegree < P.natDegree+T.natDegree+1 := by omega
  have ht : T.natDegree < P.natDegree+T.natDegree+1 := by omega
  rw [eval_mul,eval_C,eval_sub,eval_pow,eval_X,
    ←center_value (R:=R) (by omega) hp ht,←ha,←sub_sub]
  exact center_slope hm hd h ha hb hu hv hp ht he

end XXZ.Step65.Orbits.Annulus
