import XXZ.PhaseThreeChartExact
import XXZ.PhaseThreeChartInverse
noncomputable section
section
-- Slope
/-! Derivatives of bounded degree polynomial families are computed in the
fixed coefficient spaces. No analytic structure on ℂ[X] is required. -/
open Polynomial Complex Finset
open scoped Topology
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {P Q : ℂ → ℂ[X]} {U V : ℂ[X]}

structure Slope (P : ℂ → ℂ[X]) (U : ℂ[X]) : Prop where
  values : ∀ z, HasDerivAt (fun t : ℂ => (P t).eval z) (U.eval z) 0

theorem Family.slope (hp : Family P 0) :
    ∃ U, Slope P U ∧ ∀ i, HasDerivAt (fun t => (P t).coeff i) (U.coeff i) 0 := by
  obtain ⟨N,hN⟩ := hp.bounded
  let a (i : ℕ) := deriv (fun t => (P t).coeff i) 0
  let U := pack N a
  have ha (i : ℕ) : HasDerivAt (fun t => (P t).coeff i) (a i) 0 :=
    (hp.coeff i).differentiableAt.hasDerivAt
  have hz (i : ℕ) (hi : N < i) : a i = 0 := by
    have he : (fun t => (P t).coeff i) = fun _ => 0 := by
      funext t
      exact coeff_eq_zero_of_natDegree_lt ((hN t).trans_lt hi)
    exact (ha i).unique (by rw [he]; exact hasDerivAt_const _ _)
  have hU (i : ℕ) : U.coeff i = a i := coeff_pack N a hz i
  have hd : U.natDegree ≤ N :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hU i).trans (hz i hi)
  refine ⟨U,⟨fun z => ?_⟩,fun i => by rw [hU];exact ha i⟩
  simp only [fun t => eval_eq_sum_range' (Nat.lt_succ_of_le (hN t)) (x:=z),
    eval_eq_sum_range' (Nat.lt_succ_of_le hd) (x:=z),hU]
  exact HasDerivAt.fun_sum fun i _ => (ha i).mul_const _

theorem Slope.unique (h : Slope P U) (g : Slope P V) : U = V := by
  apply positive_ext
  exact fun t _ => (h.values (s t)).unique (g.values (s t))

theorem Slope.coeff (h : Slope P U) (hp : Family P 0) (i : ℕ) :
    HasDerivAt (fun t => (P t).coeff i) (U.coeff i) 0 := by
  obtain ⟨V,hv,hh⟩ := hp.slope
  rw [h.unique hv]
  exact hh i

theorem Slope.poly (h : Slope P U) (g : Slope Q V) :
    Slope (fun t => P t * Q t) (Q 0*U+P 0*V) := by
  constructor; intro z
  simp only [eval_mul,eval_add]
  simpa only [mul_comm (U.eval z)] using! (h.values z).mul (g.values z)

theorem Slope.compose (h : Slope P U) (B : ℂ[X]) :
    Slope (fun t => (P t).comp B) (U.comp B) := by
  constructor; intro z
  simp only [eval_comp]
  exact h.values _

theorem Slope.add (h : Slope P U) (g : Slope Q V) :
    Slope (fun t => P t + Q t) (U+V) := by
  constructor; intro z
  simp only [eval_add]
  exact (h.values z).add (g.values z)

theorem Slope.of_coeff_zero (hp : Family P 0)
    (hc : ∀ i, HasDerivAt (fun t => (P t).coeff i) 0 0) : Slope P 0 := by
  obtain ⟨U,hu,hh⟩ := hp.slope
  rwa [show U = 0 by ext i;rw [coeff_zero];exact (hh i).unique (hc i)] at hu

theorem Slope.small (h : Slope P U) (hp : Family P 0) {a : ℕ}
    (he : ∀ t, (P t).Monic) (hd : ∀ t, (P t).natDegree = a) :
    U.degree < (a : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro i hi
  have hs : (fun t => (P t).coeff i) = fun _ => (if i = a then 1 else 0) := by
    funext t
    split
    next hi' => rw [hi',←hd t,coeff_natDegree,(he t).leadingCoeff]
    next hi' => exact coeff_eq_zero_of_natDegree_lt ((hd t).trans_lt (lt_of_le_of_ne hi (Ne.symm hi')))
  exact (h.coeff hp i).unique (by rw [hs];exact hasDerivAt_const _ _)

theorem Slope.shift {I : Type} [Fintype I] (l : (I → ℂ) →ₗ[ℂ] ℂ[X]) (x y : I → ℂ) :
    Slope (fun t : ℂ => C 1 * l (x + t • y)) (l y) := by
  constructor;intro z
  simp only [map_add,map_smul,smul_eq_C_mul,map_one,one_mul,eval_add,eval_mul,eval_C]
  simpa using (hasDerivAt_id' (0:ℂ)).mul_const ((l y).eval z) |>.const_add ((l x).eval z)

end XXZ.Step61.Chart

end
section
-- Kernel

/-! The same complement works for the two inverse problems. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k a b r : ℕ} {R B V : ℂ[X]}

def TransverseAt (d : ℕ) (R B V : ℂ[X]) (w : Normal n m k r) :=
  ∀ z, EqualShifts ((B.comp (orbitLambda m d))*rightMap w z -
      (V.comp (orbitLambda m d))*leftMap w z) R (angle d m) → z = 0

theorem transverse_at {w : Normal n m k r}
    (h : Size R (B.comp (orbitLambda m d)) (V.comp (orbitLambda m d))
      (n-r*m) (n+r*m) (high n m k))
    (hi : Function.Injective w)
    (hc : IsCompl (LinearMap.ker ((bracket (angle d m) R _).comp (differential h)))
      (LinearMap.range w)) : TransverseAt d R B V w := by
  intro z he
  have hx : w z ∈ LinearMap.ker ((bracket (angle d m) R _).comp (differential h)) := by
    refine LinearMap.mem_ker.mpr ?_
    funext u
    exact sub_eq_zero.mpr (he u)
  apply hi
  rw [map_zero]
  exact (Submodule.disjoint_def.mp hc.disjoint) _ hx (LinearMap.mem_range_self w z)

theorem transverse_gives_zero {w : Normal n m k r} (hm : 0 < m)
    (hs : TransverseAt d R B V w)
    (hc : IsCoprime B V) (hr : R ≠ 0)
    {U G J : ℂ[X]} {z : Coordinates n m k} (hu : U.degree < R.degree)
    (hx : B.comp (orbitLambda m d) * U + R * G.comp (orbitLambda m d) + leftMap w z = 0)
    (hy : V.comp (orbitLambda m d) * U + R * J.comp (orbitLambda m d) + rightMap w z = 0) :
    z = 0 ∧ U = 0 ∧ G = 0 ∧ J = 0 := by
  have hz : z = 0 := by
    apply hs
    rw [eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hx),
      eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hy)]
    intro u
    simp only [eval_sub,eval_mul,eval_neg,eval_add,eval_comp,
      (orbit_values (angle_eq hm d) u).1,(orbit_values (angle_eq hm d) u).2]
    ring
  subst z
  simp only [map_zero,add_zero] at hx hy
  refine ⟨rfl,tangent_injective (Z:=orbitLambda m d) (lambda_pos hm d) hr hc hu
    (by rw [degree_zero];exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hr)) ?_ ?_⟩
  · simpa using hx
  · simpa using hy

theorem zero_of_sample {P : ℂ[X]} (hd : P.natDegree < 2*n) (h : sample n P = 0) :
    P = 0 := by
  apply recover (n:=n) hd.le (by simp)
  · rw [coeff_eq_zero_of_natDegree_lt hd,coeff_zero]
  · rw [h]
    funext i
    simp [sample]

set_option maxHeartbeats 950000 in
theorem regular_normal {x : Param n m k r} {w : Normal n m k r}
    (hm : 2 ≤ m) (hd : d.Coprime m) (hz : x.2.2 = 0)
    (h : Size (monic x.1) ((first x.2.1).comp (orbitLambda m d))
      ((v0 d (angle d m) x).comp (orbitLambda m d)) (n-r*m) (n+r*m) (high n m k))
    (ht : TransverseAt d (monic x.1) (first x.2.1) (v0 d (angle d m) x) w) :
    Function.Injective (normalMap w d (angle d m,x)) := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  apply (injective_iff_map_eq_zero _).mpr
  intro z he
  rw [normal_apply w d (angle d m,x) hs z] at he
  simp only [linearW,qMove,hz,map_zero,mul_zero,add_zero,q0,t0,linear_term hm' hs] at he
  let U := (first x.2.1).comp (orbitLambda m d)*rightMap w z -
    (v0 d (angle d m) x).comp (orbitLambda m d)*leftMap w z
  have hu : U.degree < (high n m k : WithBot ℕ) := by exact h.bound (w z)
  by_cases hh : U = 0
  · apply ht
    change EqualShifts U _ _
    rw [hh]
    intro u
    simp
  have hdeg := (natDegree_lt_iff_degree_lt hh).mpr hu
  have hh' := (monic_degree x.1).2
  have he' : (W (angle d m) U (monic x.1)).natDegree < 2*n := by
    exact (W_le hs _ _).trans_lt (by unfold high at hdeg;omega)
  exact ht z (w_shift (zero_of_sample (n:=n) (P:=W (angle d m) U (monic x.1)) he' he))

end XXZ.Step61.Chart

end
section
-- Flat

/-! A vanishing variation in the two coefficient arrays, accounting for
the omitted term of degree p and the variable scalar at p < b. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {p b : ℕ} {Q T : ℂ → ℂ[X]} {a : ℂ → ℂ}

def Flat (Q : ℂ → ℂ[X]) := ∀ i, HasDerivAt (fun t => (Q t).coeff i) 0 0

theorem has_constant {f : ℂ → ℂ} {c : ℂ} (h : ∀ t, f t = c) :
    HasDerivAt f 0 0 := (funext h : f = fun _ => c).symm ▸ hasDerivAt_const _ _

theorem coord_flat (hp : p ≤ b)
    (ha : p = b → ∀ t, a t = 1) (hq : ∀ t, (Q t).Monic)
    (hd : ∀ t, (Q t).natDegree=p) (ht : ∀ t, (T t).natDegree ≤ b)
    (ht₀ : ∀ t, (T t).coeff p = 0) (ht₁ : p<b → ∃ c, ∀ t, (T t).coeff b = c)
    (he : HasDerivAt (fun t => coord p b (a t) (Q t) (T t)) 0 0) :
    HasDerivAt a 0 0 ∧ Flat Q ∧ Flat T := by
  refine ⟨?_,?_,?_⟩
  · rcases hp.eq_or_lt with h|h
    · exact has_constant (ha h)
    · simpa only [coord,Sum.elim_inr,↓reduceIte,Pi.zero_apply] using
        hasDerivAt_pi.mp he (Sum.inr ⟨p,h⟩)
  · intro i
    rcases lt_trichotomy i p with h|h|h
    · exact hasDerivAt_pi.mp he (Sum.inl ⟨i,h⟩)
    · apply has_constant (c:=1)
      intro t
      rw [h,←hd t,coeff_natDegree,(hq t).leadingCoeff]
    · exact has_constant fun t => coeff_eq_zero_of_natDegree_lt ((hd t).trans_lt h)
  · intro i
    by_cases heq : i = p
    · subst i
      exact has_constant ht₀
    rcases lt_trichotomy i b with h|h|h
    · simpa only [coord,Sum.elim_inr,if_neg heq,Pi.zero_apply] using
        hasDerivAt_pi.mp he (Sum.inr ⟨i,h⟩)
    · subst i
      obtain ⟨c,hc⟩ := ht₁ (hp.lt_of_ne (Ne.symm heq))
      exact has_constant hc
    · exact has_constant fun t => coeff_eq_zero_of_natDegree_lt ((ht t).trans_lt h)

theorem flat_coord (ha : HasDerivAt a 0 0) (hq : Flat Q) (ht : Flat T) (p b : ℕ) :
    HasDerivAt (fun t => coord p b (a t) (Q t) (T t)) 0 0 := by
  apply hasDerivAt_pi.mpr
  rintro (i|i)
  · exact hq i
  · simp only [coord,Sum.elim_inr,Pi.zero_apply]
    split
    · exact ha
    · exact ht i

theorem flat_canonical (d p : ℕ) (hq : Flat Q) (ht : Flat T) :
    Flat (fun z => canonical d p (Q z) (T z)) := by
  intro i
  simp only [canonical,coeff_C_mul,coeff_sub]
  simpa only [zero_mul,mul_zero,zero_add,sub_zero] using!
    ((ht i).sub ((ht p).mul (hq i))).const_mul (-(-1:ℂ)^d)

theorem flat_monic {a : ℕ} {x v : Fin a → ℂ}
    (he : Flat (fun t : ℂ => monic (x + t • v))) : v = 0 := by
  funext i
  have h := he i.val
  have hv : HasDerivAt (fun t : ℂ => x i+t*v i) (v i) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).mul_const (v i)).const_add (x i)
  simp only [monic_coeff,i.isLt,↓reduceDIte,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at h
  exact hv.unique h

theorem flat_center {k r : ℕ} {x v : Values k r} {D d : ℕ}
    (Z : ℂ[X]) (R : ℂ → ℂ[X])
    (ha : HasDerivAt (fun t : ℂ => Auxiliary.scalar (x + t • v)) 0 0)
    (hq : Flat (fun t : ℂ => first (x + t • v)))
    (ht : Flat (fun t : ℂ => restore D d (R t) Z (first (x+t • v)) (second ordinary (x+t • v)))) :
    v = 0 := by
  have he := flat_coord ha hq (flat_canonical d (k-r) hq ht) (k-r) (k+r)
  simp only [restore_coords] at he
  have hv : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x
  exact hv.unique he

end XXZ.Step61.Chart

end
section
-- RawKernel

/-! Injectivity of the derivative in the unscaled variables of (14). -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {w : Normal n m k r}

set_option maxHeartbeats 1200000 in
theorem raw_kernel {R B V : ℂ → ℂ[X]} (hm : 0 < m)
    (ht : TransverseAt d (R 0) (B 0) (V 0) w)
    (hc : IsCoprime (B 0) (V 0)) (hR : Family R 0) (hB : Family B 0)
    (hV : Family V 0) (h₀ : ∀ t, (R t).Monic) (h₁ : ∀ t, (R t).natDegree = n-k*m)
    (u z : Coordinates n m k)
    (hq : Slope (fun t => R t * (B t).comp (orbitLambda m d) +
      C 1 * leftMap w (u + t • z)) 0)
    (hv : Slope (fun t => R t * (V t).comp (orbitLambda m d) +
      C 1 * rightMap w (u + t • z)) 0) :
    z = 0 ∧ Flat R ∧ Flat B ∧ Flat V := by
  obtain ⟨U,hu,hu'⟩ := hR.slope
  obtain ⟨G,hg,hg'⟩ := hB.slope
  obtain ⟨J,hj,hj'⟩ := hV.slope
  have hd : U.degree < (R 0).degree := by
    rw [degree_eq_natDegree (h₀ 0).ne_zero,h₁ 0]
    exact hu.small hR h₀ h₁
  have hq' := ((hu.poly (hg.compose (orbitLambda m d))).add
    (Slope.shift (leftMap w) u z)).unique hq
  have hv' := ((hu.poly (hj.compose (orbitLambda m d))).add
    (Slope.shift (rightMap w) u z)).unique hv
  obtain ⟨hz,hu₀,hg₀,hj₀⟩ := transverse_gives_zero hm ht hc (h₀ 0).ne_zero hd hq' hv'
  subst U G J
  simp only [coeff_zero] at hu' hg' hj'
  exact ⟨hz,hu',hg',hj'⟩

set_option maxHeartbeats 1900000 in
theorem raw_regular (hm : 0 < m) (hk : k*m ≤ n) (hr : r ≤ k)
    (x : Param n m k r) (ht : TransverseAt d (monic x.1) (first x.2.1)
      (v0 d (angle d m) x) w)
    (hc : IsCoprime (first x.2.1) (v0 d (angle d m) x))
    (v : Param n m k r)
    (he : HasDerivAt (fun z : ℂ => raw w d (angle d m,x+z • v)) 0 0) : v = 0 := by
  let f (z : ℂ) := x + z • v
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add
    (analyticAt_id.smul analyticAt_const)
  have hq := fun z => qdata_move hm hk hr (f z) w d 1
  have hT := fun z => tdata_move hm hk hr w d (angle d m) 1 (f z)
  have ha := (Nat.mul_le_mul_right m hr).trans hk
  obtain ⟨ha',hQ',hT'⟩ := coord_flat (p:=n-r*m) (b:=n+r*m)
    (a:=fun z => Auxiliary.scalar (f z).2.1) (Q:=fun z => qMove w d 1 (f z))
    (T:=fun z => tMove w d (angle d m) 1 (f z)) (by omega)
    (fun h _ => scalar_one _ ((Nat.mul_eq_zero.mp (show r*m=0 by omega)).resolve_right hm.ne'))
    (fun z => (hq z).1) (fun z => (hq z).2) (fun z => (hT z).1) (fun z => (hT z).2.1)
    (fun h => ⟨_,fun z => (hT z).2.2 (Nat.pos_of_ne_zero (fun hr₀ => by simp [hr₀] at h))⟩) he
  have hQ := (Family.q0_at hf d).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.left_at w hf))
  have hT₁ := (Family.t0_at hf hm (η:=fun _ => angle d m) (d:=d) analyticAt_const rfl).add
    (Family.constMul (analyticAt_const (v:=(1:ℂ))) (Family.right_at w hf))
  have hR := Family.monic_at (x:=fun z => (f z).1) (analyticAt_fst.comp hf)
  have hB := Family.first_at (x:=fun z => (f z).2.1) (analyticAt_fst.comp (analyticAt_snd.comp hf))
  have hV := Family.v0_at hf hm (η:=fun _ => angle d m) (d:=d) analyticAt_const rfl
  have hf₀ : f 0 = x := by simp [f]
  obtain ⟨hz,hu,hg,hj⟩ := raw_kernel (w:=w) (d:=d) hm (by rw [hf₀];exact ht)
    (by rw [hf₀];exact hc) hR hB hV (fun _ => (monic_degree _).1)
    (fun _ => (monic_degree _).2) x.2.2 v.2.2 (Slope.of_coeff_zero hQ hQ')
    (Slope.of_coeff_zero hT₁ hT')
  simp only [v0,moveV,deform_origin hm hr] at hj
  exact Prod.ext (flat_monic (x:=x.1) hu) (Prod.ext
    (flat_center (x:=x.2.1) (D:=n-r*m) (d:=d) (orbitLambda m d)
      (fun z => monic (f z).1) ha' hg hj) hz)

end XXZ.Step61.Chart

end
