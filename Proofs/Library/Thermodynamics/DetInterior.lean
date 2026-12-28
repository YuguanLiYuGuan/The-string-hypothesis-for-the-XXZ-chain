import XXZ.PhaseFourDetRank
import XXZ.PhaseThreeChartSlope
import XXZ.PhaseFourSiteCommon
import XXZ.PhaseFourDetActual

/-! Step 65 §2. The derivative of the actual Sylvester matrix.
We use the coefficientwise differentiation argument of
PhaseThreeChartSlope.Family.slope at an arbitrary complex parameter. -/
noncomputable section
open Polynomial Matrix Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step37 Step37.FcWronskian Step61.Chart Step61.Orbit Step61.Auxiliary
variable {n : ℕ} {A T : ℂ → ℂ[X]} {a : ℂ} {R p b U V : ℂ[X]}

structure PolySlope (A : ℂ → ℂ[X]) (a : ℂ) (U : ℂ[X]) : Prop where
  coeff : ∀ i, HasDerivAt (fun z => (A z).coeff i) (U.coeff i) a
  value : ∀ x, HasDerivAt (fun z => (A z).eval x) (U.eval x) a

theorem has_slope (h : Family A a) : ∃ U, PolySlope A a U := by
  obtain ⟨N,hN⟩ := h.bounded
  let c i := deriv (fun z => (A z).coeff i) a
  let U := pack N c
  have hc (i : ℕ) : HasDerivAt (fun z => (A z).coeff i) (c i) a :=
    (h.coeff i).differentiableAt.hasDerivAt
  have hz (i : ℕ) (hi : N < i) : c i = 0 := by
    have he : (fun z => (A z).coeff i) = fun _ => 0 := by
      funext z
      exact coeff_eq_zero_of_natDegree_lt ((hN z).trans_lt hi)
    exact (hc i).unique (by rw [he]; exact hasDerivAt_const _ _)
  have hU (i) : U.coeff i = c i := coeff_pack N c hz i
  have hd : U.natDegree ≤ N :=
    natDegree_le_iff_coeff_eq_zero.mpr fun i hi => (hU i).trans (hz i hi)
  refine ⟨U,fun i => by rw [hU];exact hc i,fun x => ?_⟩
  simp only [fun z => eval_eq_sum_range' (Nat.lt_succ_of_le (hN z)) (x:=x),
    eval_eq_sum_range' (Nat.lt_succ_of_le hd) (x:=x),hU]
  exact HasDerivAt.fun_sum fun i _ => (hc i).mul_const _

theorem PolySlope.bound (h : PolySlope A a U) (hd : ∀ᶠ z in 𝓝 a, (A z).natDegree ≤ n) :
    U.natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  apply (h.coeff i).unique
  apply (hasDerivAt_const a (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [hd] with z hz
  exact coeff_eq_zero_of_natDegree_lt (hz.trans_lt hi)

def scaledSylvester (n : ℕ) (A T : ℂ → ℂ[X]) (z : ℂ) := sylvester (A z) (-(T z)) n n

theorem analytic_sylvester (h : Family A a) (g : Family T a) (i j : Fin (n+n)) :
    AnalyticAt ℂ (fun z => scaledSylvester n A T z i j) a := by
  induction j using Fin.addCases with
  | left j =>
    simp only [scaledSylvester,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    split <;> [exact (g.coeff _).neg; exact analyticAt_const]
  | right j =>
    simp only [scaledSylvester,sylvester,Matrix.of_apply,Fin.addCases_right]
    split <;> [exact h.coeff _; exact analyticAt_const]

theorem first_sylvester (h : PolySlope A a U) (g : PolySlope T a V) :
    firstMatrix (scaledSylvester n A T) a = sylvester U (-V) n n := by
  ext i j
  apply HasDerivAt.deriv
  induction j using Fin.addCases with
  | left j =>
    simp only [scaledSylvester,sylvester,Matrix.of_apply,Fin.addCases_left,coeff_neg]
    split <;> [exact (g.coeff _).neg; exact hasDerivAt_const _ _]
  | right j =>
    simp only [scaledSylvester,sylvester,Matrix.of_apply,Fin.addCases_right]
    split <;> [exact h.coeff _; exact hasDerivAt_const _ _]

theorem order_sylvester (h : Reduced n R p b) (hA : Family A a) (hT : Family T a)
    (ha : A a = R*p) (ht : T a = R*b)
    (hu : PolySlope A a U) (hv : PolySlope T a V)
    (hU : U.natDegree ≤ n) (hV : V.natDegree ≤ n) (hc : IsCoprime R (p*V-b*U)) :
    meromorphicOrderAt (fun z => (scaledSylvester n A T z).det) a =
      ((R.natDegree:ℤ) : WithTop ℤ) := by
  have he : scaledSylvester n A T a = sylvester (R*p) (-(R*b)) n n :=
    by rw [scaledSylvester,ha,ht]
  rw [order_kernel (analytic_sylvester hA hT),he,h.dimension]
  rw [he,first_sylvester hu hv]
  exact h.normal hU hV hc

end XXZ.Step65.Det

end

/-! Step 65 §2, the first-order equation on the homogeneous branch.
Keep x₊ fixed at a root of R. This evaluates the variation
p d(δT) - b dQ without differentiating a chosen root. The case
y = -1 is excluded by the exact endpoint identity of PhaseFourSiteCommon. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site
variable {n m d : ℕ} {a : ℂ} {A T : ℂ → ℂ[X]} {P R L U V : ℂ[X]}

private theorem scaled_derivative {e f g p q r t : ℂ → ℂ} {u v : ℂ}
    (he : AnalyticAt ℂ e a) (hf : AnalyticAt ℂ f a) (hg : AnalyticAt ℂ g a)
    (hp : HasDerivAt p u a) (hq : HasDerivAt q v a)
    (hr : AnalyticAt ℂ r a) (ht : AnalyticAt ℂ t a)
    (ze : e a = 0) (zp : p a = 0) (zq : q a = 0)
    (h : ∀ᶠ z in 𝓝[≠] a, e z * f z = g z * (q z*r z-t z*p z)) :
    deriv e a * f a = g a * (v*r a-t a*u) := by
  have H : (fun z => e z * f z) =ᶠ[𝓝 a] (fun z => g z * (q z*r z-t z*p z)) := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with z hz
    by_cases ha : z = a
    · simp only [ha,ze,zp,zq,zero_mul,mul_zero,sub_zero]
    exact hz ha
  have h₁ := he.differentiableAt.hasDerivAt.mul hf.differentiableAt.hasDerivAt
  have h₂ := hg.differentiableAt.hasDerivAt.mul
    ((hq.mul hr.differentiableAt.hasDerivAt).sub (ht.differentiableAt.hasDerivAt.mul hp))
  simpa only [Pi.sub_apply,Pi.mul_apply,ze,zp,zq,zero_mul,mul_zero,zero_add,add_zero,sub_zero] using
    h₁.unique (h₂.congr_of_eventuallyEq H)

private theorem choose_argument (hs : sinh a ≠ 0) (x : ℂ) :
    ∃ u, s u = x ∧ sinh (u-a/2) ≠ 0 := by
  obtain ⟨v,hv⟩ := sinh_sq_surj 0 x
  have e : s v = x := by simpa [s] using hv
  rcases one_of_two hs v with h|h
  · refine ⟨-v,by simpa [s] using e,?_⟩
    rw [show -v-a/2 = -(v+a/2) by ring,sinh_neg]
    exact neg_ne_zero.mpr h
  exact ⟨v,e,h⟩

set_option maxHeartbeats 700000 in
theorem coprime_variation (h : RegularPair n m d A T) (hm : 2 ≤ m) (hd : d.Coprime m)
    (ha : A (angle d m) = R * P.comp (orbitLambda m d))
    (ht : T (angle d m) = R * L.comp (orbitLambda m d))
    (hu : PolySlope A (angle d m) U) (hv : PolySlope T (angle d m) V) :
    IsCoprime R (P.comp (orbitLambda m d) * V - L.comp (orbitLambda m d) * U) := by
  let α := angle d m
  have hm' : 0 < m := by omega
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ _ _).mpr
  intro x
  by_contra! hx
  have hr : R.eval x = 0 := by simpa using hx.1
  have he : P.eval ((orbitLambda m d).eval x) * V.eval x -
      L.eval ((orbitLambda m d).eval x) * U.eval x = 0 := by
    simpa [eval_comp] using hx.2
  obtain ⟨u,eu,hv₀⟩ := choose_argument hs x
  let w (z : ℂ) := u-z/2
  let y (z : ℂ) := s (w z-z/2)
  have hw : AnalyticAt ℂ (fun z => s (w z)) α := by unfold s w;fun_prop
  have hy : AnalyticAt ℂ y α := by unfold y s w;fun_prop
  have ha₀ : (A α).eval x = 0 := by rw [ha,eval_mul,hr,zero_mul]
  have ht₀ : (T α).eval x = 0 := by rw [ht,eval_mul,hr,zero_mul]
  have hw₀ (z : ℂ) : s (w z+z/2) = x := by unfold w; rw [sub_add_cancel,eu]
  have hc : cosh (w α) ≠ 0 := by
    intro hz
    apply h.endpoint (v:=w α) _ (by rw [hw₀];exact ha₀)
    have eh := cosh_shift (w α)
    rw [hz] at eh
    linear_combination eh
  have hn : x-y α ≠ 0 := by
    unfold y
    rw [←hw₀ α,two_shifts]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hv₀) hc) hs
  let f (z : ℂ) := (x-y z) * (s (w z)^(2*n)-(A z).eval x * (A z).eval (y z))
  have hf : AnalyticAt ℂ f α :=
    (analyticAt_const.sub hy).mul ((hw.pow _).sub
      ((h.first.value analyticAt_const).mul (h.first.value hy)))
  have hf₀ : f α ≠ 0 := by
    unfold f
    rw [ha₀,zero_mul,sub_zero]
    exact mul_ne_zero hn (pow_ne_zero _ (pow_ne_zero _ hv₀))
  have hδ : AnalyticAt ℂ (δ m) α := Family.delta (η:=id) analyticAt_id hs m
  have h₁ := scaled_derivative hδ hf ((analyticAt_const (v:=(1:ℂ))).add hw)
    (hu.value x) (hv.value x) (h.first.value hy) (h.second.value hy)
    (delta_zero hm' d) ha₀ ht₀ (by
      filter_upwards [h.scaled hm hd] with z hz
      simpa only [Pi.add_apply,f,y,hw₀,eval_pow,eval_X,one_mul,mul_assoc] using hz (w z))
  have hz : (orbitLambda m d).eval (y α) = (orbitLambda m d).eval x := by
    obtain ⟨e₁,e₂⟩ := orbit_values (angle_eq hm' d) (w α)
    rw [hw₀ α] at e₁
    exact e₂.trans e₁.symm
  have h₂ : V.eval x * (A α).eval (y α) - (T α).eval (y α) * U.eval x = 0 := by
    rw [ha,ht,eval_mul,eval_mul,eval_comp,eval_comp,hz]
    linear_combination R.eval (y α) * he
  rw [h₂,mul_zero] at h₁
  exact (mul_ne_zero (delta_deriv hm hd) hf₀) h₁

end XXZ.Step65.Det

end

/-! Step 65 §2. At a primitive interior angle of denominator m,
the order of det B on every physical branch is -m deg P. The polynomial
P is the one in the actual factorization of AtAngle. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Det
open Step33 Step37 FcWronskian Step60.Fusion Step61.Orbit Step61.Chart Step61.Site
variable {n m d : ℕ} {A T₁ : ℂ → ℂ[X]} {P R L : ℂ[X]}

theorem reduced_center (h : RegularPair n m d A T₁) (hm : 2 ≤ m) (hd : d.Coprime m)
    (ha : A (angle d m) = R * P.comp (orbitLambda m d))
    (ht : T₁ (angle d m) = R * L.comp (orbitLambda m d)) :
    Reduced n R (P.comp (orbitLambda m d)) (L.comp (orbitLambda m d)) := by
  have hn := h.center.monic.ne_zero
  rw [ha] at hn
  have hr := left_ne_zero_of_mul hn
  have hp := right_ne_zero_of_mul hn
  have hD := h.center.degree
  rw [ha,natDegree_mul hr hp] at hD
  refine ⟨hr,hp,?_,(add_comm _ _).trans hD,(h.coprime hm hd ha ht).map
    (compRingHom (orbitLambda m d))⟩
  by_cases he : L.comp (orbitLambda m d) = 0
  · simp [he]
  have hb := h.center.upper
  rw [ht,natDegree_mul hr he] at hb
  omega

theorem order_scaled (h : RegularPair n m d A T₁) (hm : 2 ≤ m) (hd : d.Coprime m)
    (ha : A (angle d m) = R * P.comp (orbitLambda m d))
    (ht : T₁ (angle d m) = R * L.comp (orbitLambda m d)) :
    meromorphicOrderAt (fun z => (scaledSylvester n A T₁ z).det) (angle d m) =
      ((R.natDegree:ℤ) : WithTop ℤ) := by
  obtain ⟨U,hu⟩ := has_slope h.first
  obtain ⟨V,hv⟩ := has_slope h.second
  refine order_sylvester (reduced_center h hm hd ha ht) h.first h.second ha ht hu hv
    (hu.bound (h.monic.mono fun _ hz => hz.1.le)) (hv.bound ?_)
    (coprime_variation h hm hd ha ht hu hv)
  filter_upwards [eventually_nhdsWithin_iff.mp (h.equation.and (Jac.delta_event hm hd))]
    with z hz
  by_cases h₀ : z = angle d m
  · rw [h₀]; simpa using h.center.upper
  obtain ⟨he,_,hn⟩ := hz h₀
  have hh := he.upper
  rw [natDegree_C_mul (inv_ne_zero hn)] at hh
  simpa using hh

theorem scale_det {w : Index n → ℂ} {c : ℂ} :
    (sylvester (Q n w) (-(C c * FcWronskian.T n w)) n n).det =
      c^n * (B w).det := by
  rw [←mul_neg]
  exact resultant_C_mul_right _ _ _ _ _

variable {H : ℂ → FcMat n} {q t : Word n → ℂ → ℂ[X]} {w : Word n → ℂ → Index n → ℂ}
    {b j : Word n → ℤ} {O : Step34.Mat n} {τ : Word n → ℂ → ℂ → ℂ}

theorem AtNode.order_B (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m)
    (i : Word n) (ha : q i (angle d m) = R * P.comp (orbitLambda m d))
    (ht : t i (angle d m) = R * L.comp (orbitLambda m d)) :
    b i = -(P.natDegree:ℤ)*m := by
  let a := angle d m
  have hδ : MeromorphicAt (δ m) a := meromorphicAt_of_meromorphicOrderAt_ne_zero
    (by rw [Jac.delta_simple hm hd];exact one_ne_zero)
  have hb := (related_B (h.coordinates i)).1
  have he : (fun z => (scaledSylvester n (q i) (t i) z).det) =ᶠ[𝓝[≠] a]
      δ m ^ n * (fun z => (B (w i z)).det) := by
    filter_upwards [h.polynomials] with z hz
    rw [scaledSylvester,(hz i).1,(hz i).2]
    exact scale_det
  have e := meromorphicOrderAt_congr he
  rw [order_scaled (g.solution i) hm hd ha ht,meromorphicOrderAt_mul (hδ.pow n) hb,
    meromorphicOrderAt_pow hδ,Jac.delta_simple hm hd,mul_one,h.sylvester i,
    ←WithTop.coe_natCast,←WithTop.coe_add,WithTop.coe_inj] at e
  have hs := (reduced_center (g.solution i) hm hd ha ht).size
  rw [natDegree_comp,lambda_deg] at hs
  have hd' := congrArg (fun l : ℕ => (l:ℤ)) hs
  push_cast at hd'
  linarith

theorem AtNode.levels (h : AtNode n m d H q t w b j)
    (g : Step61.Site.Homogeneous n m d O H q t τ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ R P L : Word n → ℂ[X], (∀ i,
      (R i).Monic ∧ (P i).Monic ∧ NoOrbit (orbitLambda m d) (R i) ∧
      q i (angle d m) = R i * (P i).comp (orbitLambda m d) ∧
      t i (angle d m) = R i * (L i).comp (orbitLambda m d) ∧
      IsCoprime (P i) (L i) ∧ n = (R i).natDegree + (P i).natDegree*m ∧
      b i = -((P i).natDegree:ℤ)*m) ∧
      ((poly n).rootMultiplicity (Angle.node m d:ℂ) : ℤ) =
        ∑ i, (j i + (P i).natDegree * (m:ℤ)) := by
  choose R P L hf using fun i => (g.solution i).center.factorization hm hd
  have he (i) : b i = -((P i).natDegree:ℤ)*m :=
    h.order_B g hm hd i (hf i).2.2.2.1 (hf i).2.2.2.2.1
  refine ⟨R,P,L,fun i => ?_,?_⟩
  · obtain ⟨hr,hp,ho,hq,ht,hn,-⟩ := hf i
    exact ⟨hr,hp,ho,hq,ht,(g.solution i).coprime hm hd hq ht,hn,he i⟩
  rw [h.multiplicity]
  exact Finset.sum_congr rfl fun i _ => by rw [he,neg_mul,sub_neg_eq_add]

end XXZ.Step65.Det
