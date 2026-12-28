import XXZ.PhaseFourSiteLift
import XXZ.PhaseFourSiteCoordinates
import XXZ.PhaseThreeAxisSingleton
import XXZ.PhaseFourSiteJet

/-! Step 61 resolve §4. On a set accumulating at the angle from Re η>0
the sampled reciprocal polynomials separate all columns. Thus two
different columns cannot give the same germ of Q. This fact by itself
does not rule out their having the same value at the angle. -/
noncomputable section
open Polynomial Matrix Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart
  Fixed.Comparison Arithmetic.Exterior Arithmetic.Axis

variable {n m d : ℕ} {U : Mat n} {H : ℂ → Sq n ℂ}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {α : ℂ} {v : ℂ → Word n → ℂ} {w : ℂ → Index n → ℂ}

def reciprocal (P : ℂ[X]) (n : ℕ) (y : ℂ) :=
  if y = 0 then 1 else (4*y)^n * P.eval ((y-1)^2/(4*y))

theorem Coordinates.baxter (h : Coordinates α v w) (y : ℂ) :
    Related α v (fun p => p.baxter y) (fun z => reciprocal (Q n (w z)) n y) := by
  by_cases hy : y = 0
  · subst y
    have e (p : Line n) : p.baxter 0 = 1 := by
      rw [Line.baxter,←coeff_zero_eq_eval_zero]
      exact (A_leading n p.w).2.2
    simp only [e,reciprocal]
    exact Related.const _
  simp only [Line.baxter,A_eval _ _ hy,reciprocal,ite_eq_right hy]
  exact (Related.const _).mul (Related.eval_input (b:=fun p => p.w ∘ Sum.inl)
    (c:=fun z => w z ∘ Sum.inl) (fun j => h (.inl j)) (Related.const _) 1)

def sampleMatrix (n : ℕ) (y z : ℂ) : Sq n ℂ :=
  ∑ j : Fin (2*n+1), y^j.val • normalizedBaxter n (exp (-z)) (min j.val (2*n-j.val))

theorem sample_action (n : ℕ) (y : ℂ) :
    RealAction (fun p => p.baxter y) (sampleMatrix n y) := by
  constructor
  · intro i j z
    simp only [sampleMatrix,normalizedBaxter,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    refine MeromorphicAt.fun_sum (fun k _ => (MeromorphicAt.const _ _).mul ?_)
    exact ((numeric_meromorphic _ z).inv).mul (numeric_meromorphic (cleared n _ i j) z)
  intro p
  have he : sampleMatrix n y p.η = Fixed.Comparison.A n (exp (-(p.η:ℂ))) y :=
    (value_sum n (norm_exp_small p.pos) y).symm.trans (value_real n p.pos y)
  rw [he]
  exact p.eigen_A y

theorem Homogeneous.sample (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (i : Word n) (y : ℂ) :
    ∀ᶠ z in 𝓝[≠] angle d m, sampleMatrix n y z *ᵥ column H i z =
      reciprocal (A i z) n y • column H i z := by
  obtain ⟨w,hw,hw'⟩ := h.coordinates hm hd i
  obtain ⟨_,M,hm,hf,hg⟩ := hw.baxter y
  filter_upwards [(sample_action n y).unique (N:=M) ⟨hm,hf⟩ _,hg,hw'] with z he hz hu
  rw [he,hz,hu.1]

theorem injective_columns {W : Sq n ℂ} (hw : IsUnit W.det)
    {c : Word n → Coords n} (hj : Joint n α c) (hs : ‖exp (-α)‖ < 1)
    (d : Word n → Coords n) (ha : ∀ i j, samples n α j *ᵥ (fun k => W k i) =
      d i j • (fun k => W k i)) : Function.Injective d := by
  have he (j : Fin (2*n+1)) : samples n α j * W = W * diagonal (fun i => d i j) := by
    apply Matrix.ext
    intro k i
    rw [mul_diagonal]
    exact (congrFun (ha i j) k).trans (mul_comm _ _)
  have hh (i : Word n) : ∃ k, d k = c i := by
    obtain ⟨r,hr,hr'⟩ := (Arithmetic.Exterior.sample_iff hs _).mp (hj.2 i)
    let t := W⁻¹ *ᵥ r
    have ht : W *ᵥ t = r := by unfold t;rw [mulVec_mulVec,mul_nonsing_inv _ hw,one_mulVec]
    have hn : t ≠ 0 := fun e => hr (by rw [←ht,e,mulVec_zero])
    obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
    change t k ≠ 0 at hk
    refine ⟨k,funext fun j => ?_⟩
    have hu : diagonal (fun l => d l j) *ᵥ t = c i j • t := by
      apply (Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det W).mpr hw))
      rw [mulVec_mulVec,←he,←mulVec_mulVec,mulVec_smul,ht,hr']
    exact mul_right_cancel₀ hk (by
      simpa only [mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun hu k)
  choose q hq using hh
  have hi : Function.Injective q := fun i j e =>
    hj.1 ((hq i).symm.trans ((congrArg d e).trans (hq j)))
  have hq' := (Finite.injective_iff_bijective.mp hi).2
  intro i j he'
  obtain ⟨a,rfl⟩ := hq' i
  obtain ⟨b,rfl⟩ := hq' j
  rw [hq,hq] at he'
  exact congrArg q (hj.1 he')

theorem joint_frequent (n : ℕ) (ha : α.re = 0) :
    ∃ᶠ z in 𝓝[≠] α, ‖exp (-z)‖ < 1 ∧ ∃ c, Joint n z c := by
  let S := {z : ℂ | 0 < z.re}
  have hp : IsPreconnected S := (convex_halfSpace_re_gt 0).isPreconnected
  have ho : IsOpen S := isOpen_lt continuous_const continuous_re
  have hs (z : ℂ) (hz : z ∈ S) : ‖exp (-z)‖ < 1 := by
    rw [norm_exp,neg_re,Real.exp_lt_one_iff,neg_lt_zero]
    exact hz
  intro h
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  let β := α + ↑(r/2)
  have hb : β ∈ S := by
    change 0 < β.re
    simpa [β,ha] using half_pos hr
  have hd : β ∈ Metric.ball α r := by
    rw [Metric.mem_ball,dist_eq_norm]
    simp only [β,add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  obtain ⟨z,hz,hz',hc⟩ := (((ho.eventually_mem hb).filter_mono nhdsWithin_le_nhds).and
    (((Metric.isOpen_ball.eventually_mem hd).filter_mono nhdsWithin_le_nhds).and
      (punctured_joint n (show (0:ℝ)<1 by norm_num)
        (show ((1:ℝ):ℂ) ∈ S by simp [S]) hp hs hb))).exists
  exact hr' hz' (show z ≠ α from fun e => (show 0 < z.re from hz).ne' ((congrArg Complex.re e).trans ha)) ⟨hs z hz,hc⟩

theorem Homogeneous.frequently_injective (h : Homogeneous n m d U H A B τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ᶠ z in 𝓝[≠] angle d m, Function.Injective (fun i => A i z) := by
  have he (i : Word n) (j : Fin (2*n+1)) := h.sample hm hd i j.val
  refine ((joint_frequent n (angle_re d m)).and_eventually
    ((h.frame.unit.filter_mono nhdsWithin_le_nhds).and
      (eventually_all.mpr fun i => eventually_all.mpr (he i)))).mono ?_
  rintro z ⟨⟨hs,c,hc⟩,hw,hy⟩
  have hi := injective_columns hw hc hs (fun i j => reciprocal (A i z) n j.val) (by
    intro i j
    rw [samples,value_sum _ hs];exact hy i j)
  intro i j h'
  exact hi (by simp only [h'])

end XXZ.Step61.Site

end

/-! Step 61 resolve §4. The remaining input concerns the derivative
of the transformed equation in the 2n independent site directions
at the physical centre only. It does not quantify over generic site
fibres. The two uses of this input are local uniqueness and the
order formula for the original, unscaled Jacobian. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d k : ℕ} {A B C D : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0}
    {a b : ℂ → Param n m k 0}

def Directions (d : ℕ) (w : Normal n m k 0) (p : Param n m k 0) :=
  ∀ y : Values n 0, ∃ v : Param n m k 0,
    HasDerivAt (fun t : ℂ => output w d (angle d m,p+t • v)) (baseEquiv n y) 0

theorem Directions.injective {p : Param n m k 0} (h : Directions d w p)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n) :
    Function.Injective (Jac.partialMap (output w d) (angle d m,p)) := by
  have he : finrank ℂ (Param n m k 0) = finrank ℂ (Limit.Point n) := by
    rw [param_dim (by omega) hk (Nat.zero_le k)]
    simp [Limit.Point,Limit.Id]
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=(Jac.partialMap (output w d) (angle d m,p)).toLinearMap) he).mpr
  intro y
  obtain ⟨v,hv⟩ := h ((baseEquiv n).symm y)
  have hl : HasDerivAt (fun t : ℂ => p+t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
  have ht := (Jac.partial_has (output_at w hm hd p)).comp_hasDerivAt_of_eq (0:ℂ) hl (by simp)
  rw [LinearEquiv.apply_symm_apply] at hv
  exact ⟨v,ht.unique hv⟩

theorem Lift.unique (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hb : Lift d C D w x b)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hr : Directions d w (a (angle d m))) :
    data n A B =ᶠ[𝓝 (angle d m)] data n C D := by
  let α := angle d m
  let p := a α
  have he : a α = b α :=
    one_limit hm hd h.bound (Nat.zero_le k) h.transverse ha.initial hb.initial
      (ha.solved.self_of_nhds.trans hb.solved.self_of_nhds.symm)
  have hi := hr.injective hm hd h.bound
  have hj (v : Param n m k 0)
      (ht : HasDerivAt (fun t : ℂ => output w d (α,p+t • v)) 0 0) : v=0 := by
    have hl : HasDerivAt (fun t : ℂ => p+t • v) v 0 := by
      simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add p
    have hh := (Jac.partial_has (output_at w hm hd p)).comp_hasDerivAt_of_eq (0:ℂ) hl (by simp)
    exact hi ((hh.unique ht).trans (map_zero _).symm)
  have hdim : finrank ℂ (Param n m k 0) = finrank ℂ (Limit.Point n) := by
    rw [param_dim (by omega) h.bound (Nat.zero_le k)]
    simp [Limit.Point,Limit.Id]
  obtain ⟨g,_,_,_,hg⟩ := invert_branch (output_at w hm hd p) hdim hj
  have hc : output w d (α,p) = baseOffset n := ha.solved.self_of_nhds
  rw [hc] at hg
  have ht : Tendsto (fun z => (z,baseOffset n)) (𝓝 α) (𝓝 (α,baseOffset n)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have hu : Tendsto b (𝓝 α) (𝓝 p) := by unfold p;rw [he];exact hb.analytic.continuousAt.tendsto
  filter_upwards [(ht.prodMk_nhds ha.analytic.continuousAt.tendsto).eventually hg,
    (ht.prodMk_nhds hu).eventually hg,ha.solved,hb.solved,ha.decoded,hb.decoded] with
    z h₁ h₂ h₃ h₄ h₅ h₆
  have hz : a z = b z := (h₁ h₃).trans (h₂ h₄).symm
  rw [←h₅,←h₆,hz]

theorem Lift.order (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hr : Directions d w (a (angle d m))) :
    let J := fun z => Jac.origJ n z (unscaled n (δ m z)⁻¹ (data n A B z))
    MeromorphicAt J (angle d m) ∧
      meromorphicOrderAt J (angle d m) = ((-((m:ℤ)-2)*k : ℤ) : WithTop ℤ) := by
  obtain ⟨hJ,hord⟩ := Jac.order_of_branch hm hd h.bound a ha.analytic ha.initial
    (hr.injective hm hd h.bound) (h.regular (by omega))
  have he : (fun z => Jac.origJ n z (unscaled n (δ m z)⁻¹
      (baseRaw w d (z,scaleParam (δ m z) (a z))))) =ᶠ[𝓝[≠] angle d m]
      (fun z => Jac.origJ n z (unscaled n (δ m z)⁻¹ (data n A B z))) := by
    filter_upwards [ha.decoded.filter_mono nhdsWithin_le_nhds] with z hz
    rw [hz]
  exact ⟨hJ.congr he,(meromorphicOrderAt_congr he).symm.trans hord⟩

def RegularAt (n m d : ℕ) (A B : ℂ → ℂ[X]) :=
  ∃ (k : ℕ) (w : Normal n m k 0) (x : Param n m k 0) (a : ℂ → Param n m k 0),
    Base d (A (angle d m)) (B (angle d m)) w x ∧ Lift d A B w x a ∧
      Directions d w (a (angle d m))

variable {U : Mat n} {H : ℂ → Sq n ℂ}
    {P V : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem Homogeneous.distinct (h : Homogeneous n m d U H P V τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hr : ∀ i, RegularAt n m d (P i) (V i)) :
    Function.Injective (fun i => (P i (angle d m), V i (angle d m))) := by
  intro i j e
  obtain ⟨k,w,x,a,hw,ha,hc⟩ := hr i
  have hw' : Base d (P j (angle d m)) (V j (angle d m)) w x := by
    rw [←(Prod.mk.inj e).1,←(Prod.mk.inj e).2]
    exact hw
  obtain ⟨b,hb⟩ := hw'.rescaled (h.solution j) hm hd
  have he := Lift.unique hw ha hb hm hd hc
  obtain ⟨z,hz,hij,hi,hj⟩ := ((h.frequently_injective hm hd).and_eventually
    ((he.and ((h.solution i).monic.and (h.solution j).monic)).filter_mono
      nhdsWithin_le_nhds)).exists
  apply hz
  have hh := congrArg (Auxiliary.first (p:=n) (b:=n)) hij
  exact (coord_first hi.monic hi.natDegree_eq 1 n (V i z)).symm.trans
    (hh.trans (coord_first hj.monic hj.natDegree_eq 1 n (V j z)))
end XXZ.Step61.Site

end

/-! Step 61 resolve §4. Differentiate in the independent source
coordinates at the homogeneous chain. At a fixed parameter this
uses the identity of maps in output_regular. To evaluate the
quotient at the exceptional angle we first keep the factor δ,
then apply the product rule. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Site
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary

section Linear
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F] {α : ℂ}

omit [FiniteDimensional ℂ E] in
theorem partial_diff {f : ℂ × E → F} {p : ℂ → ℂ × E} (hp : AnalyticAt ℂ p α)
    (h : AnalyticAt ℂ f (p α)) :
    DifferentiableAt ℂ (fun z => Jac.partialMap f (p z)) α :=
  (h.fderiv.comp hp).differentiableAt.clm_comp (differentiableAt_const _)

theorem solve_diff {f : ℂ → E →L[ℂ] F} {b : ℂ → F}
    (hf : DifferentiableAt ℂ f α) (hb : DifferentiableAt ℂ b α)
    (he : finrank ℂ E = finrank ℂ F) (hi : Function.Injective (f α)) :
    ∃ u : ℂ → E, DifferentiableAt ℂ u α ∧ ∀ᶠ z in 𝓝 α, f z (u z) = b z := by
  have hu : Function.Bijective (f α).toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩
  let e := (LinearEquiv.ofBijective (f α).toLinearMap hu).toContinuousLinearEquiv
  let D := fun z => e.symm.toContinuousLinearMap.comp (f z)
  have hd : DifferentiableAt ℂ D α := (differentiableAt_const _).clm_comp hf
  have h0 : D α = 1 := by
    ext x
    exact e.symm_apply_apply x
  have hm : IsUnit (D α) := by rw [h0];exact isUnit_one
  have hI := (differentiableAt_inverse (𝕜:=ℂ) hm).comp α hd
  refine ⟨fun z => Ring.inverse (D z) (e.symm (b z)),
    hI.clm_apply (e.symm.toContinuousLinearMap.differentiableAt.comp α hb),?_⟩
  have hne : ∀ᶠ z in 𝓝 α, IsUnit (D z) :=
    hd.continuousAt.eventually (Units.isOpen.eventually_mem hm)
  filter_upwards [hne] with z hz
  apply e.symm.injective
  exact DFunLike.congr_fun (Ring.mul_inverse_cancel (D z) hz) (e.symm (b z))

omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ F] in
theorem divide_derivative {f : ℂ → E →L[ℂ] F} {b : ℂ → E} {g : ℂ → ℂ} {y : F}
    (hf : DifferentiableAt ℂ f α) (hb : DifferentiableAt ℂ b α)
    (hg : DifferentiableAt ℂ g α) (hn : deriv g α ≠ 0)
    (h0 : b α = 0) (he : ∀ᶠ z in 𝓝 α, f z (b z) = g z • y) :
    ∃ v, f α v = y := by
  have h := (hf.hasDerivAt.clm_apply hb.hasDerivAt).unique
    ((hg.hasDerivAt.smul_const y).congr_of_eventuallyEq he)
  rw [h0,map_zero,zero_add] at h
  exact ⟨(deriv g α)⁻¹ • deriv b α,by rw [map_smul,h,inv_smul_smul₀ hn]⟩

end Linear

variable {n m d k : ℕ} {A B : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0} {a : ℂ → Param n m k 0}

/-- At fixed source, these are the diagonal entries of the first
variations of Q and δT. The differentiated unscaled equation is
tested only away from the angle. -/
def SiteVariation (n m d : ℕ) (A B : ℂ → ℂ[X]) :=
  ∀ y : Values n 0, ∃ e : ℂ → Values n 0, DifferentiableAt ℂ e (angle d m) ∧
    ∀ᶠ z in 𝓝[≠] angle d m, Jac.partialMap
      (fun p : ℂ × Values n 0 => original n p.1 p.2)
      (z,unscaled n (δ m z)⁻¹ (data n A B z))
      (unscaled n (δ m z)⁻¹ (e z)) = y

def multiply (c : ℂ) (v : Param n m k 0) : Param n m k 0 := (c • v.1,c • v.2.1,v.2.2)

theorem scale_multiply (c : ℂ) (v : Param n m k 0) : scaleParam c (multiply c v) = c • v := rfl

theorem partial_output {z : ℂ} (p v : Param n m k 0)
    (hm : 0 < m) (hs : sinh z ≠ 0) (hp : δ m z ≠ 0) (hk : k*m ≤ n)
    (ho : AnalyticAt ℂ (output w d) (z,p))
    (hr : AnalyticAt ℂ (baseRaw w d) (z,scaleParam (δ m z) p)) :
    Jac.partialMap (output w d) (z,p) (multiply (δ m z) v) = δ m z • baseEquiv n
      (Jac.partialMap (fun y : ℂ × Values n 0 => original n y.1 y.2)
        (z,unscaled n (δ m z)⁻¹ (baseRaw w d (z,scaleParam (δ m z) p)))
        (unscaled n (δ m z)⁻¹ (Jac.partialMap (baseRaw w d) (z,scaleParam (δ m z) p) v))) := by
  let s := (Jac.scaling n m k 0 (δ m z)).toContinuousLinearMap
  let u := (unscaled n (δ m z)⁻¹).toContinuousLinearMap
  let t := (baseEquiv n).toLinearMap.toContinuousLinearMap
  have h1 := (Jac.partial_has hr).comp (f:=s) p s.hasFDerivAt
  have h2 := u.hasFDerivAt.comp p h1
  have h3 := (Jac.partial_has (analytic_original n z (u (baseRaw w d (z,s p))))).comp
    (f:=u ∘ (fun y => baseRaw w d (z,y)) ∘ s) p h2
  have h4 := (t.hasFDerivAt.comp p h3).add_const (baseOffset n)
  have ht := Jac.partial_has ho
  rw [show (fun y => output w d (z,y)) = _ from funext (output_regular hm hs hp hk w d)] at ht
  have he := DFunLike.congr_fun (ht.unique h4) (multiply (δ m z) v)
  simp only [ContinuousLinearMap.comp_apply] at he
  rw [show s (multiply (δ m z) v) = δ m z • v from rfl] at he
  simp only [map_smul] at he
  exact he

theorem normal_inj (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m)
    (v : Param n m k 0)
    (hv : Jac.partialMap (output w d) (angle d m,a (angle d m)) (multiply 0 v) = 0) :
    multiply 0 v = 0 := by
  have hi := regular_normal hm hd h.origin
    (size_encode (by omega) h.bound (Nat.zero_le k) d x) h.transverse
  let α := angle d m
  let p := a α
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  have hl : HasDerivAt (fun t : ℂ => p+t • multiply 0 v) (multiply 0 v) 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const (multiply 0 v)).const_add p
  have ht := (Jac.partial_has (output_at w hm hd p)).comp_hasDerivAt_of_eq (0:ℂ) hl (by simp)
  rw [hv] at ht
  have he (t : ℂ) : output w d (α,p+t • multiply 0 v) =
      part w d (α,x) + normalMap w d (α,x) (p.2.2+t • v.2.2) := by
    rw [linear_output hs,show δ m α = 0 from delta_zero (by omega) d]
    have h0 : scaleParam 0 (p+t • multiply 0 v) = x := by
      simpa only [scaleParam,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,multiply,
        zero_smul,smul_zero,add_zero] using (show scaleParam 0 p = x from ha.initial)
    rw [h0];rfl
  let L := (normalMap w d (α,x)).toContinuousLinearMap
  have hL := (L.hasFDerivAt.comp_hasDerivAt (0:ℂ)
    (line_has_deriv p.2.2 v.2.2)).const_add (part w d (α,x))
  have hz : normalMap w d (α,x) v.2.2 = 0 :=
    (hL.congr_of_eventuallyEq (Eventually.of_forall he)).unique ht
  have hh := hi (hz.trans (map_zero _).symm)
  simp [multiply,hh]

end XXZ.Step61.Site

end

/-! Step 61 resolve §4, the right inverse. Use analytic continuation
of the *untransformed* first variations in the site variables. The
division by δ in the transverse derivative is justified by its simple
zero and injectivity of the normal derivative. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Site
open Step33 Step34 Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary
  Fixed.Comparison

variable {n m d k : ℕ} {A B : ℂ → ℂ[X]}
    {w : Normal n m k 0} {x : Param n m k 0} {a : ℂ → Param n m k 0}

theorem Lift.directions (h : Base d (A (angle d m)) (B (angle d m)) w x)
    (ha : Lift d A B w x a) (hm : 2 ≤ m) (hd : d.Coprime m) (hv : SiteVariation n m d A B) :
    Directions d w (a (angle d m)) := by
  intro y
  let α := angle d m
  let l := fun z => (z,scaleParam (δ m z) (a z))
  let q := fun z => (z,a z)
  let L := fun z => Jac.partialMap (baseRaw w d) (l z)
  let F := fun z => Jac.partialMap (output w d) (q z)
  have hm' : 0 < m := by omega
  have hl : AnalyticAt ℂ l α := Jac.scaled_analytic hm hd ha.analytic
  have hl' : l α = (α,x) := by simp only [l,α,delta_zero hm',ha.initial]
  have hR : AnalyticAt ℂ (baseRaw w d) (l α) := by rw [hl'];exact baseRaw_at w hm' d x
  have hQ : AnalyticAt ℂ q α := analyticAt_id.prod ha.analytic
  have hO : AnalyticAt ℂ (output w d) (q α) := output_at w hm hd _
  have hL : DifferentiableAt ℂ L α := partial_diff hl hR
  have hF : DifferentiableAt ℂ F α := partial_diff hQ hO
  have hi : Function.Injective (L α) := by unfold L;rw [hl'];exact h.regular hm'
  have hdim : finrank ℂ (Param n m k 0) = finrank ℂ (Values n 0) := by
    rw [param_dim hm' h.bound (Nat.zero_le k)]
    simp [Values,Var,Idx,two_mul]
  obtain ⟨e,he,he'⟩ := hv y
  obtain ⟨u,hu,hu'⟩ := solve_diff hL he hdim hi
  let b := fun z => multiply (δ m z) (u z)
  have hs : sinh α ≠ 0 := by simpa [α] using angle_regular hm' hd 1 (by omega) hm
  have hδ : DifferentiableAt ℂ (δ m) α :=
    (Family.delta (η:=id) analyticAt_id hs m).differentiableAt
  have hb : DifferentiableAt ℂ b α :=
    (hδ.smul hu.fst).prodMk ((hδ.smul hu.snd.fst).prodMk hu.snd.snd)
  have hE : ∀ᶠ z in 𝓝[≠] α, F z (b z) = δ m z • baseEquiv n y := by
    filter_upwards [Jac.delta_event hm hd,he',hu'.filter_mono nhdsWithin_le_nhds,
      ha.decoded.filter_mono nhdsWithin_le_nhds,
      (hl.continuousAt.eventually hR.eventually_analyticAt).filter_mono nhdsWithin_le_nhds,
      (hQ.continuousAt.eventually hO.eventually_analyticAt).filter_mono nhdsWithin_le_nhds]
      with z hz h1 h2 h3 h4 h5
    change Jac.partialMap (baseRaw w d) (z,scaleParam (δ m z) (a z)) (u z) = e z at h2
    change Jac.partialMap (output w d) (z,a z) (multiply (δ m z) (u z)) = _
    rw [partial_output _ _ hm' hz.1 hz.2 h.bound h5 h4,h2,h3,h1]
  have hc : F α (b α) = δ m α • baseEquiv n y :=
    tendsto_nhds_unique_of_eventuallyEq
      ((hF.clm_apply hb).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      ((hδ.continuousAt.smul continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds) hE
  have hb0 : b α = 0 := by
    unfold b
    unfold b at hc
    rw [show δ m α = 0 from delta_zero hm' d,zero_smul] at hc
    rw [show δ m α = 0 from delta_zero hm' d]
    exact normal_inj h ha hm hd (u α) hc
  have hh : ∀ᶠ z in 𝓝 α, F z (b z) = δ m z • baseEquiv n y := by
    filter_upwards [eventually_nhdsWithin_iff.mp hE] with z hz
    by_cases hn : z = α
    · subst z;exact hc
    exact hz hn
  obtain ⟨v,hv⟩ := divide_derivative hF hb hδ (delta_deriv hm hd) hb0 hh
  refine ⟨v,?_⟩
  rw [←hv]
  exact (Jac.partial_has hO).comp_hasDerivAt_of_eq (0:ℂ) (line_has_deriv (a α) v) (by simp [α])

theorem RegularPair.regularAt (h : RegularPair n m d A B)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : SiteVariation n m d A B) :
    RegularAt n m d A B := by
  obtain ⟨k,w,x,hx⟩ := h.base hm hd
  obtain ⟨a,ha⟩ := hx.rescaled h hm hd
  exact ⟨k,w,x,a,hx,ha,Lift.directions hx ha hm hd hv⟩

variable {U : Mat n} {H : ℂ → Sq n ℂ}
    {P V : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

theorem Homogeneous.injective (h : Homogeneous n m d U H P V τ)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (P i) (V i)) :
    Function.Injective (fun i => (P i (angle d m), V i (angle d m))) :=
  h.distinct hm hd fun i => (h.solution i).regularAt hm hd (hv i)

theorem Homogeneous.first_order (h : Homogeneous n m d U H P V τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m)
    (hv : ∀ i, SiteVariation n m d (P i) (V i)) :
    Function.Injective (fun i => (values U (center d m) i, slopeValues U (center d m) i)) :=
  h.separates hn hm hd (h.injective hm hd hv)

end XXZ.Step61.Site

end


