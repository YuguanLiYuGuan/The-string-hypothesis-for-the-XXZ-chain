import XXZ.PhaseThreeChartReduce
import XXZ.PhaseThreeChartSlope
import XXZ.PhaseThreeChartInverse
noncomputable section
section
-- Smooth

/-! Holomorphy of the limiting site coordinates. -/
open Polynomial Complex Finset
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ}
namespace Family
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {x : E}
    {P : E → ℂ[X]} {I : Type} [Fintype I] {v : E → I → ℂ}

theorem mv_at (hv : AnalyticAt ℂ v x) (p : MvPolynomial I ℂ) :
    AnalyticAt ℂ (fun z => MvPolynomial.eval (v z) p) x := by
  induction p using MvPolynomial.induction_on with
  | C z => simp only [MvPolynomial.eval_C]; exact analyticAt_const
  | add p q h k => simp only [map_add];exact h.add k
  | mul_X p i h =>
    simp only [map_mul,MvPolynomial.eval_X]
    exact h.mul (get hv i)

theorem mv_map (hv : AnalyticAt ℂ v x) (f : I → MvPolynomial I ℂ) :
    AnalyticAt ℂ (fun z i => MvPolynomial.eval (v z) (f i)) x :=
  analyticAt_pi_iff.mpr fun i => mv_at hv (f i)

theorem deriv_poly (hp : Family P x) : Family (fun z => derivative (P z)) x := by
  obtain ⟨N,hN⟩ := hp.bounded
  refine ⟨⟨N,fun z => (natDegree_derivative_le _).trans (by have := hN z;omega)⟩,?_⟩
  intro i
  simp only [coeff_derivative]
  exact (hp.coeff _).mul analyticAt_const

theorem centered {a : E → Values k r} (hr : r ≤ k) (ha : AnalyticAt ℂ a x) :
    Family (fun z => centerPolynomial (a z)) x := by
  refine ⟨⟨k-r+(k+r),fun z => (coord_top (show k-r ≤ k+r by omega) (x:=a z)).2.le⟩,?_⟩
  intro i
  simp only [centerPolynomial_coeff]
  exact mv_at ha _

theorem monic_value {a : E → Limit.Point n} (ha : AnalyticAt ℂ a x) (i j : ℕ) :
    Family (fun z => Limit.monicValue i j (a z)) x := by
  refine ⟨⟨j,fun z => (Limit.monic_deg i j (a z)).2.le⟩,?_⟩
  intro l
  simp only [Limit.monic_coeff]
  exact mv_at ha _

set_option maxHeartbeats 1400000 in
theorem encoded_at (hm : 0 < m) (hr : r ≤ k)
    (w : Normal n m k r) (d : ℕ) (U : ℂ[X])
    {a : E → Param n m k r} (ha : AnalyticAt ℂ a x) :
    AnalyticAt ℂ (fun z => encodeInput w d U (a z)) x := by
  have hR := monic_at (x:=fun z => (a z).1) (analyticAt_fst.comp ha)
  have ht : AnalyticAt ℂ (fun z => (a z).2.1) x := analyticAt_fst.comp (analyticAt_snd.comp ha)
  have hB := first_at ht
  have hV := v0_at ha hm (η:=fun _ => angle d m) (d:=d) analyticAt_const rfl
  have hw := (hB.mul hV.deriv_poly).sub (hB.deriv_poly.mul hV)
  have hz : Family (fun _ : E => orbitLambda m d) x := const _
  have hA := ((hB.comp hz).mul (right_at w ha)).sub ((hV.comp hz).mul (left_at w ha))
  have hJ := (hR.mul (hw.comp hz)).mul (Family.const U)
  exact encode_at hR (centered hr ht)
    (reduce_at hR (hA.sub hJ) (n-k*m) m d (2*k)) n m k

end Family
end XXZ.Step61.Chart

end
section
-- Pullback

/-! Passing a zero derivative through the two regular polynomial maps.
The interpolation nodes used here carry no information about roots. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m k r d : ℕ}

theorem target_regular {f : ℂ → Limit.Point n} (hf : AnalyticAt ℂ f 0)
    (hd : HasDerivAt (fun z => target (f z)) 0 0) : HasDerivAt f 0 0 := by
  have h := Family.monic_value hf 0 (2*n)
  obtain ⟨U,hu,hc⟩ := h.slope
  have h0 : U = 0 := by
    by_contra hne
    have hh := hu.small h (fun _ => (Limit.monic_deg _ _ _).1)
      (a:=2*n) (fun _ => (Limit.monic_deg _ _ _).2)
    apply hne
    refine zero_of_sample ((natDegree_lt_iff_degree_lt hne).mpr hh) ?_
    funext i
    exact (hu.values (s (node i))).unique (hasDerivAt_pi.mp hd i)
  subst U
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [coeff_zero,Limit.monic_coeff,Limit.monicVar,i.isLt,if_true,zero_add,
    Limit.variableAt,↓reduceDIte,MvPolynomial.eval_X] using! hc i.val

theorem mv_regular {I : Type} [Fintype I] {v : ℂ → I → ℂ}
    (P : I → MvPolynomial I ℂ)
    (ha : AnalyticAt ℂ v 0)
    (hi : Function.Injective (fderiv ℂ (fun z i => MvPolynomial.eval z (P i)) (v 0)))
    (he : HasDerivAt (fun t i => MvPolynomial.eval (v t) (P i)) 0 0) :
    HasDerivAt v 0 0 := by
  have hd := ha.differentiableAt.hasDerivAt
  have hp : AnalyticAt ℂ (fun z i => MvPolynomial.eval z (P i)) (v 0) :=
    Family.mv_map analyticAt_id P
  have hh := (hp.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hd).unique he
  rw [show deriv v 0 = 0 from hi (hh.trans (map_zero _).symm)] at hd
  exact hd

theorem flat_Rf {f : ℂ → Limit.Point n} (h : HasDerivAt f 0 0) (a b : ℕ) :
    Flat (fun z => Limit.monicValue a b (f z)) := by
  intro i
  simp only [Limit.monic_coeff,Limit.monicVar,Limit.variableAt]
  split
  · split
    · simp only [MvPolynomial.eval_X]
      exact hasDerivAt_pi.mp h _
    · simp only [map_zero]; exact hasDerivAt_const _ _
  · split <;> simp only [map_one,map_zero] <;> exact hasDerivAt_const _ _

theorem line_has_deriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x v : E) :
    HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x

theorem center_regular {x v : Values k r}
    (hi : Function.Injective (fderiv ℂ (fun z i => MvPolynomial.eval z (atCenter k r i)) x))
    (he : Flat (fun z : ℂ => centerPolynomial (x + z • v))) : v = 0 := by
  have ha : AnalyticAt ℂ (fun z : ℂ => x + z • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  refine (line_has_deriv x v).unique (mv_regular (atCenter k r) ha (by simpa using hi) ?_)
  apply hasDerivAt_pi.mpr
  intro i
  simpa only [centerPolynomial_low] using! he (eqIndex i)

theorem two_coordinates (hm : 2 ≤ m) (hd : d.Coprime m)
    (hk : k*m ≤ n) (hr : r ≤ k) (w : Normal n m k r)
    {U : ℂ[X]} (hu : U.degree < m) (he : Corrects m d U) (x v : Param n m k r)
    (hsite : Function.Injective (fderiv ℂ (siteMap n m k d) (encodeInput w d U x)))
    (hcenter : Function.Injective
      (fderiv ℂ (fun z i => MvPolynomial.eval z (atCenter k r i)) x.2.1))
    (hv : HasDerivAt (fun z : ℂ => output w d (angle d m,x+z • v)) 0 0) :
    v.1 = 0 ∧ v.2.1 = 0 := by
  have hm' : 0 < m := by omega
  have ha : AnalyticAt ℂ (fun z : ℂ => x + z • v) 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hf := Family.encoded_at hm' hr w d U ha
  have ht := Family.mv_map hf (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k)
  simp only [output_site hm hd hk hr hu he] at hv
  have he' := mv_regular _ hf (by simpa only [zero_smul,add_zero] using! hsite)
    (target_regular ht hv)
  have hR := flat_Rf he' (2*k) (n-k*m)
  have hV := flat_Rf he' 0 (2*k)
  simp only [fun y => (encoded hm' hk hr hu w d y).1] at hR
  simp only [fun y => (encoded hm' hk hr hu w d y).2.1] at hV
  exact ⟨flat_monic (x:=x.1) hR,center_regular hcenter hV⟩

end XXZ.Step61.Chart

end
section
-- Nonsingular

/-! The last component of the derivative is the actual normal map. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m k r d : ℕ}

theorem delta_zero (hm : 0 < m) (d : ℕ) : δ m (angle d m) = 0 := by
  rw [δ,angle_eq hm d]
  suffices hh : sinh (↑d * ↑Real.pi * I) = 0 by rw [hh,zero_div]
  simpa using alternate 0 d

theorem affine_output (hm : 2 ≤ m) (hd : d.Coprime m) (w : Normal n m k r)
    (x : Param n m k r) :
    output w d (angle d m,x) = part w d (angle d m,scaleParam 0 x) +
      normalMap w d (angle d m,scaleParam 0 x) x.2.2 := by
  have hm' : 0 < m := by omega
  have hs : sinh (angle d m) ≠ 0 := by simpa using angle_regular hm' hd 1 (by omega) hm
  rw [linear_output hs,delta_zero hm']

theorem regular_out (hm : 2 ≤ m) (hd : d.Coprime m)
    (hk : k*m ≤ n) (hr : r ≤ k) (w : Normal n m k r)
    {U : ℂ[X]} (hu : U.degree < m) (he : Corrects m d U) (x : Param n m k r)
    (hsite : Function.Injective (fderiv ℂ (siteMap n m k d) (encodeInput w d U x)))
    (hcenter : Function.Injective
      (fderiv ℂ (fun z i => MvPolynomial.eval z (atCenter k r i)) x.2.1))
    (ht : TransverseAt d (monic x.1) (first x.2.1) (companion d x) w)
    (v : Param n m k r)
    (hv : HasDerivAt (fun z : ℂ => output w d (angle d m,x+z • v)) 0 0) :
    v = 0 := by
  obtain ⟨ha,hb⟩ := two_coordinates hm hd hk hr w hu he x v hsite hcenter hv
  have h (z : ℂ) : scaleParam 0 (x+z • v) = scaleParam 0 x := by
    simp [scaleParam,ha,hb]
  let l := normalMap w d (angle d m,scaleParam 0 x)
  have hl : Function.Injective l :=
    regular_normal (x:=scaleParam 0 x) hm hd (by simp [scaleParam])
      (size_encode (by omega) hk hr d (scaleParam 0 x)) ht
  have he' (z : ℂ) : output w d (angle d m,x+z • v) =
      (part w d (angle d m,scaleParam 0 x) + l x.2.2) + z • l v.2.2 := by
    rw [affine_output hm hd,h]
    simp only [Prod.snd_add, Prod.smul_snd,map_add,map_smul,add_assoc,l]
  simp only [he'] at hv
  have hz := (line_has_deriv _ (l v.2.2)).unique hv
  exact Prod.ext ha (Prod.ext hb (hl (hz.trans (map_zero _).symm)))

end XXZ.Step61.Chart

end
section
-- Choice

/-! Choose a single normal complement at the limiting polynomials.
The evaluation and the first derivative use the very same choice. -/
open Polynomial Complex
namespace XXZ.Step61.Chart
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary
variable {n m d k r : ℕ} {y : Limit.Point n}

def origin (n m : ℕ) (R : ℂ[X]) (v : Values k r) : Param n m k r :=
  (take (n-k*m) R,v,0)

theorem origin_data {R : ℂ[X]} (hR : R.Monic) (hD : R.natDegree = n-k*m)
    (hm : 0 < m) (hr : r ≤ k) (d : ℕ) (v : Values k r) :
    monic (origin n m R v).1 = R ∧
    companion d (origin n m R v) = centerV (n-r*m) m d R v := by
  refine ⟨monic_take hR hD,?_⟩
  rw [companion_eq hm hr]
  simp only [origin,monic_take hR hD]

theorem representative_value (n m k : ℕ) (x : Limit.Point n) :
    (representative n m k (fun i => (Limit.hValue m k x).coeff i.val)).val =
      Limit.hValue m k x := by
  change write n m k _ = _
  ext i
  rw [write_coeff]
  split
  · rfl
  next h => simp [Limit.h_coeff,Limit.hVar,h]

def HasSiteValue (m d k : ℕ) (x y : Limit.Point n) : Prop :=
  ∀ i, MvPolynomial.eval x
    (Limit.coeffs (cosh (angle d m)) (orbitEll m d) n m k i) = y i

theorem choose_chart (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (hr : r ≤ k) (x : Param n m k r) (hz : x.2.2 = 0)
    (hc : IsCoprime (first x.2.1) (second ordinary x.2.1))
    (ho : NoOrbit (orbitLambda m d) (monic x.1)) :
    ∃ w : Normal n m k r,
      TransverseAt d (monic x.1) (first x.2.1) (companion d x) w ∧
      ∀ a : Limit.Point n, HasSiteValue m d k a y →
        Limit.monicValue (2*k) (n-k*m) a = monic x.1 →
        Limit.monicValue 0 (2*k) a = centerPolynomial x.2.1 →
        ∃ u : Param n m k r, scaleParam 0 u = x ∧ output w d (angle d m,u) = target y := by
  have hm' : 0 < m := by omega
  have hs := size_encode hm' hk hr d x
  have hv := companion_coprime hm' hr d x hc
  obtain ⟨w,z,hi,hc',ht⟩ := normal_output hm hd hs
    (hv.map (compRingHom (orbitLambda m d))) ho hk (monic_degree _).2 (sum_le hk hr d x)
  refine ⟨w,transverse_at hs hi hc',?_⟩
  intro a ha hR hF
  let H : Coordinates n m k := fun i => (Limit.hValue m k a).coeff i.val
  let u : Param n m k r := (x.1,x.2.1,z+H)
  refine ⟨u,Prod.ext rfl (Prod.ext rfl (by simp [u,scaleParam,hz])),?_⟩
  have he := (Limit.site_equation hm hd hk a y).mp ha
  rw [site_eq_W hm hd,hR,hF] at he
  have ht' := ht H (Auxiliary.scalar x.2.1)
  have hh : (representative n m k H).val = Limit.hValue m k a := representative_value n m k a
  rw [(monic_degree x.1).2,hh,companion_eq hm' hr,centerV,restore_center,he] at ht'
  rw [output_origin hm hd hr,companion_eq hm' hr,centerV]
  exact congrArg (sample n) ht'

theorem target_inj (n : ℕ) : Function.Injective (target (n:=n)) := by
  intro x y he
  have hf (v : Limit.Point n) := Limit.monic_deg 0 (2*n) v
  have ht (v : Limit.Point n) : (Limit.monicValue 0 (2*n) v).coeff (2*n) = 1 := by
    exact (congrArg ((Limit.monicValue 0 (2*n) v).coeff) (hf v).2.symm).trans
      (coeff_natDegree.trans (hf v).1.leadingCoeff)
  have hh := recover (hf x).2.le (hf y).2.le ((ht x).trans (ht y).symm) he
  funext i
  simpa [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,i.isLt] using
    congrArg (fun p => p.coeff i.val) hh

theorem limiting_solution (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (hr : r ≤ k) (w : Normal n m k r) (x : Param n m k r)
    (h : output w d (angle d m,x) = target y) :
    ∃ a : Limit.Point n, HasSiteValue m d k a y ∧
      Limit.monicValue (2*k) (n-k*m) a = monic x.1 ∧
      Limit.monicValue 0 (2*k) a = centerPolynomial x.2.1 := by
  obtain ⟨U,hu,he⟩ := correction hm hd
  obtain ⟨ha,hb,_⟩ := encoded (by omega) hk hr hu w d x
  rw [output_site hm hd hk hr hu he] at h
  exact ⟨_,fun i => congrFun (target_inj n h) i,ha,hb⟩

end XXZ.Step61.Chart

end
