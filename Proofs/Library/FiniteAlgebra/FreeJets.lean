import XXZ.PhaseThreeFreeSeparation
import XXZ.FcJetDirection
import XXZ.FcReadCurve
import XXZ.FcShiftLimit
import XXZ.PhaseThreeFreeCycle
import Mathlib.Analysis.Analytic.Polynomial
section
-- PhaseThreeFreeJetsAlong

/-! Step 60 free point §4. An ordered family is needed only
on the curves C+t^d a for a dense set of directions a. We adapt
Step37.fc_jet_direction to arbitrary directions and arbitrary
central output, then apply Step37.fc_specialize_shifts. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37.WeightedMap

variable {κ : Type} [Fintype κ] {m : ℕ} {f : κ → MvPolynomial κ ℂ}
  {C a : κ → ℂ} {B : κ → Matrix (Fin m) (Fin m) ℂ}

structure Direction (f : κ → MvPolynomial κ ℂ) (B : κ → Matrix (Fin m) (Fin m) ℂ)
    (C a : κ → ℂ) where
  d : ℕ
  ζ : ℂ
  U : ℂ → Matrix (Fin m) (Fin m) ℂ
  A : ℂ → κ → Matrix (Fin m) (Fin m) ℂ
  pos : 0 < d
  primitive : IsPrimitiveRoot ζ d
  analytic : AnalyticAt ℂ U 0
  base : U 0 = 1
  origin : A 0 = B
  smooth : ∀ j, AnalyticAt ℂ (fun t => A t j) 0
  conjugate : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, A (ζ*t) j * U t = U t * A t j
  regular : ∀ᶠ t in 𝓝[≠] (0:ℂ), C + t^d • a ∈ fcRegular (evaluate f) (fun _ => A t)

namespace Direction
variable (R : Direction f B C a) (P : κ → FcExpr κ)
  (hF : ∀ b j, evaluate f b j = (P j).eval b)

omit [Fintype κ] in
include hF in
theorem identity : ∀ᶠ t : ℂ in 𝓝 0, ∀ j,
    (P j).matrix (R.A t) = (C + t^R.d • a) j • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  have h : ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ j,
      (P j).matrix (R.A t) = (C + t^R.d • a) j • (1 : Matrix (Fin m) (Fin m) ℂ) :=
    R.regular.mono fun t ht => fc_identity_regular _ P hF _ ht
  filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
  intro j
  by_cases h0 : t = 0
  · subst t
    have hy : ContinuousAt
        (fun t : ℂ => (C + t^R.d • a) j • (1 : Matrix (Fin m) (Fin m) ℂ)) 0 := by
      fun_prop
    apply tendsto_nhds_unique_of_eventuallyEq
      (((P j).analytic R.smooth).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hy.tendsto.mono_left nhdsWithin_le_nhds)
    exact h.mono fun _ hy' => hy' j
  exact ht h0 j

omit [Fintype κ] in
include R hF in
theorem value {r : Fin m → ℂ} {b : κ → ℂ}
    (hn : ∀ j, IsStarNormal (B j)) (hr : r ≠ 0) (he : ∀ j, B j *ᵥ r = b j • r) :
    evaluate f b = C := by
  obtain ⟨l,hu,hl⟩ := common_left_of_normal B hn r b hr he
  apply fc_value_eq _ B P C b l r hF _ hu hl he
  simpa only [R.origin,zero_pow R.pos.ne',zero_smul,add_zero] using
    (R.identity P hF).self_of_nhds

set_option maxHeartbeats 900000 in
include R hF in
theorem coefficient {r : Fin m → ℂ} {b : κ → ℂ}
    (hn : ∀ j, IsStarNormal (B j)) (hr : r ≠ 0) (he : ∀ j, B j *ᵥ r = b j • r) :
    HasStrictFDerivAt (evaluate f) (fderiv ℂ (evaluate f) b) b ∧
      ∃ w, fderiv ℂ (evaluate f) b w = a := by
  obtain ⟨l,hlr,hl⟩ := common_left_of_normal B hn r b hr he
  rw [← R.origin] at hl he
  have hid := R.identity P hF
  have hv : evaluate f = fcValues P := funext fun x => funext (hF x)
  rw [hv]
  obtain ⟨G,H,hG,hg,hH,hf⟩ := Cyclic.frame R.primitive R.analytic R.base R.d R.pos le_rfl
  choose Z hZ using fun j => Cyclic.descend R.pos R.primitive R.analytic R.base hG hg hH hf
    (R.smooth j) (R.conjugate.mono fun _ ht => ht j)
  choose D X hD hX heX hcX using fun j => (P j).coefficient R.smooth
    (fun k => hZ k) hl he
  have h' : HasStrictFDerivAt (fcValues P) (ContinuousLinearMap.pi D) b :=
    hasStrictFDerivAt_pi.mpr hD
  rw [h'.hasFDerivAt.fderiv]
  refine ⟨h',fun j => l ⬝ᵥ ((Z j 0) *ᵥ r),?_⟩
  funext j
  rw [ContinuousLinearMap.pi_apply,← hcX]
  have hz : (P j).matrix (R.A 0) = C j • (1:Matrix (Fin m) (Fin m) ℂ) := by
    rw [hid.self_of_nhds j,zero_pow R.pos.ne',zero_smul,add_zero]
  have hX0 : X j 0 = a j • G 0 := by
    have hy : ContinuousAt (fun t => a j • G t) 0 := hG.continuousAt.const_smul (a j)
    apply tendsto_nhds_unique_of_eventuallyEq
      ((hX j).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ)))
      (hy.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [hid.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
    change t ≠ (0:ℂ) at ht'
    apply smul_right_injective _ (pow_ne_zero R.d ht')
    change t^R.d • X j t = t^R.d • (a j • G t)
    rw [← heX,hz,ht j,smul_mul_assoc,mul_smul_comm,one_mul,mul_one,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,add_smul,add_sub_cancel_left,mul_smul]
  rw [hX0,hg,smul_mulVec,one_mulVec,dotProduct_smul,hlr,smul_eq_mul,mul_one]

end Direction
end XXZ.Step37.WeightedMap
end
end
section
-- PhaseThreeFreeJetsInverse

/-! Once every direction in a dense subset is in the image of
the differential, finite dimensionality gives an inverse. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37.WeightedMap

variable {κ : Type} [Fintype κ] {m : ℕ} {f : κ → MvPolynomial κ ℂ}
  {C : κ → ℂ} {B : κ → Matrix (Fin m) (Fin m) ℂ}

def Directions (f : κ → MvPolynomial κ ℂ) (B : κ → Matrix (Fin m) (Fin m) ℂ)
    (C : κ → ℂ) := Dense {a | Nonempty (Direction f B C a)}

namespace Directions

variable (h : Directions f B C) (hn : ∀ j, IsStarNormal (B j))
include h hn

theorem local_branch {r : Fin m → ℂ} {b : κ → ℂ} (hr : r ≠ 0)
    (he : ∀ j, B j *ᵥ r = b j • r) :
    (∃ U ∈ 𝓝 b, Set.InjOn (evaluate f) U) ∧
    ∃ s : (κ → ℂ) → κ → ℂ, AnalyticAt ℂ s C ∧ s C = b ∧
      ∀ᶠ y in 𝓝 C, evaluate f (s y) = y := by
  choose P hp using fun i => expression_exists (f i)
  have hF (x : κ → ℂ) (j : κ) : evaluate f x j = (P j).eval x := hp j x
  obtain ⟨a,⟨R⟩⟩ := Dense.nonempty h
  have hv := R.value P hF hn hr he
  have hd := (R.coefficient P hF hn hr he).1
  let J := fderiv ℂ (evaluate f) b
  have hs : Function.Surjective J.toLinearMap := by
    intro y
    exact closure_minimal (t := Set.range J.toLinearMap)
      (show {a | Nonempty (Direction f B C a)} ⊆ Set.range J.toLinearMap by
        rintro x ⟨Q⟩
        exact (Q.coefficient P hF hn hr he).2)
      (LinearMap.range J.toLinearMap).isClosed_of_finiteDimensional (h y)
  let e := ContinuousLinearEquiv.ofBijective J
    (LinearMap.ker_eq_bot.mpr (LinearMap.injective_iff_surjective.mpr hs))
    (LinearMap.range_eq_top.mpr hs)
  have hE : HasStrictFDerivAt (evaluate f) (e : (κ → ℂ) →L[ℂ] (κ → ℂ)) b := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact hd
  let u := hE.toOpenPartialHomeomorph (evaluate f)
  have hu : b ∈ u.source := hE.mem_toOpenPartialHomeomorph_source
  have ha : AnalyticAt ℂ (evaluate f) b := by
    rw [show evaluate f = fcValues P from funext fun x => funext (hF x)]
    refine analyticAt_pi_iff.mpr fun i => ?_
    change AnalyticAt ℂ (P i).eval b
    induction P i with
    | const _ => exact analyticAt_const
    | var j => exact analyticAt_pi_iff.mp analyticAt_id j
    | add _ _ hp hq => exact hp.add hq
    | mul _ _ hp hq => exact hp.mul hq
  have ha' : AnalyticAt ℂ (u.symm : (κ → ℂ) → κ → ℂ) (evaluate f b) :=
    u.analyticAt_symm' hu ha hE.hasFDerivAt.fderiv
  have hu' : u.symm (evaluate f b) = b := u.left_inv hu
  have ht : evaluate f b ∈ u.target := u.map_source hu
  rw [hv] at ha' hu' ht
  refine ⟨⟨u.source,u.open_source.mem_nhds hu,u.injOn⟩,u.symm,ha',hu',?_⟩
  filter_upwards [u.open_target.mem_nhds ht] with y hy
  exact u.right_inv hy

theorem branches :
    ∃ (b : Fin m → κ → ℂ) (s : Fin m → (κ → ℂ) → κ → ℂ), Function.Injective b ∧
      (∀ i, AnalyticAt ℂ (s i) C) ∧ (∀ i, s i C = b i) ∧
      ∀ i, ∀ᶠ y in 𝓝 C, evaluate f (s i y) = y := by
  obtain ⟨a,⟨R⟩⟩ := Dense.nonempty h
  let S := {t : ℂ | C + t^R.d • a ∈ fcRegular (evaluate f) (fun _ => R.A t)}
  have hs : 0 ∈ closure S := mem_closure_of_tendsto
    (show Tendsto id (𝓝[≠] (0:ℂ)) (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds)
    R.regular
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff_seq_limit.mp hs
  choose v w hv hw hf he using (show ∀ k,
      ∃ (v : Fin m → Fin m → ℂ) (w : Fin m → κ → ℂ), (∀ i, v i ≠ 0) ∧
        Function.Injective w ∧ (∀ i, evaluate f (w i) = C + t k ^ R.d • a) ∧
        ∀ i j, R.A (t k) j *ᵥ v i = w i j • v i from ht)
  let v' := fun k i => ‖v k i‖⁻¹ • v k i
  have hv' (k i) : ‖v' k i‖ = 1 := by
    unfold v'
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv k i))]
  have he' (k i j) : R.A (t k) j *ᵥ v' k i = w k i j • v' k i := by
    unfold v'
    rw [mulVec_smul, he, smul_comm]
  let A := fun x : Unit → ℂ => R.A (x ())
  have hA (j) : ContinuousAt (fun x => A x j) 0 :=
    (R.smooth j).continuousAt.comp_of_eq (f:=fun x : Unit → ℂ => x ()) (continuous_apply ()).continuousAt rfl
  have hlocal (r : Fin m → ℂ) (b : κ → ℂ) (hr : r ≠ 0)
      (he : ∀ j, A 0 j *ᵥ r = b j • r) : ∃ U ∈ 𝓝 b, Set.InjOn (evaluate f) U := by
    change ∀ j, R.A 0 j *ᵥ r = b j • r at he
    rw [R.origin] at he
    exact (h.local_branch hn hr he).1
  obtain ⟨r,z,hr,hz,hjoint⟩ := fc_specialize_shifts (evaluate f) A 0 (fun k _ => t k)
    v' w hA (tendsto_pi_nhds.mpr fun _ => ht') hv' he' hw
    (fun k i j => (hf k i).trans (hf k j).symm) hlocal
  change ∀ i j, R.A 0 j *ᵥ r i = z i j • r i at hjoint
  rw [R.origin] at hjoint
  choose s ha hs he using fun i => (h.local_branch hn (hr i) (hjoint i)).2
  exact ⟨z,s,hz,ha,hs,he⟩

end Directions
end XXZ.Step37.WeightedMap
end
end
section
-- PhaseThreeFreeJetsRealized

/-! Local analytic inverse branches furnish diagonal matrices
satisfying the existing RealizedAt interface. They do not require
an analytic choice of ordered inhomogeneities in all parameters. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37.WeightedMap

variable {κ : Type} [Fintype κ] {m : ℕ} {f : κ → MvPolynomial κ ℂ}
  {C : κ → ℂ} {B : κ → Matrix (Fin m) (Fin m) ℂ}

theorem Directions.realized (h : Directions f B C) (hn : ∀ j, IsStarNormal (B j)) :
    RealizedAt f m C := by
  obtain ⟨b,s,hb,ha,hc,he⟩ := h.branches hn
  let A := fun (y : κ → ℂ) (j : κ) => diagonal (fun i => s i y j)
  refine ⟨A,?_,?_,?_⟩
  · filter_upwards [eventually_all.mpr fun i => (ha i).eventually_analyticAt] with y hy
    intro j
    let D := (diagonalLinearMap (Fin m) ℂ ℂ).toContinuousLinearMap
    have H : AnalyticAt ℂ (fun x i => s i x j) y :=
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp (hy i) j
    exact (D.analyticAt _ |>.comp H).differentiableAt
  · intro j
    constructor
    change (A C j)ᴴ * A C j = A C j * (A C j)ᴴ
    unfold A
    rw [diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hi (i k : Fin m) : ∀ᶠ y in 𝓝 C, s i y = s k y → i = k := by
    by_cases h : i = k
    · exact Eventually.of_forall fun _ _ => h
    have h0 : s i C - s k C ≠ 0 := by rw [hc,hc]; exact sub_ne_zero.mpr (hb.ne h)
    filter_upwards [((ha i).continuousAt.sub (ha k).continuousAt).eventually_ne h0] with y hy
    exact fun h' => False.elim (hy (sub_eq_zero.mpr h'))
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (hi i)),
    eventually_all.mpr he] with y hy hy'
  apply subset_closure
  refine ⟨fun i => Pi.single i 1, fun i => s i y, ?_,fun i k => hy i k,hy',?_⟩
  · intro i h
    simpa using congrFun h i
  intro i j
  exact (diagonal_mulVec_single _ _ _).trans (Pi.single_smul' i (s i y j) (1:ℂ))

end XXZ.Step37.WeightedMap
end
end
section
-- PhaseThreeFreeJetsRecover

/-! Step 60, free point §4. Recover the coefficients of the two
polynomials in (4) on ordered curves. The matrix expressions are
the same for all directions and all nodes. -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Recovery
open Step37 Step37.WeightedMap Step61.Auxiliary
open XXZ.Step60.Free.ODE

variable {ι α : Type} [DecidableEq ι] [Fintype α] {b : ℕ} {B : Finset ι}

theorem line_avoid (c : α → ℂ) (d : ℕ) {p : MvPolynomial α ℂ} (hp : p ≠ 0) :
    Dense {a : α → ℂ | ∀ᶠ t in 𝓝[≠] (0:ℂ), MvPolynomial.eval (c+t^d • a) p ≠ 0} := by
  refine ((fc_dense_nonzero hp).preimage (Homeomorph.addLeft c).isOpenMap).mono ?_
  intro a ha
  change MvPolynomial.eval (c+a) p ≠ 0 at ha
  let f := fun t : ℂ => MvPolynomial.eval (c+t^d • a) p
  have hf : AnalyticOnNhd ℂ f Set.univ := by
    intro t _
    unfold f
    clear ha hp
    induction p using MvPolynomial.induction_on with
    | C z => simp only [MvPolynomial.eval_C]; exact analyticAt_const
    | add p q h k => simp only [map_add]; exact h.add k
    | mul_X p i h =>
      simp only [map_mul,MvPolynomial.eval_X,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      exact h.mul (analyticAt_const.add ((analyticAt_id.pow d).mul analyticAt_const))
  rcases (hf 0 (Set.mem_univ _)).eventually_eq_zero_or_eventually_ne_zero with h|h
  · have hh := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (Set.mem_univ 0) h (Set.mem_univ 1)
    exact False.elim (ha (by simpa [f] using hh))
  exact h

theorem nodal_analytic {x : ℂ → ι → ℂ} (B : Finset ι)
    (hd : ∀ j, AnalyticAt ℂ (fun a => x a j) 0)
    (k : ℕ) : AnalyticAt ℂ (fun a => (nodal B (x a)).coeff k) 0 := by
  induction B using Finset.induction_on generalizing k with
  | empty => exact analyticAt_const
  | @insert i s hi ih =>
    simp only [nodal_insert_eq_nodal hi,sub_mul,coeff_sub,coeff_C_mul]
    refine AnalyticAt.sub ?_ ((hd i).mul (ih k))
    cases k with
    | zero => simp only [coeff_X_mul_zero]; exact analyticAt_const
    | succ k => simpa only [coeff_X_mul] using ih k

theorem observations_analytic {x : ℂ → ι → ℂ} (B : Finset ι)
    (hd : ∀ j, AnalyticAt ℂ (fun a => x a j) 0)
    {A : ℂ → ι → Matrices b}
    (ha : ∀ j ∈ B, AnalyticAt ℂ (fun a => A a j) 0) (l : Observations) :
    AnalyticAt ℂ (fun a => observations B (x a) (A a) l) 0 := by
  cases l with
  | inl i => exact (nodal_analytic B hd i).smul analyticAt_const
  | inr i =>
    simp only [observations,Sum.elim_inr]
    refine Finset.analyticAt_fun_sum _ fun j hj => AnalyticAt.smul (f := fun a => basisCoeff B (x a) j i) ?_ (ha j hj)
    cases i with
    | zero => simp only [basisCoeff_zero]; exact analyticAt_const
    | succ i =>
      simp only [basisCoeff_succ]
      exact (hd j).mul (nodal_analytic _ hd i)

theorem observations_covariant (x : ι → ℂ) {A A' : ι → Matrices b}
    {U : Matrices b} (h : ∀ j ∈ B, A' j * U = U * A j) (l : Observations) :
    observations B x A' l * U = U * observations B x A l := by
  cases l with
  | inl i => simp [observations]
  | inr i =>
    simp only [observations,Sum.elim_inr,Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl fun j hj => by rw [smul_mul_assoc,mul_smul_comm,h j hj]

structure SlopeArc (B : Finset ι) (x₀ : ι → ℂ) (M₀ : ι → Matrices b)
    (c a : Domain b) where
  d : ℕ
  ζ : ℂ
  U : ℂ → Matrices b
  x : ℂ → ι → ℂ
  M : ℂ → ι → Matrices b
  pos : 0 < d
  primitive : IsPrimitiveRoot ζ d
  analytic : AnalyticAt ℂ U 0
  base : U 0 = 1
  origin : x 0 = x₀
  start : ∀ j ∈ B, M 0 j = M₀ j
  nodes : ∀ j, AnalyticAt ℂ (fun t => x t j) 0
  smooth : ∀ j ∈ B, AnalyticAt ℂ (fun t => M t j) 0
  conjugate : ∀ᶠ t in 𝓝 (0:ℂ), x (ζ*t) = x t ∧ ∀ j ∈ B, M (ζ*t) j * U t = U t * M t j
  acts : ∀ᶠ t in 𝓝[≠] (0:ℂ), low b (nodal B (x t)) = c+t^d • a ∧ Acts B (x t) (M t)

theorem realize_arcs (hb : B.card = 2*b) (x₀ : ι → ℂ) (M₀ : ι → Matrices b)
    (c : Domain b) (d : ℕ)
    (hc : ∀ j ∈ B, ∀ i k, i ≠ k → M₀ j i k = 0)
    {q : MvPolynomial (Idx b b) ℂ} (hq : q ≠ 0)
    (hs : ∀ a : Domain b, (∀ᶠ t in 𝓝[≠] (0:ℂ), MvPolynomial.eval (c+t^d • a) q ≠ 0) →
      ∃ H : SlopeArc B x₀ M₀ c a, H.d = d) :
    RealizedAt (@center b b) ((2*b).choose b) c := by
  obtain ⟨E,hE⟩ := uniform hb
  let Q := fun j => (E j).matrix (observations B x₀ M₀)
  apply Directions.realized (B:=Q) _ (fun j =>
    expression_normal (E j) (observations_diagonal x₀ hc))
  have hm : General (@center b b) ((2*b).choose b) := by
    rw [two_mul]
    exact (center_general (p := b) le_rfl).2
  obtain ⟨p,hp,hp'⟩ := hm
  refine (line_avoid c d (mul_ne_zero hp hq)).mono ?_
  intro a ha
  change ∀ᶠ t in 𝓝[≠] (0:ℂ), MvPolynomial.eval (c+t^d • a) (p*q) ≠ 0 at ha
  simp only [map_mul,mul_ne_zero_iff,eventually_and] at ha
  obtain ⟨H,rfl⟩ := hs a ha.2
  let T (t : ℂ) := observations B (H.x t) (H.M t)
  let A (t : ℂ) (j : Idx b b) := (E j).matrix (T t)
  refine ⟨⟨H.d,H.ζ,H.U,A,H.pos,H.primitive,H.analytic,H.base,?_,?_,?_,?_⟩⟩
  · have ht : T 0 = observations B x₀ M₀ := by
      unfold T
      rw [H.origin]
      funext l
      cases l with
      | inl i => rfl
      | inr i =>
        simp only [observations,Sum.elim_inr]
        exact sum_congr rfl fun j hj => by rw [H.start j hj]
    funext j
    unfold A
    rw [ht]
  · exact fun j => (E j).analytic (X:=T) (observations_analytic B H.nodes H.smooth)
  · filter_upwards [H.conjugate] with t ht
    intro j
    apply (E j).intertwine
    unfold T
    rw [ht.1]
    exact observations_covariant _ ht.2
  filter_upwards [H.acts,ha.1] with t ht hu
  obtain ⟨hx,hi,hn,hsol⟩ := ht
  obtain ⟨e⟩ := (hp' _ hu).1
  let z (i : Size b) := (e i).val
  have hz (i) : evaluate (@center b b) (z i) = c + t^H.d • a := funext (e i).property
  have hf (i) := of_center hb ((hz i).trans hx.symm)
  choose v hv he using fun i => hsol _ _ (hf i)
  refine ⟨v,z,hv,fun _ _ h => e.injective (Subtype.ext h),hz,?_⟩
  intro i j
  have h := expression_values (E j) (observation_values _ (hf i) hi hn (H.M t) _ (he i))
  rw [hE _ _ _ (hf i),coord_eq] at h
  exact h

end XXZ.Step60.Free.Recovery
end
end
section
-- PhaseThreeFreeJetsScalar

/-! On each ordered analytic curve, the two scalar numerators
are analytic and invariant under the signed cycle. Their derivatives
in X have the same properties. -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step37.FcWronskian Fusion Physical
variable {n : ℕ}

theorem sitePower_cycle (i : Fin (2*n)) (θ : FcSite n) (v : ℂ) :
    sitePower (fcShiftCycle i θ) v = sitePower θ v := by
  suffices go : ∀ m (i : Fin (2*n)), 2*n ≤ i.val + m → ∀ θ : FcSite n,
      sitePower (fcShiftCycle i θ) v = sitePower θ v from go (2*n) i (by omega) θ
  intro m
  induction m with
  | zero => intro i hi; omega
  | succ m ih =>
    intro i hi θ
    by_cases h : i.val + 1 < 2*n
    · let k : Fin (2*n) := ⟨i.val + 1,h⟩
      have he : i.val + 1 = k.val := rfl
      rw [Bethe.fcShiftCycle_step he,ih k (by omega)]
      exact Equiv.prod_comp (Equiv.swap i k) (fun j => s v - s (θ j))
    rw [Bethe.fcShiftCycle_last i (by omega)]
    apply Finset.prod_congr rfl
    intro j _
    by_cases he : j = i
    · simp [he,s]
    simp [Function.update_of_ne he]

theorem sitePower_analytic {θ : ℂ → FcSite n} (hθ : AnalyticAt ℂ θ 0)
    {v : ℂ × ℂ → ℂ} (hv : AnalyticAt ℂ v (0,0)) :
    AnalyticAt ℂ (fun r : ℂ × ℂ => sitePower (θ r.1) (v r)) (0,0) := by
  apply Finset.analyticAt_fun_prod
  intro j _
  have h := Sites.analytic_fst (f := fun t => θ t j) (analyticAt_pi_iff.mp hθ j)
  exact ((analyticAt_sinh.comp hv).pow 2).sub ((analyticAt_sinh.comp h).pow 2)

namespace FreeFrame.Motion.Arc
variable {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

def main (t : ℂ) (j : Fin n) := (M.path (along a t) j).A (H.θ t) 0
def slope (t : ℂ) (j : Fin n) := deriv ((M.path (along a t) j).total (H.θ t)) 0

theorem main_zero (j : Fin n) : H.main 0 j = fixedA (sample p j) := by
  rw [main,H.zero,along_zero hn,path]
  exact (M.fixed _).A (sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm) n

theorem slope_zero (j : Fin n) : H.slope 0 j = fixedVac n (sample p j) := by
  rw [slope,H.zero,along_zero hn,path]
  exact (M.fixed _).vac (sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm) n

theorem invariant (hζ : IsPrimitiveRoot ζ (2*(2*n))) :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ j, H.main (ζ*t) j = H.main t j ∧ H.slope (ζ*t) j = H.slope t j := by
  filter_upwards [H.cycle] with t ht j
  have hu : along a (ζ*t) = along a t := by rw [along,mul_pow,hζ.pow_eq_one,one_mul]; rfl
  rw [main,main,slope,slope,ht,hu]
  constructor
  · simp only [Physical.Path.A,numeratorA,sitePower_cycle]
  apply congrArg (fun g : ℂ → ℂ => deriv g 0)
  funext x
  simp only [Physical.Path.total,Physical.Path.A,Physical.Path.D,numeratorA,numeratorD,
    sitePower_cycle]

theorem pair_analytic (hn : 0 < n) (j : Fin n) :
    AnalyticAt ℂ (fun r : ℂ × ℂ => (M.path (along a r.1) j).η r.2) (0,0) ∧
    AnalyticAt ℂ (fun r : ℂ × ℂ => (M.path (along a r.1) j).u r.2) (0,0) := by
  have ha : AnalyticAt ℂ (fun r : ℂ × ℂ => (along a r.1,r.2)) (0,0) :=
    ((along_analytic a).comp_of_eq (f := Prod.fst) analyticAt_fst rfl).prod analyticAt_snd
  have he : (along a 0,(0:ℂ)) = (F.base i,0) := by rw [along_zero hn]
  exact ⟨(M.analytic_eta (mode p j)).comp_of_eq ha he,(M.analytic (mode p j)).comp_of_eq ha he⟩

theorem scalar_analytic (j : Fin n) :
    AnalyticAt ℂ (fun t => H.main t j) 0 ∧ AnalyticAt ℂ (fun t => H.slope t j) 0 := by
  let v (t : ℂ) := M.path (along a t) j
  obtain ⟨hη,hu⟩ := pair_analytic (M:=M) (a:=a) hn j
  have hf := Sites.factor_at n (v:=v) hη hu
  have hA : AnalyticAt ℂ (fun r : ℂ × ℂ => (v r.1).A (H.θ r.1) r.2) (0,0) :=
    hf.mul ((((analyticAt_const (v := (2:ℂ))).mul
      (analyticAt_sinh.comp (hu.add hη))).mul (analyticAt_cosh.comp hu)).mul
      (sitePower_analytic H.analytic (hu.add hη)))
  have hD : AnalyticAt ℂ (fun r : ℂ × ℂ => (v r.1).D (H.θ r.1) r.2) (0,0) :=
    hf.mul ((((analyticAt_const (v := (2:ℂ))).mul
      (analyticAt_sinh.comp hu)).mul (analyticAt_cosh.comp (hu.add hη))).mul
      (sitePower_analytic H.analytic hu))
  have ha : AnalyticAt ℂ (fun t : ℂ => (t,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  exact ⟨hA.comp (f := fun t : ℂ => (t,0)) ha,
    Sites.analytic_partial (f := fun r => (v r.1).total (H.θ r.1) r.2) (hA.add hD)⟩

end FreeFrame.Motion.Arc
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeJetsFrame

/-! On a signed cycle, only the compressed derivatives need
intertwine. The right frame throughout is the inverse of the
shifted auxiliary transfer applied to the initial right frame. -/
noncomputable section
open Matrix Polynomial Filter Lagrange Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion.Arc
open Step33 Step34 Step37 Physical
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

def compressed (L : ℂ → Matrix (F.Row i) (Word n) ℂ) (t : ℂ) (j : Fin n) : F.Ops i :=
  L t * deriv ((M.path (along a t) j).transfer (H.θ t)) 0 *
    F.movingRight i q (H.θ t) (L t)

structure Frame where
  L : ℂ → Matrix (F.Row i) (Word n) ℂ
  U : ℂ → F.Ops i
  origin : L 0 = F.leftFrame i
  continuous : ContinuousAt L 0
  base : U 0 = 1
  analytic : AnalyticAt ℂ U 0
  scalar : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j ∈ F.freeSet i,
    L t * (M.path (along a t) j).transfer (H.θ t) 0 = 0
  smooth : ∀ j ∈ F.freeSet i, AnalyticAt ℂ (fun t => H.compressed L t j) 0
  conjugate : ∀ᶠ t in 𝓝 (0:ℂ), ∀ j ∈ F.freeSet i,
    H.compressed L (ζ*t) j * U t = U t * H.compressed L t j

theorem arg_zero (M : F.Motion i q) (a : F.Params i) (hn : 0<n) (j : Fin n) :
    M.w (along a 0) j = FreeFrame.root p j := by
  rw [along_zero hn,w,path,M.at_base];rfl

theorem t_zero (M : F.Motion i q) (a : F.Params i) (hn : 0<n) (j : Fin n) :
    M.t (along a 0) j = fixedT (sample p j) := by
  rw [along_zero hn,t,path]
  exact ((M.fixed _).arguments (point_spec p _).numerator_ne).1

theorem arg_analytic (M : F.Motion i q) (a : F.Params i) (hn : 0<n) (j : Fin n) :
    AnalyticAt ℂ (fun t => M.w (along a t) j) 0 ∧
    AnalyticAt ℂ (fun t => M.t (along a t) j) 0 := by
  obtain ⟨ht,hw⟩ := M.analytic_args (mode p j)
  exact ⟨hw.comp_of_eq (along_analytic a) (along_zero hn a),
    ht.comp_of_eq (along_analytic a) (along_zero hn a)⟩

theorem units :
    ∀ᶠ t in 𝓝 (0:ℂ), ∀ j ∈ F.freeSet i, H.main t j ≠ 0 ∧
      (F.singlePoly i).eval (M.w (along a t) j) ≠ 0 ∧
      (F.singlePoly i).eval (-M.w (along a t) j) ≠ 0 := by
  apply (F.freeSet i).eventually_all.mpr
  intro j hj
  have h₁ : H.main 0 j ≠ 0 := by
    rw [H.main_zero,fixedA]
    exact div_ne_zero (by norm_num) (sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm)
  have h₂ : (F.singlePoly i).eval (M.w (along a 0) j) ≠ 0 ∧
      (F.singlePoly i).eval (-M.w (along a 0) j) ≠ 0 := by
    rw [arg_zero M a hn]
    exact F.single_ne i j hj
  have hw := (arg_analytic M a hn j).1
  exact ((H.scalar_analytic j).1.continuousAt.tendsto.eventually_ne h₁).and
    (((hw.aeval_polynomial (F.singlePoly i)).continuousAt.tendsto.eventually_ne h₂.1).and
      ((hw.neg.aeval_polynomial (F.singlePoly i)).continuousAt.tendsto.eventually_ne h₂.2))

namespace Frame
variable {H} (A : H.Frame)

theorem compressed_zero (j : Fin n) : H.compressed A.L 0 j = F.orderedCompression i j := by
  rw [compressed,H.zero,A.origin,F.movingRight_zero,along_zero hn,path,(M.fixed _).diff]
  exact F.compress_frame i j

set_option maxHeartbeats 500000 in
theorem group :
    ∀ᶠ t in 𝓝 (0:ℂ), Physical.Group (F.freeSet i) (H.θ t) (M.path (along a t))
      q.path (F.singlePoly i) (A.L t) (F.movingRight i q (H.θ t) (A.L t)) := by
  have hL : Continuous (fun B : Matrix (F.Row i) (Word n) ℂ => F.rightFrame i * B) :=
    continuous_const.matrix_mul continuous_id
  have hd : ContinuousAt (fun t => F.shifted i q.path (H.θ t) (A.L t)) 0 :=
    ((q.path.continuous_defect n (F.singlePoly i)).continuousAt.comp H.analytic.continuousAt).add
      (hL.continuousAt.comp A.continuous)
  have he := (continuous_id.matrix_det : Continuous (Matrix.det : FcMat n → ℂ)).continuousAt.comp hd
  have h₀ : (F.shifted i q.path (H.θ 0) (A.L 0)).det ≠ 0 := by
    rw [H.zero,A.origin]
    exact isUnit_iff_ne_zero.mp (F.shifted_unit i q)
  filter_upwards [he.tendsto.eventually_ne h₀,H.units,A.scalar] with t ht h hs
  refine ⟨q.fixed.nodal_ne p _,?_,fun j hj => (h j hj).2.1,fun j hj => (h j hj).2.2,hs⟩
  change (F.shifted i q.path (H.θ t) (A.L t)).det ≠ 0 at ht
  intro v hv
  have hh : F.shifted i q.path (H.θ t) (A.L t) *ᵥ v = F.rightFrame i *ᵥ (A.L t *ᵥ v) := by
    rw [shifted,add_mulVec,hv,zero_add,mulVec_mulVec]
  rw [movingRight,←mulVec_mulVec,←hh,mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht),one_mulVec]

end Frame
end XXZ.Step60.Free.FreeFrame.Motion.Arc
end
end
