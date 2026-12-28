import XXZ.PhaseThreeAxisProjection
import XXZ.Step22Trace
import XXZ.PhaseThreeAxisGram
import XXZ.PhaseThreeAxisDisk
import Mathlib.Analysis.Complex.RemovableSingularity

/-! continuation24 R1.5. Fix a combination separating all the values
at one real anchor. Its characteristic polynomial P is generically
separable, as seen by evaluating P' on the matrix and taking its determinant.
This supplies a joint basis on a punctured neighbourhood at *any*
parameter of the compact connected set. -/
noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Step61.Fixed.Comparison Exterior
variable {n : ℕ} {Y : Set ℂ} {a : ℂ}

def test (A : Sq n ℂ) : ℂ := (aeval A A.charpoly.derivative).det

theorem test_ne {A : Sq n ℂ} (h : A.charpoly.Separable) : test A ≠ 0 := by
  obtain ⟨p,q,e⟩ := h
  have he := congrArg (aeval A) e
  rw [map_add,map_mul,map_mul,Matrix.aeval_self_charpoly,mul_zero,zero_add,map_one] at he
  exact Matrix.det_ne_zero_of_left_inverse he

theorem analytic_test {M : ℂ → Sq n ℂ} (hM : Entry M a) :
    AnalyticAt ℂ (fun z => test (M z)) a := by
  let r (i : Fin (D n+1)) := (i.val:ℂ)
  have inj : Function.Injective r := by
    intro i j e
    apply Fin.ext
    unfold r at e
    exact_mod_cast e
  let w (z : ℂ) (i) := (M z).charpoly.eval (r i)
  have hw (i) : AnalyticAt ℂ (fun z => w z i) a :=
    (analytic_char hM (r i)).comp (f:=fun z => (z,r i)) (x:=a)
      (analyticAt_id.prod analyticAt_const)
  have eq (z) : (M z).charpoly = Lagrange.interpolate Finset.univ r (w z) := by
    apply Lagrange.eq_interpolate inj.injOn
    refine lt_of_le_of_lt (Polynomial.degree_le_natDegree) ?_
    rw [Finset.card_univ,Fintype.card_fin,Nat.cast_lt,Matrix.charpoly_natDegree_eq_dim]
    exact Nat.lt_succ_self _
  unfold test
  apply analytic_det
  intro i j
  simp only [eq,Lagrange.interpolate_apply,map_sum,derivative_C_mul,map_mul,aeval_C,
    Algebra.algebraMap_eq_smul_one,Matrix.smul_mul,one_mul,Matrix.sum_apply,
    Matrix.smul_apply,smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hw k).mul
    (hM.poly (Lagrange.basis Finset.univ r k).derivative i j)

theorem Complete.separate {y : Y} {v : Fin (D n) → graph n Y}
    (h : Complete y v) (hi : Function.Injective v) :
    ∃ t : ℂ, test (pencil n y.val t) ≠ 0 := by
  let P (i j : Fin (D n)) : ℂ[X] :=
    ∑ k : Fin (2*n+1), monomial k.val ((v i).val.2 k - (v j).val.2 k)
  have nz (i j) (ne : i ≠ j) : P i j ≠ 0 := by
    intro eq
    apply ne
    apply hi
    refine Subtype.ext (Prod.ext ((h.1 i).trans (h.1 j).symm) ?_)
    funext k
    have he := congrArg (fun p : ℂ[X] => p.coeff k.val) eq
    apply sub_eq_zero.mp
    simpa [P,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Fin.val_inj] using he
  let bad := Finset.univ.biUnion fun i => Finset.univ.biUnion fun j => (P i j).roots.toFinset
  obtain ⟨t,ht⟩ := bad.exists_notMem
  refine ⟨t,test_ne ?_⟩
  rw [h.2,Polynomial.separable_prod_X_sub_C_iff]
  intro i j he
  by_contra hne
  apply ht
  refine Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_biUnion.mpr
    ⟨j,Finset.mem_univ _,Multiset.mem_toFinset.mpr ((mem_roots (nz i j hne)).mpr ?_)⟩⟩
  change (P i j).eval t = 0
  simp only [P,eval_finsetSum,eval_monomial,mul_sub,Finset.sum_sub_distrib,mul_comm _ (t^_)]
  exact sub_eq_zero.mpr he

theorem Complete.injective_of_test {y : Y} {v : Fin (D n) → graph n Y}
    (h : Complete y v) (sm : ‖Complex.exp (-y.val)‖ < 1)
    {t : ℂ} (ht : test (pencil n y.val t) ≠ 0) : Function.Injective v := by
  let A := pencil n y.val t
  let B := aeval A A.charpoly.derivative
  have inv : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr ht)
  intro i j eq
  by_contra ne
  let e := weight t (v i)
  have count : 1 < A.charpoly.rootMultiplicity e := by
    unfold A
    rw [←Polynomial.count_roots,h.2,roots_tuple,Multiset.count_map]
    change 1 < (Finset.univ.filter fun k => e = weight t (v k)).card
    refine Finset.one_lt_card.mpr ⟨i,by simp [e],j,by simp [e,eq],ne⟩
  have hd := ((one_lt_rootMultiplicity_iff_isRoot A.charpoly_monic.ne_zero).mp count).2
  have hl : PhysicalLine n y.val (recover n (v i).val.2) := (h.1 i) ▸ (v i).property
  obtain ⟨r,nr,er⟩ := (sample_iff sm _).mp hl
  have hA : A *ᵥ r = e • r := Bethe.weighted_mulVec _ t _ _ er
  have hb : B *ᵥ r = 0 := by
    unfold B
    rw [action_poly hA,show A.charpoly.derivative.eval e = 0 from hd,zero_smul]
  apply nr
  calc
    r = (B⁻¹ * B) *ᵥ r := by rw [inv,one_mulVec]
    _ = 0 := by rw [←mulVec_mulVec,hb,mulVec_zero]

def Joint (n : ℕ) (x : ℂ) (c : Word n → Coords n) : Prop :=
  Function.Injective c ∧ ∀ i, PhysicalLine n x (recover n (c i))

theorem Joint.basis {c : Word n → Coords n} (h : Joint n a c)
    (sm : ‖Complex.exp (-a)‖ < 1) :
    ∃ v : Module.Basis (Word n) ℂ (Word n → ℂ),
      ∀ i k, samples n a k *ᵥ v i = c i k • v i := by
  choose r hr er using fun i => (sample_iff sm _).mp (h.2 i)
  have hs := (fc_joint_basis _ r c hr h.1 er).ge
  have hi := linearIndependent_of_top_le_span_of_card_eq_finrank hs (by simp)
  exact ⟨Module.Basis.mk hi hs,by simpa only [Module.Basis.coe_mk] using er⟩

theorem joint_of_test (sm : ‖Complex.exp (-a)‖ < 1) {t : ℂ}
    (ht : test (pencil n a t) ≠ 0) : ∃ c, Joint n a c := by
  let y : ({a} : Set ℂ) := ⟨a,mem_singleton _⟩
  obtain ⟨v,hv⟩ := complete_exists n y sm
  have inj := hv.injective_of_test sm ht
  let e := Fintype.equivFin (Word n)
  refine ⟨fun i => (v (e i)).val.2,?_,fun i => ?_⟩
  · intro i j eq
    exact e.injective (inj (Subtype.ext (Prod.ext
      ((hv.1 (e i)).trans (hv.1 (e j)).symm) eq)))
  · change PhysicalLine n y.val (recover n (v (e i)).val.2)
    exact (hv.1 (e i)) ▸ (v (e i)).property

theorem punctured_joint (n : ℕ) {r : ℝ} (hr : 0 < r) (ref : (r:ℂ) ∈ Y)
    (hp : IsPreconnected Y) (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1)
    (ha : a ∈ Y) : ∀ᶠ z in 𝓝[≠] a, ∃ c, Joint n z c := by
  let y : Y := ⟨(r:ℂ),ref⟩
  obtain ⟨v,hv⟩ := complete_exists n y (sm _ ref)
  obtain ⟨t,ht⟩ := hv.separate (hv.injective hr rfl)
  let F (z : ℂ) := test (pencil n z t)
  have hol : AnalyticOnNhd ℂ F Y := fun z hz =>
    analytic_test (M:=fun z => pencil n z t) (analytic_pencil n (sm _ hz) t)
  have reg : ∀ᶠ z in 𝓝[≠] a, F z ≠ 0 := by
    by_contra! hz
    exact ht (hol.eqOn_zero_of_preconnected_of_frequently_eq_zero hp ha hz ref)
  have hsm : ∀ᶠ z in 𝓝 a, ‖Complex.exp (-z)‖ < 1 :=
    (show ContinuousAt (fun z : ℂ => ‖Complex.exp (-z)‖) a by fun_prop).eventually
      (gt_mem_nhds (sm _ ha))
  filter_upwards [reg,hsm.filter_mono nhdsWithin_le_nhds] with z hz h
  exact joint_of_test h hz

end XXZ.Arithmetic.Axis
end

/-! Exterior D.6, Step 31 check T1–T2. Define the squared evaluation
determinant at a regular fibre by its physical characters. It is
independent of the logarithm and of the enumeration. A good row uses
the indicator of a single component. Other rows may be arbitrary
analytic tests in the transfer algebra. -/

noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Step61.Fixed.Comparison Exterior
variable {n : ℕ} {a b : ℂ}

def evaluation (φ : Word n → Coords n → ℂ) (c : Word n → Coords n) : Sq n ℂ :=
  Matrix.of fun i j => φ i (c j)

theorem Joint.reindex {u v : Word n → Coords n}
    (hu : Joint n a u) (hv : Joint n a v) (sm : ‖Complex.exp (-a)‖ < 1) :
    ∃ e : Equiv.Perm (Word n), ∀ j, v (e j) = u j := by
  let y : ({a} : Set ℂ) := ⟨a,mem_singleton _⟩
  obtain ⟨w,hw⟩ := complete_exists n y sm
  let p (j) : graph n {a} := ⟨(y,u j),hu.2 j⟩
  let q (j) : graph n {a} := ⟨(y,v j),hv.2 j⟩
  choose d hd using fun j => hw.cover (q j) rfl sm
  have di : Function.Injective d := by
    intro i j e
    exact hv.1 (congrArg (fun r : graph n {a} => r.val.2)
      ((hd i).symm.trans ((congrArg w e).trans (hd j))))
  have ds := ((Fintype.bijective_iff_injective_and_card d).mpr
    ⟨di,by rw [Fintype.card_fin]⟩).2
  have pick (j) : ∃ i, v i = u j := by
    obtain ⟨k,hk⟩ := hw.cover (p j) rfl sm
    obtain ⟨i,rfl⟩ := ds k
    exact ⟨i,congrArg (fun r : graph n {a} => r.val.2) ((hd i).symm.trans hk)⟩
  choose e he using pick
  have inj : Function.Injective e := fun i j h =>
    hu.1 ((he i).symm.trans ((congrArg v h).trans (he j)))
  exact ⟨Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj),he⟩

theorem Joint.change {u : Word n → Coords n} (h : Joint n a u)
    (sm : ‖Complex.exp (-a)‖ < 1) (eq : Complex.exp (-a) = Complex.exp (-b)) :
    Joint n b u := by
  have sm' : ‖Complex.exp (-b)‖ < 1 := by rwa [←eq]
  refine ⟨h.1,fun i => (sample_iff sm' _).mpr ?_⟩
  obtain ⟨v,nv,hv⟩ := (sample_iff sm _).mp (h.2 i)
  refine ⟨v,nv,fun j => ?_⟩
  have he : samples n a j = samples n b j := by
    rw [samples,samples,value_sum n sm,value_sum n sm',eq]
  rw [←he,hv]

theorem evaluation_det_sq {u v : Word n → Coords n}
    (hu : Joint n a u) (hv : Joint n a v) (sm : ‖Complex.exp (-a)‖ < 1)
    (φ : Word n → Coords n → ℂ) :
    (evaluation φ u).det^2 = (evaluation φ v).det^2 := by
  obtain ⟨e,he⟩ := hu.reindex hv sm
  have eq : evaluation φ u * (evaluation φ u)ᵀ = evaluation φ v * (evaluation φ v)ᵀ := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.mul_apply,Matrix.transpose_apply,evaluation,Matrix.of_apply]
    exact Fintype.sum_equiv e _ _ fun k => by rw [he]
  simpa only [Matrix.det_mul,Matrix.det_transpose,←sq] using congrArg Matrix.det eq

def raw (q : ℂ) (φ : Word n → Coords n → ℂ) : ℂ :=
  if h : ∃ c, ∃ y : ℂ, Complex.exp (-y) = q ∧ Joint n y c then
    (evaluation φ h.choose).det^2 else 0

theorem Joint.raw_eq {c : Word n → Coords n} (h : Joint n a c)
    (sm : ‖Complex.exp (-a)‖ < 1) (φ : Word n → Coords n → ℂ) :
    raw (Complex.exp (-a)) φ = (evaluation φ c).det^2 := by
  have k : ∃ d, ∃ y : ℂ, Complex.exp (-y) = Complex.exp (-a) ∧ Joint n y d :=
    ⟨c,a,rfl,h⟩
  rw [raw,dite_eq_left k]
  obtain ⟨y,e,hy⟩ := k.choose_spec
  exact evaluation_det_sq (hy.change (by rwa [e]) e) h sm φ

variable {q x : ℂ → ℂ} {φ : ℂ → Word n → Coords n → ℂ}

def result (q : ℂ → ℂ) (φ : ℂ → Word n → Coords n → ℂ) (t : ℂ) : ℂ :=
  raw (q t) (φ t)

/-- A local lift of the parameter to the logarithm plane. The compact
set can depend on the point, and need not contain q=0. -/
structure Chart (q x : ℂ → ℂ) (a : ℂ) where
  Y : Set ℂ
  compact : IsCompact Y
  conn : IsPreconnected Y
  sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1
  r : ℝ
  hr : 0 < r
  ref : (r:ℂ) ∈ Y
  η : ℂ → Y
  analytic : AnalyticAt ℂ (fun z => (η z).val) a
  punctured : Tendsto (fun z => (η z).val) (𝓝[≠] a) (𝓝[≠] (η a).val)
  coords : ∀ᶠ z in 𝓝 a, q z = Complex.exp (-(η z).val) ∧
    x z = 2*Complex.cosh (η z).val

variable (d : Chart q x a)

def Good (f : ℂ → Coords n → ℂ) : Prop :=
  ∃ p : graph n d.Y, (proj p).val = d.r ∧ Single p ∧
    ∀ᶠ z in 𝓝 a, ∀ u : graph n d.Y, proj u = d.η z →
      f z u.val.2 = if u ∈ connectedComponent p then 1 else 0

def Tested (f : ℂ → Coords n → ℂ) : Prop :=
  ∃ B : ℂ → Sq n ℂ, Entry B a ∧
    ∀ᶠ z in 𝓝 a, (∃ c, Joint n (d.η z).val c) → B z ∈ fcAlgebra n (x z) ∧
      ∀ (u : Coords n) (v : Word n → ℂ), v ≠ 0 →
      (∀ i, samples n (d.η z).val i *ᵥ v = u i • v) → B z *ᵥ v = f z u • v

variable {d} {f : ℂ → Coords n → ℂ}

theorem Good.tested (h : Good d f) : Tested d f := by
  obtain ⟨p,he,hp,ef⟩ := h
  obtain ⟨P,hP,mp,act⟩ := hp.project d.hr he d.compact d.conn d.sm (d.η a)
  have c : Tendsto d.η (𝓝 a) (𝓝 (d.η a)) :=
    tendsto_subtype_rng.mpr d.analytic.continuousAt
  refine ⟨fun z => P (d.η z).val,fun i j =>
    (hP i j).comp (f:=fun z => (d.η z).val) (x:=a) d.analytic,?_⟩
  filter_upwards [d.coords,ef,c.eventually act] with z hz e g _
  refine ⟨by rw [hz.2];exact mp (d.η z),fun u v nv hv => ?_⟩
  let b : graph n d.Y := ⟨(d.η z,u),
    (sample_iff (d.sm _ (d.η z).property) u).mpr ⟨v,nv,hv⟩⟩
  have eb : f z u = if b ∈ connectedComponent p then 1 else 0 := e b rfl
  rw [g b rfl v hv,eb,ite_smul,one_smul,zero_smul]

theorem observations (h : ∀ i, Tested d (fun z => φ z i)) :
    ∃ B : ℂ → Word n → Sq n ℂ, (∀ i, Entry (fun z => B z i) a) ∧
      ∀ᶠ z in 𝓝 a, (∃ c, Joint n (d.η z).val c) →
        (∀ i, B z i ∈ fcAlgebra n (x z)) ∧ result q φ z = traceGram (B z) := by
  choose B hB ev using h
  refine ⟨fun z i => B i z,hB,?_⟩
  filter_upwards [eventually_all.mpr ev,d.coords] with z hz hz' hreg
  refine ⟨fun i => (hz i hreg).1,?_⟩
  obtain ⟨c,hc⟩ := hreg
  obtain ⟨v,hv⟩ := hc.basis (d.sm _ (d.η z).property)
  rw [result,hz'.1,hc.raw_eq (d.sm _ (d.η z).property)]
  exact (gram_basis _ v (evaluation (φ z) c)
    (fun i j => (hz i ⟨c,hc⟩).2 (c j) (v j) (v.ne_zero j) (hv j))).symm

end XXZ.Arithmetic.Axis
end

/-! Exterior D.6, Step 31 check T1–T3. Extension of the squared
evaluation determinant, including all exceptional fibres. Only one
real sequence is needed for its normalized leading value at q = 0,
provided a finite-order pole bound is available in the punctured disk. -/

noncomputable section
open Polynomial Matrix Set Filter Metric
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Step61.Fixed.Comparison Exterior
variable {n : ℕ} {a : ℂ} {f g : ℂ → ℂ}

def fill (f : ℂ → ℂ) (z : ℂ) : ℂ := limUnder (𝓝[≠] z) f

theorem fill_eq (hg : AnalyticAt ℂ g a) (e : f =ᶠ[𝓝[≠] a] g) :
    fill f =ᶠ[𝓝 a] g := by
  filter_upwards [hg.eventually_analyticAt,eventually_nhds_nhdsWithin.mpr e] with z h he
  have eh : f =ᶠ[𝓝[≠] z] g := by
    by_cases hz : z = a
    · subst z
      exact e
    rw [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hz)] at he
    exact he.filter_mono nhdsWithin_le_nhds
  exact (h.continuousAt.continuousWithinAt.tendsto.congr' eh.symm).limUnder_eq

theorem gram_analytic {B : ℂ → Word n → Sq n ℂ}
    (h : ∀ i, Entry (fun z => B z i) a) :
    AnalyticAt ℂ (fun z => traceGram (B z)) a := by
  apply analytic_det
  intro i j
  simp only [Matrix.of_apply,Matrix.trace,Matrix.diag_apply]
  exact Finset.analyticAt_fun_sum _ fun k _ => ((h i).mul (h j)) k k

variable {q x s : ℂ → ℂ} {φ : ℂ → Word n → Coords n → ℂ}

def scaled (q s : ℂ → ℂ) (φ : ℂ → Word n → Coords n → ℂ) (t : ℂ) : ℂ :=
  result q φ t * s t

theorem tested_extend {d : Chart q x a}
    (h : ∀ i, Tested d (fun z => φ z i)) (hs : AnalyticAt ℂ s a) :
    AnalyticAt ℂ (fill (scaled q s φ)) a ∧
      Nonempty (Observations n x (fill (scaled q s φ)) a) ∧
      (scaled q s φ a ≠ 0 → fill (scaled q s φ) a = scaled q s φ a) ∧
      Tendsto (scaled q s φ) (𝓝[≠] a) (𝓝 (fill (scaled q s φ) a)) := by
  obtain ⟨B,hB,e⟩ := observations h
  let g (t : ℂ) := traceGram (B t) * s t
  have hg : AnalyticAt ℂ g a := (gram_analytic hB).mul hs
  have ep := e.filter_mono (nhdsWithin_le_nhds (s:={a}ᶜ))
  have reg := d.punctured.eventually (punctured_joint n d.hr d.ref d.conn d.sm (d.η a).property)
  have eq : scaled q s φ =ᶠ[𝓝[≠] a] g := by
    filter_upwards [ep,reg] with z hz hreg
    exact congrArg (· * s z) (hz hreg).2
  have ha := fill_eq hg eq
  refine ⟨hg.congr ha.symm,⟨⟨B,s,hB,hs,(ep.and reg).mono fun _ h => (h.1 h.2).1,
    ha.filter_mono nhdsWithin_le_nhds⟩⟩,?_,?_⟩
  · intro hn
    have hr : result q φ a ≠ 0 := left_ne_zero_of_mul hn
    have good : ∃ c, Joint n (d.η a).val c := by
      have he := d.coords.self_of_nhds.1
      rw [result,he,raw] at hr
      split at hr
      · rename_i h
        obtain ⟨c,y,ec,hc⟩ := h
        exact ⟨c,hc.change (by rw [ec]; exact d.sm _ (d.η a).property) ec⟩
      · exact False.elim (hr rfl)
    exact ha.self_of_nhds.trans (congrArg (· * s a) (e.self_of_nhds good).2.symm)
  · rw [ha.self_of_nhds]
    exact hg.continuousAt.continuousWithinAt.tendsto.congr' eq.symm

/-- Square determinant before replacing the exceptional values.
The estimate near the origin permits an arbitrary finite pole order,
depending on the chain. In particular no uniform pole estimate is used
in the application of Jensen's formula. -/
structure Scheme (n : ℕ) (x : ℂ → ℂ) (R : ℝ) where
  q : ℂ → ℂ
  s : ℂ → ℂ
  φ : ℂ → Word n → Coords n → ℂ
  bad : Finset (Word n)
  charts : ∀ a ∈ closedBall (0:ℂ) R, a ≠ 0 → AnalyticAt ℂ s a ∧
    ∃ d : Chart q x a, (∀ i ∈ bad, Tested d (fun z => φ z i)) ∧
      ∀ i ∉ bad, Good d (fun z => φ z i)
  finitePole : ∃ k : ℕ, 0 < k ∧
    Tendsto (fun z => z^k * scaled q s φ z) (𝓝[≠] 0) (𝓝 0)
  initial : ∃ u : ℕ → ℂ, Tendsto u atTop (𝓝[≠] 0) ∧
    Tendsto (fun i => scaled q s φ (u i)) atTop (𝓝 1)

namespace Scheme

variable {R : ℝ} (d : Scheme n x R)

def F := fill (scaled d.q d.s d.φ)

theorem off {a : ℂ} (ha : a ∈ closedBall (0:ℂ) R) (hn : a ≠ 0) :
    AnalyticAt ℂ d.F a ∧ Nonempty (Observations n x d.F a) ∧
      (scaled d.q d.s d.φ a ≠ 0 → d.F a = scaled d.q d.s d.φ a) ∧
      Tendsto (scaled d.q d.s d.φ) (𝓝[≠] a) (𝓝 (d.F a)) := by
  obtain ⟨hs,c,hb,hg⟩ := d.charts a ha hn
  exact tested_extend (d:=c) (fun i => by
    by_cases h : i ∈ d.bad
    · exact hb i h
    · exact (hg i h).tested) hs

theorem pole (hR : 0 < R) : MeromorphicAt d.F 0 := by
  obtain ⟨k,hk,hp⟩ := d.finitePole
  let g (z : ℂ) := z^k * d.F z
  have he : ∀ᶠ z in 𝓝[≠] (0:ℂ), z ∈ closedBall (0:ℂ) R ∧ z ≠ 0 :=
    (eventually_nhdsWithin_of_eventually_nhds
      (eventually_mem_set.mpr (closedBall_mem_nhds _ hR))).and self_mem_nhdsWithin
  have ht : Tendsto g (𝓝[≠] 0) (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    have h := Metric.tendsto_nhds.mp hp (ε/2) (half_pos hε)
    filter_upwards [he,eventually_eventually_nhdsWithin.mpr h] with z hz hv
    have t : Tendsto (fun w => w^k * scaled d.q d.s d.φ w) (𝓝[≠] z) (𝓝 (g z)) :=
      (continuousWithinAt_id.tendsto.pow k).mul (d.off hz.1 hz.2).2.2.2
    rw [nhdsWithin_eq_nhds.mpr (isClosed_singleton.isOpen_compl.mem_nhds hz.2)] at hv
    have bl := le_of_tendsto (t.dist tendsto_const_nhds)
      ((hv.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le)
    exact lt_of_le_of_lt bl (half_lt_self hε)
  have hg : AnalyticAt ℂ g 0 := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [he] with z hz
      exact ((analyticAt_id.pow k).mul (d.off hz.1 hz.2).1).differentiableAt
    · rw [continuousAt_iff_punctured_nhds,show g 0 = 0 by simp [g,zero_pow hk.ne']]
      exact ht
  exact ⟨k,by simpa only [sub_zero,smul_eq_mul] using hg⟩

theorem anchor (hR : 0 < R) : ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧
    g 0 = 1 ∧ d.F =ᶠ[𝓝[≠] 0] g := by
  obtain ⟨u,hu,h⟩ := d.initial
  have hit : Tendsto (d.F ∘ u) atTop (𝓝 1) := by
    apply h.congr'
    have ev := hu.mono_right nhdsWithin_le_nhds
    filter_upwards [ev.eventually (eventually_mem_set.mpr (closedBall_mem_nhds _ hR)),
      hu.eventually self_mem_nhdsWithin,h.eventually_ne one_ne_zero] with i hi hn hne
    exact ((d.off hi hn).2.2.1 hne).symm
  have nonneg : 0 ≤ meromorphicOrderAt d.F 0 := by
    by_contra! neg
    apply not_tendsto_atTop_of_tendsto_nhds hit.norm
    rw [tendsto_norm_atTop_iff_cobounded]
    exact (tendsto_cobounded_of_meromorphicOrderAt_neg neg).comp hu
  obtain ⟨g,hg,eg⟩ := (d.pole hR).meromorphicOrderAt_nonneg_iff.mp nonneg
  have c := hg.continuousAt.tendsto.comp (hu.mono_right nhdsWithin_le_nhds)
  exact ⟨g,hg,tendsto_nhds_unique c (hit.congr' (hu.eventually eg)),eg⟩

def normalized := Function.update d.F 0 1

theorem normalized_eq (ha : a ≠ 0) : d.normalized a = d.F a :=
  Function.update_of_ne ha _ _

theorem normalized_analytic (hR : 0 < R) :
    AnalyticOnNhd ℂ d.normalized (closedBall 0 R) := by
  intro a ha
  by_cases hn : a = 0
  · subst a
    obtain ⟨g,hg,h0,eg⟩ := d.anchor hR
    apply hg.congr
    filter_upwards [eventually_nhdsWithin_iff.mp eg] with z hz
    by_cases he : z = 0
    · simp [normalized,he,h0]
    rw [d.normalized_eq he,hz he]
  · apply (d.off ha hn).1.congr
    filter_upwards [eventually_ne_nhds hn] with z hz
    exact (d.normalized_eq hz).symm

theorem normalized_obs (ha : a ∈ closedBall (0:ℂ) R) (hn : a ≠ 0) :
    Nonempty (Observations n x d.normalized a) := by
  obtain ⟨o⟩ := (d.off ha hn).2.1
  refine ⟨⟨o.B,o.scalar,o.analytic,o.hol,o.member,?_⟩⟩
  filter_upwards [o.value,eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds hn)] with z hz ne
  rw [d.normalized_eq ne,hz]

end Scheme
end XXZ.Arithmetic.Axis
end

/-! Step 67 §1 (3), exterior D.6. A single test per good label suffices.
Bounding the factorial of the full determinant costs O(D n), which is
negligible on the scale D n² even when there are no bad labels. -/

noncomputable section
open Matrix Set Filter Metric
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step22 Step33 Step37 Step61.Fixed.Comparison Exterior Near

variable {n : ℕ} {x : ℂ → ℂ} {R r C : ℝ}

private theorem factorial_le (n : ℕ) :
    ((D n).factorial : ℝ) ≤ Real.exp (dimR n * (2*n)) := by
  have eq : (D n:ℝ) = dimR n := by rw [D,sector_card];rfl
  have e : (D n:ℝ) ≤ Real.exp (2*n) := by
    have h : (D n:ℝ) ≤ 2^(2*n) := by
      rw [D,sector_card]
      exact_mod_cast Nat.choose_le_two_pow (2*n) n
    refine h.trans ?_
    rw [←Real.log_le_iff_le_exp (by positivity),Real.log_pow,Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])
  rw [←eq,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) e (D n))
  exact_mod_cast Nat.factorial_le_pow (D n)

theorem det_bound (V : Sq n ℂ) (S : Finset (Word n)) (b : ℝ)
    (h : ∀ i j, ‖V i j‖ ≤ if i ∈ S then Real.exp b else 1) :
    ‖V.det‖ ≤ Real.exp (dimR n * (2*n) + S.card*b) := by
  let u (i : Word n) : ℝ := if i ∈ S then Real.exp b else 1
  have pos (i) : 0 < u i := by unfold u;split <;> positivity
  let B := Matrix.of fun i j => V i j / (u i:ℂ)
  have hb : ∀ i j, ‖B i j‖ ≤ 1 := by
    intro i j
    rw [show B i j = V i j / (u i:ℂ) from rfl,norm_div,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos (pos i),div_le_one (pos i)]
    exact h i j
  have hd : ‖B.det‖ ≤ Real.exp (dimR n * (2*n)) := by
    have e := Matrix.det_le (A:=B) (abv:=NormedField.toAbsoluteValue ℂ) (x:=1) hb
    rw [one_pow,nsmul_eq_mul,mul_one] at e
    exact e.trans (factorial_le n)
  have e : V = Matrix.of fun i j => (u i:ℂ) * B i j := by
    ext i j
    simp only [B,Matrix.of_apply]
    exact (mul_div_cancel₀ _ (show (u i:ℂ) ≠ 0 by exact_mod_cast (pos i).ne')).symm
  have p : (∏ i, ‖(u i:ℂ)‖) = Real.exp (S.card*b) := by
    simp only [Complex.norm_real,Real.norm_eq_abs,fun i => abs_of_pos (pos i)]
    rw [Real.exp_nat_mul,←Finset.prod_const]
    exact Fintype.prod_ite_mem S (fun _ => Real.exp b)
  rw [e,Matrix.det_mul_column,norm_mul,norm_prod,p,Real.exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_right hd (Real.exp_pos _).le

/-- The two outer estimates concern only the discarded labels:
the cost per test and the scalar cancelling the anchor order. -/
def Scheme.Boundary (d : Scheme n x R) (C : ℝ) : Prop :=
  ∀ a ∈ sphere (0:ℂ) R, ∀ᶠ z in 𝓝[≠] a,
    ‖d.s z‖ ≤ Real.exp (d.bad.card * (C*n^2)) ∧
    ∀ i ∈ d.bad, ∀ η : ℂ, Complex.exp (-η) = d.q z →
      ∀ c : Coords n, PhysicalLine n η (recover n c) →
        ‖d.φ z i c‖ ≤ Real.exp (C*n^2)

def cost (n m : ℕ) (C : ℝ) := 4*n*dimR n + 3*m*(C*n^2)

theorem Scheme.Boundary.norm_le {d : Scheme n x R} (h : d.Boundary C)
    (hR : 0 < R) (a : ℂ) (ha : a ∈ sphere (0:ℂ) R) :
    ‖d.normalized a‖ ≤ Real.exp (cost n d.bad.card C) := by
  have hn : a ≠ 0 := by
    intro ha0
    exact hR.ne ((dist_self _).symm.trans (ha0 ▸ mem_sphere.mp ha))
  have hm := sphere_subset_closedBall ha
  obtain ⟨_,b,_,hg⟩ := d.charts a hm hn
  have hg' : ∀ i, ∀ᶠ z in 𝓝 a, i ∉ d.bad → ∀ c : Coords n,
      PhysicalLine n (b.η z).val (recover n c) → ‖d.φ z i c‖ ≤ 1 := by
    intro i
    by_cases hi : i ∈ d.bad
    · exact .of_forall fun _ h => False.elim (h hi)
    obtain ⟨p,_,_,e⟩ := hg i hi
    filter_upwards [e] with z hz _ c hc
    let u : graph n b.Y := ⟨(b.η z,c),hc⟩
    have eq : d.φ z i c = if u ∈ connectedComponent p then 1 else 0 := hz u rfl
    rw [eq]
    split <;> simp
  rw [d.normalized_eq hn]
  apply le_of_tendsto (d.off hm hn).2.2.2.norm
  have reg := b.punctured.eventually (punctured_joint n b.hr b.ref b.conn b.sm (b.η a).property)
  filter_upwards [h a ha,reg,(eventually_all.mpr hg').filter_mono nhdsWithin_le_nhds,
    b.coords.filter_mono nhdsWithin_le_nhds] with z hz hr good eq
  obtain ⟨c,hc⟩ := hr
  have he : ‖(evaluation (d.φ z) c).det‖ ≤
      Real.exp (dimR n * (2*n) + d.bad.card*(C*n^2)) := by
    apply det_bound
    intro i j
    split
    · rename_i hi
      exact hz.2 i hi _ eq.1.symm _ (hc.2 j)
    · rename_i hi
      exact good i hi _ (hc.2 j)
  rw [scaled,result,eq.1,hc.raw_eq (b.sm _ (b.η z).property),norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) he 2) hz.1
    (norm_nonneg _) (by positivity)).trans ?_
  rw [sq,←Real.exp_add,←Real.exp_add,cost]
  apply le_of_eq
  congr 1
  ring

theorem Scheme.interpolant (d : Scheme n x R) (h : d.Boundary C)
    (hR : 0 < R) (hr : r < R) {b : ℝ} (hb : cost n d.bad.card C ≤ b) :
    Nonempty (Interpolant n x r R b) :=
  ⟨⟨d.normalized,by simp [normalized],d.normalized_analytic hR,
    fun a ha => (h.norm_le hR a ha).trans (Real.exp_le_exp.mpr hb),
    fun _ ha hn => d.normalized_obs (closedBall_subset_closedBall hr.le ha) hn⟩⟩

/-- Step 67 only needs a vanishing proportion of bad labels. No repeated
cutoff selection or subquadratic bound per bad label is necessary. -/
def SingletonEstimate (G : Set ℂ) : Prop :=
  ∃ (x : ℂ → ℂ) (r R C : ℝ) (m : ℕ → ℕ), 0 < r ∧ r < R ∧ 0 ≤ C ∧ Covers x r G ∧
    Tendsto (fun n => (m n:ℝ)/dimR n) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∃ d : Scheme n x R, d.bad.card ≤ m n ∧ d.Boundary C

theorem SingletonEstimate.disk {G : Set ℂ} (h : SingletonEstimate G) :
    DiskEstimate G := by
  obtain ⟨x,r,R,C,m,hr,hR,hC,cv,tm,ev⟩ := h
  let e (n : ℕ) : ℝ := 4/n + 3*C*((m n:ℝ)/dimR n)
  have h4 : Tendsto (fun n : ℕ => (4:ℝ)/n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have te : Tendsto e atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using h4.add (tm.const_mul (3*C))
  refine ⟨x,r,R,e,hr,hR,cv,te,?_⟩
  filter_upwards [ev,eventually_ge_atTop 1] with n hn h1
  obtain ⟨d,hm,hb⟩ := hn
  have nd : 0 < dimR n := states_pos _
  have nn : 0 < (n:ℝ) := by exact_mod_cast h1
  refine ⟨by unfold e; positivity,d.interpolant hb (hr.trans hR) hR ?_⟩
  calc
    cost n d.bad.card C ≤ cost n (m n) C := by unfold cost;gcongr
    _ = e n * W n := by
      unfold cost e W
      field_simp

theorem axis_of_singletons (h : ∀ z : ℂ, z.im = 0 → 1 < ‖z‖ → ‖z‖ ≤ coarseRadius →
    ∃ G : Set ℂ, IsOpen G ∧ z ∈ G ∧ SingletonEstimate G) : AxisExclusion := by
  apply exclusion
  intro z hz hs hr
  obtain ⟨G,ho,hm,e⟩ := h z hz hs hr
  exact ⟨G,ho,hm,e.disk⟩

end XXZ.Arithmetic.Axis
end
