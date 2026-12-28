import XXZ.PhaseFourSiteXXXSimple
import XXZ.PhaseFourDetReal
import XXZ.PhaseFourDetShiftLift
import XXZ.PhaseFourSiteDirections
import XXZ.PhaseThreeGlobalFree

/-! Joint left eigenvectors for the homogeneous rational double
row in step60_isotropic §3. The physical XXZ frame has an invertible
limit and all spectral values preserve each limiting column.
A row of the inverse thus pairs nontrivially with any given nonzero
limiting common eigenvector. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Bethe

variable {n : ℕ} {α : Type} {f : Filter α} [f.NeBot]
  {r : Word n → ℂ}
section
variable {ι : Type} [Fintype ι] {B : α → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {v : α → ι → ℂ}

set_option maxHeartbeats 600000 in
theorem right_limit {r : ι → ℂ} (hb : Tendsto B f (𝓝 A)) (hv : Tendsto v f (𝓝 r))
    (hr : r ≠ 0) (a : α → ℂ) (ha : ∀ᶠ t in f, B t *ᵥ v t = a t • v t) :
    ∃ x : ℂ, Tendsto a f (𝓝 x) ∧ A *ᵥ r = x • r := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hr
  change r j ≠ 0 at hj
  have hm : Tendsto (fun t => B t *ᵥ v t) f (𝓝 (A *ᵥ r)) := by
    refine tendsto_pi_nhds.mpr fun l => ?_
    simp only [Matrix.mulVec,dotProduct]
    refine tendsto_finsetSum _ fun k _ => ?_
    have hc : Continuous (fun M : Matrix ι ι ℂ => M l k) := by fun_prop
    exact ((hc.tendsto A).comp hb).mul (tendsto_pi_nhds.mp hv k)
  have hu := tendsto_pi_nhds.mp hv j
  have hx : Tendsto a f (𝓝 ((A *ᵥ r) j / r j)) := by
    apply ((tendsto_pi_nhds.mp hm j).div hu hj).congr'
    filter_upwards [ha,hu.eventually_ne hj] with i hi hn
    rw [Pi.div_apply,hi,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  exact ⟨_,hx,tendsto_nhds_unique_of_eventuallyEq hm (hx.smul hv) ha⟩

end

theorem preserved {v' : ℂ → Word n → ℂ} (h : Eigenline n 0 v') (u : ℂ) :
    ∃ x : ℂ, transfer n (0:Fin (2*n) → ℂ) u *ᵥ v' 0 = x • v' 0 := by
  have hb := transfer_limit n (δ:=fun _ => (0:Fin (2*n) → ℂ)) (θ:=0)
    (fun _ => ⟨rfl,hasDerivAt_const _ _⟩) u
  have hv : Tendsto v' (𝓝[≠] (0:ℂ)) (𝓝 (v' 0)) :=
    (continuousAt_pi.mpr (fun j => (h.regular j).continuousAt)).tendsto.mono_left
      nhdsWithin_le_nhds
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h.ne
  change v' 0 j ≠ 0 at hj
  let M (z : ℂ) := inhomogeneousSectorTransfer (2*n) n z 0 (z*u)
  let a (z : ℂ) := (M z *ᵥ v' z) j / v' z j
  have ha : ∀ᶠ z in 𝓝[≠] (0:ℂ), M z *ᵥ v' z = a z • v' z := by
    filter_upwards [sinh_regular,h.action.filter_mono nhdsWithin_le_nhds,
      (tendsto_pi_nhds.mp hv j).eventually_ne hj] with z hz he hn
    obtain ⟨b,hb⟩ := he (M z) (fc_homogeneous_complex_mem n hz _)
    simp only [a,hb,Pi.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hn]
  obtain ⟨x,_,hx⟩ := right_limit hb hv h.ne a ha
  exact ⟨x,hx⟩

theorem diagonalized (n : ℕ) : ∃ W : FcMat n, IsUnit W.det ∧
    ∀ p : FcExpr Symbol, ∃ x, matrix p (0:Fin (2*n) → ℂ) * W = W * diagonal x := by
  obtain ⟨U,H,hH⟩ := frame_exists n 2
  obtain ⟨hu,hv⟩ := Det.real_frame hH (α:=0) (by simp)
  let W := Site.along H 0
  refine ⟨W,hu.self_of_nhds,fun p => ?_⟩
  have hx (j : Symbol) (i : Word n) :
      ∃ a : ℂ, inputs n 0 j *ᵥ Site.column H i 0 = a • Site.column H i 0 := by
    cases j with
    | inl k =>
      refine ⟨(sites (0:Fin (2*n) → ℂ)).coeff k,?_⟩
      simp [inputs,smul_mulVec]
    | inr b => exact preserved (hv i) _
  choose x he using hx
  refine ⟨fun i => p.eval (fun j => x j i),?_⟩
  ext i k
  rw [mul_diagonal]
  exact (congrFun ((p.eigen (l:=0) (by intro;simp) (fun j => he j k)).2) i).trans (mul_comm _ _)

theorem left_partner (hr : r ≠ 0) :
    ∃ l : Word n → ℂ, l ⬝ᵥ r = 1 ∧ ∀ (p : FcExpr Symbol) (x : ℂ),
      matrix p 0 *ᵥ r = x • r → l ᵥ* matrix p 0 = x • l := by
  obtain ⟨W,hu,hW⟩ := diagonalized n
  have h : W⁻¹ *ᵥ r ≠ 0 := by
    intro he
    apply hr
    rw [←one_mulVec r,←Matrix.mul_nonsing_inv W hu,←mulVec_mulVec,he,mulVec_zero]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  let b := fun k => W⁻¹ i k
  change b ⬝ᵥ r ≠ 0 at hi
  refine ⟨(b ⬝ᵥ r)⁻¹ • b,?_,fun p x hx => ?_⟩
  · rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ hi]
  obtain ⟨a,ha⟩ := hW p
  have hh : W⁻¹ * matrix p (0:Fin (2*n) → ℂ) = diagonal a * W⁻¹ := by
    calc
      _ = W⁻¹ * (matrix p (0:Fin (2*n) → ℂ) * W) * W⁻¹ := by
        rw [Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,mul_one]
      _ = _ := by rw [ha,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,one_mul]
  have hb : b ᵥ* matrix p (0:Fin (2*n) → ℂ) = a i • b := by
    funext j
    change (W⁻¹ * matrix p (0:Fin (2*n) → ℂ)) i j = _
    rw [hh,diagonal_mul];rfl
  have he : x = a i := by
    have h' := dotProduct_mulVec b (matrix p (0:Fin (2*n) → ℂ)) r
    rw [hx,hb,dotProduct_smul,smul_dotProduct] at h'
    exact mul_right_cancel₀ hi h'
  rw [smul_vecMul,hb,he,smul_comm]

end XXZ.Step61.Site.XXX

end

/-! Step60_isotropic §3. Specialization of all normalized solutions
at a fixed m, following FcSpecialize with the site shifts as
parameters. We only need convergence of the joint vectors and the
local injectivity of the scalar equations at their limits. -/
noncomputable section
open Matrix Filter Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step65 Auxiliary Step65.Det.Isotropic.Rational

variable {n m : ℕ} {θ : Fin (2*n) → ℂ} {E : FcExpr Symbol}
  {P : Vars n m → FcExpr Symbol} {x : Point n m} {r : Word n → ℂ}

abbrev Multiplicity (n m : ℕ) := Fin (Angle.dimension n m)

theorem Typical.eigenvalues (h : Typical n θ) (hm : m ≤ n)
    (he : Selector n m E) (hp : Reader P) :
    ∃ (v : Multiplicity n m → Word n → ℂ) (w : Multiplicity n m → Point n m),
      (∀ i, ‖v i‖ = 1) ∧ Function.Injective w ∧
      (∀ i, scalarSystem n m (w i) = output (sites θ)) ∧
      (∀ i, matrix E θ *ᵥ v i = v i) ∧ ∀ i j, values P θ j *ᵥ v i = w i j • v i := by
  obtain ⟨y,hy,ht,hs⟩ := (h.1 m hm).enumerate (sites_monic θ) hm (lifts n)
  choose τ hb hj using fun i => h.realize (ht i).2.2
  let A := fun i => (⟨sites θ,τ i,y i,hm,sites_monic θ,(ht i).1,hb i⟩ : Sample n m)
  choose v hv hv' using hj
  let u := fun i => (‖v i‖:ℂ)⁻¹ • v i
  have hu (i b) : transfer n θ (b-1/2) *ᵥ u i = (τ i).eval b • u i := by
    unfold u
    rw [mulVec_smul,hv' i b,smul_comm]
  refine ⟨u,fun i => normalized (y i),?_,?_,?_,?_,?_⟩
  · intro i
    unfold u
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv i))]
  · intro i j e
    apply hy
    apply first_unique _ _ (hs i j) ((ht i).1.trans (ht j).1.symm)
    change normalized (y i) = normalized (y j) at e
    rw [←normalized_first (y i),e,normalized_first]
  · intro i
    exact (target hm (sites_monic θ)).mpr
      ⟨normalized_scalar hm _,(normalized_full _).trans (ht i).1⟩
  · intro i
    have he' : E.eval (read (sites θ) (τ i)) = 1 := (he m (A i)).trans (ite_eq_left rfl)
    rw [right (hu i),he',one_smul]
  intro i j
  exact (right (hu i) (P j)).trans (congrArg (fun a : ℂ => a • u i) (hp (A i) j))

theorem local_injective (hs : Simple x) :
    ∃ U ∈ 𝓝 x, Set.InjOn (scalarSystem n m) U := by
  let F := scalarSystem n m
  have ha : AnalyticAt ℂ F x := Chart.Family.mv_map (v:=id) analyticAt_id (system K)
  have hi : Function.Injective (fderiv ℂ F x) := hs
  have hu : Function.Surjective (fderiv ℂ F x) :=
    (LinearMap.injective_iff_surjective (f:=(fderiv ℂ F x).toLinearMap)).mp hi
  let e := ContinuousLinearEquiv.ofBijective (fderiv ℂ F x)
    (LinearMap.ker_eq_bot.mpr hi) (LinearMap.range_eq_top.mpr hu)
  have he : HasStrictFDerivAt F (e : Point n m →L[ℂ] Point n m) x := by
    unfold e
    rw [ContinuousLinearEquiv.coe_ofBijective]
    exact ha.hasStrictFDerivAt
  let U := {y | he.localInverse F e x (F y) = y}
  refine ⟨U,he.eventually_left_inverse,?_⟩
  intro z hz y hy hzy
  exact hz.symm.trans ((congrArg (he.localInverse F e x) hzy).trans hy)

theorem center_limit (hn : 0 < n) (hm : m ≤ n)
    (he : Selector n m E) (hp : Reader P)
    {t : ℕ → Fin (2*n) → ℂ} {v : ℕ → Word n → ℂ} {w : ℕ → Point n m}
    (ht : Tendsto t atTop (𝓝 0)) (hv : Tendsto v atTop (𝓝 r)) (hr : r ≠ 0)
    (he' : ∀ k, matrix E (t k) *ᵥ v k = v k)
    (hw : ∀ k j, values P (t k) j *ᵥ v k = w k j • v k) :
    ∃ (y : Point n m) (l : Word n → ℂ), Tendsto w atTop (𝓝 y) ∧ Center n m y E P l r := by
  obtain ⟨l,hl,hL⟩ := left_partner hr
  have he0 : matrix E (0:Fin (2*n) → ℂ) *ᵥ r = r := by
    have ht' := (matrix_continuous E).continuousAt.tendsto.comp ht
    exact tendsto_nhds_unique_of_eventuallyEq
      (Step60.Free.Compression.tendsto_vec ht' hv) hv (Eventually.of_forall he')
  have hel := hL E 1 (by rw [he0,one_smul])
  rw [one_smul] at hel
  choose y hy hy' using fun j =>
    right_limit ((matrix_continuous (P j)).continuousAt.tendsto.comp ht)
      hv hr (fun k => w k j) (Eventually.of_forall fun k => hw k j)
  exact ⟨y,l,tendsto_pi_nhds.mpr hy,hn,hm,he,hp,hel,he0,hl,
    fun j => hL (P j) _ (hy' j),hy'⟩

theorem homogeneous (hn : 0 < n) (hm : m ≤ n) :
    ∃ x : Multiplicity n m → Point n m, Function.Injective x ∧
      ∀ i, scalar (x i) = 0 ∧ full 0 K (x i) = X*X^(2*n) ∧ Simple (x i) := by
  obtain ⟨E,hE⟩ := selector hn hm
  obtain ⟨P,hP⟩ := Sample.reader hn hm
  obtain ⟨t,hh,ht⟩ := mem_closure_iff_seq_limit.mp (mem_of_mem_nhds (typical n))
  choose v w hv hw hf he hw' using fun k =>
    Typical.eigenvalues (hh k) hm hE (show Reader P from hP)
  let S := Set.univ.pi (fun _ : Multiplicity n m => Metric.sphere (0 : Word n → ℂ) 1)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hvs : ∀ k, v k ∈ S := fun k i _ => by simpa [Metric.mem_sphere] using hv k i
  obtain ⟨r,hr,φ,hφ,ht'⟩ := hS.tendsto_subseq hvs
  have hr0 (i) : r i ≠ 0 := by
    intro e
    have h := hr i (Set.mem_univ i)
    simp [e] at h
  choose y l hy hC using fun i =>
    center_limit hn hm hE (show Reader P from hP) (t:=t ∘ φ)
      (v:=fun k => v (φ k) i) (w:=fun k => w (φ k) i)
      (ht.comp hφ.tendsto_atTop) (tendsto_pi_nhds.mp ht' i) (hr0 i)
      (fun k => he (φ k) i) (fun k => hw' (φ k) i)
  have hs (i) := (hC i).simple (lifts n)
  refine ⟨y,?_,fun i => ⟨((hC i).full (lifts n)).1,((hC i).full (lifts n)).2,hs i⟩⟩
  intro i j hij
  obtain ⟨U,hU,hu⟩ := local_injective (hs i)
  obtain ⟨k,hi,hj⟩ := ((hy i).eventually (eventually_mem_set.mpr hU) |>.and
    ((hy j).eventually (eventually_mem_set.mpr (show U ∈ 𝓝 (y j) by rw [←hij];exact hU)))).exists
  exact hw (φ k) (hu hi hj ((hf (φ k) i).trans (hf (φ k) j).symm))

end XXZ.Step61.Site.XXX

end

/-! Compare the branches lifted from (5) with the actual physical
columns. At each sufficiently small positive real parameter, the
finite free coordinate ring bounds the number of points of the
homogeneous XXZ fibre. Meromorphic continuation then gives the
matching on a punctured neighbourhood of zero. -/
noncomputable section
open Matrix Filter Polynomial Complex
open scoped Topology
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step37.FcWronskian Step65

variable {n : ℕ} {v : Labels n → ℂ → Index n → ℂ}
    {w : Word n → ℂ → Index n → ℂ} {H : ℂ → FcMat n}

theorem exhaust {η : ℝ} (hη : 0 < η) (y : Labels n → Index n → ℂ)
    (hi : Function.Injective y) (he : ∀ i, site n (cosh η) (y i) = X^(2*n))
    {x : Index n → ℂ} (hx : site n (cosh η) x = X^(2*n)) :
    ∃ i, y i = x := by
  let f := coordinate (n:=n) (cosh η)
  have hfin := finite_coordinate_ring n hη
  have hfree := free_coordinate_ring n hη
  have hg : WeightedMap.General f ((2*n).choose n) := by
    rw [←generic_rank n hη]
    exact WeightedMap.general f
  have h (z : Index n → ℂ) (hz : site n (cosh η) z = X^(2*n)) (j : Index n) :
      MvPolynomial.eval z (f j) = (0:Index n → ℂ) j := by
    have hj : (finSumFinEquiv j).val < 2*n := by
      rw [two_mul]
      exact (finSumFinEquiv j).isLt
    rw [show f j = coordinate (cosh η) j by rfl,coordinate_eval,mapCoeff,hz,coeff_X_pow,
      ite_eq_right hj.ne]
    rfl
  let e := (Fintype.equivFinOfCardEq ((label_count n).trans (sector_card (2*n) n))).symm
  obtain ⟨i,hi⟩ := WeightedMap.free_exhausts f hg 0 (y ∘ e) (hi.comp e.injective)
    (fun i => h _ (he (e i))) _ (h _ hx)
  exact ⟨e i,hi⟩

theorem positive_limit : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · simpa using (continuous_ofReal.tendsto (0:ℝ)).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact ofReal_ne_zero.mpr (show 0 < x from hx).ne'

theorem match_column
    (ha : ∀ i, AnalyticAt ℂ (v i) 0)
    (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (fun i => v i z))
    (hv : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i, site n (cosh z) (v i z) = X^(2*n))
    (hw : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i, site n (cosh z) (w i z) = X^(2*n))
    (hc : ∀ i, Coordinates 0 (Site.column H i) (w i)) (i : Word n) :
    ∃ j, w i =ᶠ[𝓝[≠] (0:ℂ)] v j := by
  have he : ∃ j, ∃ᶠ z in 𝓝[≠] (0:ℂ), v j z = w i z := by
    apply frequently_exists.mp
    apply positive_limit.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin,positive_limit.eventually hi,
      positive_limit.eventually hv,positive_limit.eventually hw] with η hη h1 h2 h3
    exact exhaust (show 0 < η from hη) _ h1 h2 (h3 i)
  obtain ⟨j,hj⟩ := he
  have h (k : Index n) : ∀ᶠ z in 𝓝[≠] (0:ℂ), w i z k = v j z k := by
    have hh := (hc i k).1.sub (Chart.Family.get (ha j) k).meromorphicAt
    have hm := hh.frequently_zero_iff_eventuallyEq_zero.mp
      (hj.mono fun z hz => sub_eq_zero.mpr (congrFun hz.symm k))
    exact hm.mono fun _ hz => sub_eq_zero.mp hz
  exact ⟨j,(eventually_all.mpr h).mono fun _ hz => funext hz⟩

theorem actual_separation
    (hu : ∀ᶠ z in 𝓝 (0:ℂ), IsUnit (Site.along H z).det)
    (hc : ∀ i, Coordinates 0 (Site.column H i) (w i)) :
    ∃ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (fun i => w i z) := by
  have he (i : Word n) (j : Fin (2*n+1)) :
      ∀ᶠ z in 𝓝[≠] (0:ℂ), sampleMatrix n j.val z *ᵥ Site.column H i z =
        reciprocal (Q n (w i z)) n j.val • Site.column H i z := by
    obtain ⟨_,M,hm,hf,hg⟩ := (hc i).baxter j.val
    filter_upwards [(sample_action n j.val).unique (N:=M) ⟨hm,hf⟩ _,hg] with z hz h
    rw [hz,h]
  refine ((joint_frequent n (α:=0) rfl).and_eventually
    ((hu.filter_mono nhdsWithin_le_nhds).and
      (eventually_all.mpr fun i => eventually_all.mpr (he i)))).mono ?_
  rintro z ⟨⟨hs,c,hc'⟩,hw,hy⟩
  have hi := injective_columns hw hc' hs (fun i j => reciprocal (Q n (w i z)) n j.val) (by
    intro i j
    rw [Arithmetic.Exterior.samples,Arithmetic.Exterior.value_sum _ hs];exact hy i j)
  intro i j h'
  exact hi (by simp only [h'])

theorem matching
    (ha : ∀ i, AnalyticAt ℂ (v i) 0)
    (hi : ∀ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (fun i => v i z))
    (hv : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i, site n (cosh z) (v i z) = X^(2*n)) :
    ∃ (H : ℂ → FcMat n) (e : Word n ≃ Labels n),
      (∀ᶠ z in 𝓝 (0:ℂ), IsUnit (H z).det) ∧
      ∀ i, Coordinates 0 (fun z k => H z k i) (v (e i)) := by
  obtain ⟨U,H,w,h⟩ := Det.at_real n (x:=2) (α:=0) (by simp)
  have hu := (Det.real_frame h.physical h.parameter).1
  choose b hb using match_column ha hi hv h.homogeneous h.coordinates
  have hinj : Function.Injective b := by
    intro i j hij
    obtain ⟨z,hz,hi,hj⟩ := ((actual_separation hu h.coordinates).and_eventually
      ((hb i).and (hb j))).exists
    exact hz (hi.trans (by rw [hij];exact hj.symm))
  let e := Equiv.ofBijective b ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hinj,(label_count n).symm⟩)
  refine ⟨Site.along H,e,hu,fun i j => ?_⟩
  exact (h.coordinates i j).congr ((hb i).mono fun _ hz => congrFun hz j)

end XXZ.Step61.Site.XXX

end

/-! Transport the normalization, factorization and multiplicity
from the rational solutions to the actual columns in Step 65. -/
noncomputable section
open Polynomial Complex Filter Finset
open scoped Topology
namespace XXZ.Step61.Site.XXX
open Step33 Step37 Step37.FcWronskian Step65 Step65.Det Step65.Det.Isotropic
  Step65.Det.Isotropic.Rational
open Auxiliary (first full scalar)

variable {n m : ℕ}

theorem homogeneous_values (hm : m ≤ n) :
    ∃ x : Multiplicity n m → Point n m, Function.Injective x ∧
      (∀ i j, scalar (x i) = scalar (x j)) ∧
      ∀ i, full 0 K (x i) = X*X^(2*n) ∧ Simple (x i) := by
  by_cases hn : 0 < n
  · obtain ⟨x,hx,he⟩ := homogeneous hn hm
    exact ⟨x,hx,fun i j => (he i).1.trans (he j).1.symm,fun i => (he i).2⟩
  have hz : n = 0 := by omega
  subst n
  obtain ⟨B,hB,h⟩ := generic_one hm
  let c := (X:ℂ[X])^(2*0)
  have hc : c.IsMonicOfDegree (2*0) := ⟨natDegree_X_pow _,monic_X_pow _⟩
  have hne : MvPolynomial.eval (fun i => c.coeff i.val) B ≠ 0 := by
    intro he
    apply hB
    apply MvPolynomial.funext
    intro y
    rw [show y = (fun i => c.coeff i.val) from funext fun i => Fin.elim0 i,he,map_zero]
  obtain ⟨x,hx,he,hs⟩ := (h c hc hne).enumerate hc hm (lifts 0)
  exact ⟨x,hx,hs,fun i => ⟨(he i).1,(he i).2.1⟩⟩

theorem all_points (n : ℕ) :
    ∃ x : ∀ i : Labels n, Point n i.1.val,
      Function.Injective (fun i => first (x i)) ∧
      ∀ i, full 0 K (x i) = X*X^(2*n) ∧ Simple (x i) := by
  choose y hy hs he using fun j : Fin (n+1) => homogeneous_values (Nat.le_of_lt_succ j.isLt)
  refine ⟨fun i => y i.1 i.2,?_,fun i => he i.1 i.2⟩
  rintro ⟨j,i⟩ ⟨k,l⟩ h
  have hk : j = k := Fin.ext
    ((first_monic (y j i)).1.symm.trans
      ((congrArg natDegree h).trans (first_monic (y k l)).1))
  subst k
  apply congrArg (Sigma.mk j)
  apply hy
  exact first_unique _ _ (hs j i l)
    ((he j i).1.trans (he j l).1.symm) h

theorem factor_of_branch {w : ℂ → Index n → ℂ} {u p V R : ℂ → ℂ[X]} {x : Point n m}
    (h : Branch n m w u p V R) (he : u 0 = first x) (ha : AnalyticAt ℂ w 0) :
    Factor x w := by
  have h0 : Q n (w 0) = small u 0 * V 0 := by
    ext i
    have hL := ((input_family ha).1.coeff i).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
    have hR := ((h.small_family.mul h.hv).coeff i).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s:={(0:ℂ)}ᶜ))
    exact tendsto_nhds_unique_of_eventuallyEq hL hR
      (h.eq.mono fun z hz => congrArg (fun P : ℂ[X] => P.coeff i) hz.1)
  refine ⟨u,V,h.hu,h.hv,he,h.central.constant,?_⟩
  filter_upwards [h.size,eventually_nhdsWithin_iff.mp h.eq] with z hs hz
  refine ⟨hs.1,?_⟩
  by_cases hn : z = 0
  · rwa [hn]
  exact (hz hn).1

theorem separated {v : Labels n → ℂ → Index n → ℂ}
    {x : ∀ i : Labels n, Point n i.1.val}
    (hi : Function.Injective (fun i => first (x i)))
    (hf : ∀ i, Factor (x i) (v i)) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), Function.Injective (fun i => v i z) := by
  have h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∀ i j, v i z = v j z → i = j := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases hij : i=j
    · exact Eventually.of_forall fun _ _ => hij
    filter_upwards [(hf i).separate (hf j) (.inr (hi.ne hij))] with z hz using
      fun he => (hz he).elim
  exact h.mono fun _ hz {_ _} => hz _ _

theorem count_labels (e : Word n ≃ Labels n) (j : ℕ) (hj : j ≤ n) :
    (univ.filter (fun i => (e i).1.val = j)).card = Angle.dimension n j := by
  let k : Fin (n+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  let f (a : Labels n) := if a.1.val=j then (1:ℕ) else 0
  have h : ∑ i, f (e i) = Angle.dimension n j := by
    rw [Equiv.sum_comp e f,Fintype.sum_sigma]
    rw [sum_eq_single_of_mem k (mem_univ _)]
    · simp [f,k]
    intro b _ hb
    have he : b.val ≠ j := fun h => hb (Fin.ext h)
    simp [f,he]
  simpa only [f,sum_boole,Nat.cast_id] using h

theorem positive_of_branches (n : ℕ)
    (hs : ∀ (m : ℕ), m ≤ n → ∀ x : Point n m, full 0 K x = X*X^(2*n) → Simple x →
      ∃ (w : ℂ → Index n → ℂ) (u p V R : ℂ → ℂ[X]), Branch n m w u p V R ∧
        u 0 = first x ∧ (∀ᶠ z in 𝓝 (0:ℂ), site n (cosh z) (w z) = X^(2*n)) ∧
        meromorphicOrderAt (fun z => (J (cosh z) (w z)).det) 0 =
          (((2*(m*(2*n-m-1)):ℕ):ℤ):WithTop ℤ) ∧ AnalyticAt ℂ w 0) :
    AtPositive n := by
  obtain ⟨x,hx,he⟩ := all_points n
  choose w u p V R hb hu hsite hj ha using fun i : Labels n =>
    hs i.1.val (Nat.le_of_lt_succ i.1.isLt) (x i) (he i).1 (he i).2
  have hi := separated hx (fun i => factor_of_branch (hb i) (hu i) (ha i))
  obtain ⟨H,e,hH,hc⟩ := matching ha hi ((eventually_all.mpr hsite).filter_mono nhdsWithin_le_nhds)
  exact ⟨fun i => (e i).1.val,H,w ∘ e,u ∘ e,p ∘ e,V ∘ e,R ∘ e,
    hH,hc,fun i => hb (e i),fun i => hj (e i),count_labels e⟩

end XXZ.Step61.Site.XXX

end



