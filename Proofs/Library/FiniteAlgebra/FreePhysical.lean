import XXZ.PhaseThreeFreeVariations
import Mathlib.Analysis.Calculus.Deriv.Slope
import XXZ.FcSiteAnalyticTransfer
import XXZ.PhaseThreeBaxterRows
import XXZ.PhaseThreeImaginaryMem
import XXZ.FcLiftedPencil
section
-- PhaseThreeFreeRates

/-! Step 60, free point §4. Compression of the derivative. The
auxiliary matrix K may be the separating operator minus its scalar
eigenvalue. At the centre its kernel is in the chosen group, with
right and left frames R,L. Since L*T(0)=0 at each chosen free node,
the difference quotient contains no derivative of an eigenvector.
Compactness selects a common limiting eigenvector, as in
FcSpecialize. This works for eigenvectors at nonzero anisotropy
without any choice of analytic eigenvectors. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Compression
variable {ι κ α : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem tendsto_vec {M : ℕ → Matrix κ ι ℂ} {A : Matrix κ ι ℂ}
    {w : ℕ → ι → ℂ} {v : ι → ℂ} (h : Tendsto M atTop (𝓝 A)) (hw : Tendsto w atTop (𝓝 v)) :
    Tendsto (fun k => M k *ᵥ w k) atTop (𝓝 (A *ᵥ v)) := by
  refine tendsto_pi_nhds.mpr fun j => ?_
  simp only [Matrix.mulVec,dotProduct]
  refine tendsto_finsetSum _ fun i _ => ?_
  have hc : Continuous (fun N : Matrix κ ι ℂ => N j i) := by fun_prop
  exact ((hc.tendsto _).comp h).mul (tendsto_pi_nhds.mp hw i)

theorem normalized {z : ℂ} (s : Finset α) {K : ℂ → Matrix ι ι ℂ}
    {T : α → ℂ → Matrix ι ι ℂ} {e : α → ℂ → ℂ}
    (h : ∃ v : ι → ℂ, v ≠ 0 ∧ K z *ᵥ v = 0 ∧ ∀ j ∈ s, T j z *ᵥ v = e j z • v) :
    ∃ v : ι → ℂ, ‖v‖ = 1 ∧ K z *ᵥ v = 0 ∧ ∀ j ∈ s, T j z *ᵥ v = e j z • v := by
  obtain ⟨v,hv,hk,he⟩ := h
  refine ⟨‖v‖⁻¹ • v,?_,?_,?_⟩
  · rw [norm_smul,norm_inv,Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  · rw [mulVec_smul,hk,smul_zero]
  intro j hj
  rw [mulVec_smul,he j hj,smul_comm]

theorem vector_subseq (s : Finset α) {K : ℂ → Matrix ι ι ℂ}
    {T : α → ℂ → Matrix ι ι ℂ} {e : α → ℂ → ℂ}
    (hk : ContinuousAt K 0)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ v : ι → ℂ, v ≠ 0 ∧ K z *ᵥ v = 0 ∧
      ∀ j ∈ s, T j z *ᵥ v = e j z • v) :
    ∃ (x : ℕ → ℂ) (w : ℕ → ι → ℂ) (v : ι → ℂ),
      Tendsto x atTop (𝓝[≠] 0) ∧ Tendsto w atTop (𝓝 v) ∧ v ≠ 0 ∧ K 0 *ᵥ v = 0 ∧
      ∀ k, ∀ j ∈ s, T j (x k) *ᵥ w k = e j (x k) • w k := by
  obtain ⟨t,ht⟩ := exists_seq_tendsto (𝓝[≠] (0:ℂ))
  obtain ⟨a,ha⟩ := eventually_atTop.mp (ht.eventually h)
  let u (k : ℕ) := t (k+a)
  have hu : Tendsto u atTop (𝓝[≠] 0) := ht.comp (tendsto_add_atTop_nat a)
  choose v hv hvk he using fun k => normalized s (ha (k+a) (Nat.le_add_left _ _))
  have hv' (k) : v k ∈ Metric.sphere (0 : ι → ℂ) 1 := by
    rw [Metric.mem_sphere,dist_zero_right,hv]
  obtain ⟨r,hr,φ,hφ,hr'⟩ := (isCompact_sphere _ _).tendsto_subseq hv'
  have hn : r ≠ 0 := fun h => by simp [h] at hr
  have hz := hu.comp hφ.tendsto_atTop
  refine ⟨u ∘ φ,v ∘ φ,r,hz,hr',hn,?_,fun k => he (φ k)⟩
  have hc := hk.tendsto.comp (hz.mono_right nhdsWithin_le_nhds)
  exact tendsto_nhds_unique (tendsto_vec hc hr') (tendsto_const_nhds.congr'
    (Eventually.of_forall fun k => (hvk (φ k)).symm))

omit [Fintype κ] in
theorem rate (L : Matrix κ ι ℂ) {T : ℂ → Matrix ι ι ℂ} {e : ℂ → ℂ}
    {A : Matrix ι ι ℂ} {a : ℂ} {x : ℕ → ℂ} {w : ℕ → ι → ℂ} {v : ι → ℂ}
    (hx : Tendsto x atTop (𝓝[≠] 0)) (hw : Tendsto w atTop (𝓝 v))
    (ht : HasDerivAt T A 0) (he : HasDerivAt e a 0)
    (hl : L * T 0 = 0) (hz : e 0 = 0)
    (h : ∀ k, T (x k) *ᵥ w k = e (x k) • w k) :
    L *ᵥ (A *ᵥ v) = a • (L *ᵥ v) := by
  have hv := tendsto_vec (A := L) tendsto_const_nhds hw
  have h₁ := tendsto_vec (A := L) tendsto_const_nhds
    (tendsto_vec (ht.tendsto_slope.comp hx) hw)
  have h₂ := (he.tendsto_slope.comp hx).smul hv
  apply tendsto_nhds_unique h₁
  refine h₂.congr' (Eventually.of_forall fun k => ?_)
  change _root_.slope e 0 (x k) • (L *ᵥ w k) = L *ᵥ (_root_.slope T 0 (x k) *ᵥ w k)
  rw [slope_def_module,slope_def_module,hz,sub_zero,smul_mulVec,sub_mulVec,h,
    mulVec_smul,mulVec_sub,mulVec_smul,mulVec_mulVec,hl,zero_mulVec,sub_zero,smul_assoc,sub_zero]

theorem joint (s : Finset α) (L : Matrix κ ι ℂ) (R : Matrix ι κ ℂ)
    {K : ℂ → Matrix ι ι ℂ} {T : α → ℂ → Matrix ι ι ℂ} {e : α → ℂ → ℂ}
    {A : α → Matrix ι ι ℂ} {a : α → ℂ}
    (hk : ContinuousAt K 0) (hker : ∀ v, K 0 *ᵥ v = 0 → R *ᵥ (L *ᵥ v) = v)
    (ht : ∀ j ∈ s, HasDerivAt (T j) (A j) 0) (he : ∀ j ∈ s, HasDerivAt (e j) (a j) 0)
    (hl : ∀ j ∈ s, L * T j 0 = 0)
    (h : ∀ᶠ z in 𝓝[≠] (0:ℂ), ∃ v : ι → ℂ, v ≠ 0 ∧ K z *ᵥ v = 0 ∧
      ∀ j ∈ s, T j z *ᵥ v = e j z • v) :
    (∀ j ∈ s, e j 0 = 0) ∧ ∃ w : κ → ℂ, w ≠ 0 ∧ ∀ j ∈ s, (L * A j * R) *ᵥ w = a j • w := by
  obtain ⟨x,w,v,hx,hw,hv,hkv,hjoint⟩ := vector_subseq s hk h
  have hrv := hker v hkv
  have hn : L *ᵥ v ≠ 0 := fun he => hv (by rw [←hrv,he,mulVec_zero])
  have hz (j) (hj : j ∈ s) : e j 0 = 0 := by
    have ht' := hx.mono_right nhdsWithin_le_nhds
    have ha := tendsto_vec ((ht j hj).continuousAt.tendsto.comp ht') hw
    have hb := ((he j hj).continuousAt.tendsto.comp ht').smul hw
    have h₀ := tendsto_nhds_unique ha (hb.congr'
      (Eventually.of_forall fun k => (hjoint k j hj).symm))
    have hh := congrArg (L *ᵥ ·) h₀
    rw [mulVec_mulVec,hl j hj,zero_mulVec,mulVec_smul] at hh
    exact (smul_eq_zero.mp hh.symm).resolve_right hn
  refine ⟨hz,L *ᵥ v,hn,?_⟩
  intro j hj
  rw [←mulVec_mulVec,hrv,←mulVec_mulVec]
  exact rate L hx hw (ht j hj) (he j hj) (hl j hj) (hz j hj) (fun k => hjoint k j hj)

end XXZ.Step60.Free.Compression
end
end
section
-- PhaseThreeFreeTransferAnalytic

/-! Step 60, free point §4. Adapt FcSiteAnalyticTransfer to allow
the anisotropy to move along the local path. The normalization at
each vertex requires sinh η ≠ 0, valid near the free point. -/
noncomputable section
open scoped Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical
open Bethe Step37

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

section
variable {I : Type*} [DecidableEq I] {u : E → ℂ} {z : E}

private theorem localR_analyticAt (i j : I) {η : E → ℂ} (hη : AnalyticAt ℂ η z) (hn : Complex.sinh (η z) ≠ 0) (hu : AnalyticAt ℂ u z)
    (w : E → SpinAmplitudes I) (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) z) (x : I → Bool) :
    AnalyticAt ℂ (fun t => localR i j (η t) (u t) (w t) x) z := by
  by_cases h : x i = x j
  · simp only [localR, ite_eq_left h, div_eq_mul_inv]
    exact ((Complex.analyticAt_sinh.comp
      (hu.add hη)).mul ((Complex.analyticAt_sinh.comp hη).inv hn)).mul (hw x)
  · simp only [localR, ite_eq_right h, swapSpin, div_eq_mul_inv]
    exact (((Complex.analyticAt_sinh.comp hu).mul ((Complex.analyticAt_sinh.comp hη).inv hn)).mul (hw x)).add (hw _)

private theorem row_analyticAt (i : I) {η : E → ℂ} (hη : AnalyticAt ℂ η z) (hn : Complex.sinh (η z) ≠ 0) (bs : List I)
    (δ : E → I → ℂ) (hδ : ∀ j, AnalyticAt ℂ (fun t => δ t j) z)
    (hu : AnalyticAt ℂ u z) (w : E → SpinAmplitudes I)
    (hw : ∀ x, AnalyticAt ℂ (fun t => w t x) z) (x : I → Bool) :
    AnalyticAt ℂ (fun t => inhomogeneousSpinRow i (η t) (δ t) bs (u t) (w t) x) z := by
  induction bs generalizing w x with
  | nil => exact hw x
  | cons j bs ih =>
    let v := fun t => localR i j (η t) (u t + δ t j) (w t)
    have hv : ∀ x, AnalyticAt ℂ (fun t => v t x) z :=
      localR_analyticAt i j hη hn (hu.add (hδ j)) w hw
    exact localR_analyticAt i j hη hn (hu.sub (hδ j))
      (fun t => inhomogeneousSpinRow i (η t) (δ t) bs (u t) (v t)) (ih v hv) x

end

variable {L : ℕ} (M : ℕ)
section
variable {δ : E → Fin L → ℂ} {u : E → ℂ} {z : E}

theorem entry {η : E → ℂ} (hη : AnalyticAt ℂ η z) (hn : Complex.sinh (η z) ≠ 0) (hδ : AnalyticAt ℂ δ z) (hu : AnalyticAt ℂ u z)
    (s r : Sector L M) :
    AnalyticAt ℂ (fun t => inhomogeneousSectorTransfer L M (η t) (δ t) (u t) s r) z := by
  have hs : ∀ j : Option (Fin L), AnalyticAt ℂ (fun t => Option.elim' 0 (δ t) j) z := by
    rintro (_|j)
    · exact analyticAt_const
    · exact ((ContinuousLinearMap.proj j).analyticAt _).comp hδ
  have h (b : Bool) := row_analyticAt none hη hn ((List.ofFn (id : Fin L → Fin L)).map some)
    (fun t => Option.elim' 0 (δ t)) hs hu (fun _ => auxKet b (basisAmplitude r))
    (fun _ => analyticAt_const) (addAux b (sectorBits s))
  exact (h false).add (h true)

end

theorem transfer_analyticAt {δ : ℂ → Fin L → ℂ} {u : ℂ → ℂ} {z : ℂ}
    {η : ℂ → ℂ} (hη : AnalyticAt ℂ η z) (hn : Complex.sinh (η z) ≠ 0)
    (hδ : AnalyticAt ℂ δ z) (hu : AnalyticAt ℂ u z) :
    AnalyticAt ℂ (fun t => inhomogeneousSectorTransfer L M (η t) (δ t) (u t)) z :=
  matrix_analyticAt_of_entries (entry M hη hn hδ hu)

end XXZ.Step60.Free.Physical
end
end
section
-- PhaseThreeFreePhysicalPaths

/-! Step 60, free point §§1–4, and finite transfer algebra (F).
Keep the physical double row from BetheInhomogeneousTransfer and
the scalar numerators and denominator of PhaseThreeBaxterRows.
Multiplication by (sinh η / sinh (u+η))^(2L) switches to the
normalization of A in Step 14. The parameter along each path is
X=2 cosh η. The shifts are the actual cosh(2u±η), cosh(2u+3η). -/
noncomputable section
open Filter Complex Polynomial
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical
open Step33 Step37 Fusion

structure Path where
  η : ℂ → ℂ
  u : ℂ → ℂ
  coord : ∀ᶠ z in 𝓝 (0:ℂ), 2*cosh (η z) = z
  hη : AnalyticAt ℂ η 0
  hu : AnalyticAt ℂ u 0
  nz : sinh (η 0) ≠ 0
  nu : sinh (u 0+η 0) ≠ 0
  nd : sinh (2*u 0+η 0) ≠ 0

namespace Path
variable {n : ℕ} (p : Path)

def T (z : ℂ) := cosh (2*p.u z)
def V (z : ℂ) := cosh (2*p.u z+p.η z)
def scale (n : ℕ) (z : ℂ) := (sinh (p.η z) / sinh (p.u z+p.η z))^(2*(2*n))
def factor (n : ℕ) (z : ℂ) := p.scale n z / normDen n (p.η z) (p.u z)
def A (θ : FcSite n) (z : ℂ) := p.factor n z * numeratorA θ (p.η z) (p.u z)
def D (θ : FcSite n) (z : ℂ) := p.factor n z * numeratorD θ (p.η z) (p.u z)
def total (θ : FcSite n) (z : ℂ) := p.A θ z + p.D θ z
def transfer (θ : FcSite n) (z : ℂ) : FcMat n :=
  p.scale n z • Bethe.inhomogeneousSectorTransfer (2*n) n (p.η z) θ (p.u z)

theorem den_ne (n : ℕ) : normDen n (p.η 0) (p.u 0) ≠ 0 :=
  mul_ne_zero p.nd (pow_ne_zero _ p.nz)

theorem scale_analytic (n : ℕ) : AnalyticAt ℂ (p.scale n) 0 :=
  ((Complex.analyticAt_sinh.comp p.hη).div
    (Complex.analyticAt_sinh.comp (p.hu.add p.hη)) p.nu).pow _

theorem transfer_analytic (θ : FcSite n) : AnalyticAt ℂ (p.transfer θ) 0 :=
  (p.scale_analytic n).smul (transfer_analyticAt n p.hη p.nz
    (δ := fun _ => θ) analyticAt_const p.hu)

theorem dT : DifferentiableAt ℂ p.T 0 :=
  (Complex.analyticAt_cosh.comp ((analyticAt_const (v := (2:ℂ))).mul p.hu)).differentiableAt

theorem dV : DifferentiableAt ℂ p.V 0 :=
  (Complex.analyticAt_cosh.comp (((analyticAt_const (v := (2:ℂ))).mul p.hu).add p.hη)).differentiableAt

private theorem site_diff (θ : FcSite n) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u 0) :
    DifferentiableAt ℂ (fun z => sitePower θ (u z)) 0 := by
  have h (S : Finset (Fin (2*n))) :
      DifferentiableAt ℂ (fun z => ∏ i ∈ S, (FcWronskian.s (u z) - FcWronskian.s (θ i))) 0 := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((((Complex.analyticAt_sinh.comp hu).pow 2).differentiableAt).sub_const _).mul ih
  exact h Finset.univ

theorem factor_diff (n : ℕ) : DifferentiableAt ℂ (p.factor n) 0 := by
  have h : DifferentiableAt ℂ (fun z => normDen n (p.η z) (p.u z)) 0 :=
    ((Complex.analyticAt_sinh.comp (((analyticAt_const (v := (2:ℂ))).mul p.hu).add p.hη)).mul
      ((Complex.analyticAt_sinh.comp p.hη).pow (2*(2*n)))).differentiableAt
  exact (p.scale_analytic n).differentiableAt.div h (p.den_ne n)

theorem dA (θ : FcSite n) : DifferentiableAt ℂ (p.A θ) 0 :=
  (p.factor_diff n).mul (((((Complex.analyticAt_sinh.comp (p.hu.add p.hη)).differentiableAt).const_mul 2).mul
    (Complex.analyticAt_cosh.comp p.hu).differentiableAt).mul (site_diff θ (p.hu.add p.hη)))

theorem dD (θ : FcSite n) : DifferentiableAt ℂ (p.D θ) 0 :=
  (p.factor_diff n).mul (((((Complex.analyticAt_sinh.comp p.hu).differentiableAt).const_mul 2).mul
    (Complex.analyticAt_cosh.comp (p.hu.add p.hη)).differentiableAt).mul (site_diff θ p.hu))

theorem dtotal (θ : FcSite n) : DifferentiableAt ℂ (p.total θ) 0 := (p.dA θ).add (p.dD θ)

theorem left_shift {z : ℂ} (hz : 2*cosh (p.η z) = z) :
    Baxter.leftShift p.T p.V z = cosh (2*p.u z-p.η z) := by
  rw [Baxter.leftShift,T,V,cosh_add,cosh_sub]
  linear_combination -cosh (2*p.u z)*hz

theorem right_shift {z : ℂ} (hz : 2*cosh (p.η z) = z) :
    Baxter.rightShift p.T p.V z = cosh (2*p.u z+3*p.η z) := by
  rw [Baxter.rightShift,V,p.left_shift hz,
    show 2*p.u z+3*p.η z = (2*p.u z+p.η z)+2*p.η z by ring,
    show 2*p.u z-p.η z = (2*p.u z+p.η z)-2*p.η z by ring,
    cosh_add (2*p.u z+p.η z),cosh_sub,cosh_two_mul]
  linear_combination -(z+2*cosh (p.η z))*cosh (2*p.u z+p.η z)*hz +
    2*cosh (2*p.u z+p.η z) * cosh_sq_sub_sinh_sq (p.η z)

end Path
end XXZ.Step60.Free.Physical
end
end
section
-- PhaseThreeFreePhysicalScalar

/-! Step 60, free point §§2–4. At general sites we use a single
moving polynomial on a joint eigenvector of the uncompressed double
rows. Its variable is cosh(2u+η), hence the affine change of
variable in §2. The scalar eigenvalue need not be known at X=0:
on nodes where D(w)P(w²) is nonzero the Baxter ratio itself
supplies a differentiable continuation. -/
noncomputable section
open Polynomial Matrix Filter Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical
open Step33 Step37 Fusion

variable {n : ℕ}

def transform (n : ℕ) (Q : ℂ[X]) := C (2^n) * Q.comp ((X-1)*C (2⁻¹))

theorem transform_eval (n : ℕ) (Q : ℂ[X]) (v : ℂ) :
    (transform n Q).eval (cosh (2*v)) = 2^n * Q.eval (FcWronskian.s v) := by
  rw [transform,eval_mul,eval_C,eval_comp,eval_mul,eval_sub,eval_one,eval_C,eval_X]
  congr 2
  rw [FcWronskian.s,cosh_two_mul]
  linear_combination cosh_sq_sub_sinh_sq v / 2

namespace Path
variable (p : Path) (θ : FcSite n) (q : ℂ → ℂ[X])

def main (z : ℂ) := (q z).eval (p.V z)
def top (z : ℂ) :=
  p.A θ z * (q z).eval (Baxter.leftShift p.T p.V z) +
  p.D θ z * (q z).eval (Baxter.rightShift p.T p.V z)
def eigen (z : ℂ) := p.top θ q z / p.main q z

def Scalar (z τ : ℂ) : Prop :=
  τ * normDen n (p.η z) (p.u z) * (q z).eval (p.V z) =
    numeratorA θ (p.η z) (p.u z) * (q z).eval (cosh (2*p.u z-p.η z)) +
    numeratorD θ (p.η z) (p.u z) * (q z).eval (cosh (2*p.u z+3*p.η z))

theorem of_original {z τ : ℂ} {Q : ℂ[X]} (hq : q z = transform n Q)
    (h : τ * normDen n (p.η z) (p.u z) * Q.eval (FcWronskian.s (p.u z+p.η z/2)) =
      numeratorA θ (p.η z) (p.u z) * Q.eval (FcWronskian.s (p.u z-p.η z/2)) +
      numeratorD θ (p.η z) (p.u z) * Q.eval (FcWronskian.s (p.u z+3*p.η z/2))) :
    p.Scalar θ q z τ := by
  rw [Scalar,V,hq,
    show 2*p.u z+p.η z = 2*(p.u z+p.η z/2) by ring,
    show 2*p.u z-p.η z = 2*(p.u z-p.η z/2) by ring,
    show 2*p.u z+3*p.η z = 2*(p.u z+3*p.η z/2) by ring,
    transform_eval,transform_eval,transform_eval]
  linear_combination 2^n*h

theorem main_diff (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1)
    (hc : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0) :
    DifferentiableAt ℂ (p.main q) 0 :=
  (Baxter.moving_eval _ q hd hc p.dV.hasDerivAt).differentiableAt

theorem eigen_diff (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1)
    (hc : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0)
    (hn : p.main q 0 ≠ 0) : DifferentiableAt ℂ (p.eigen θ q) 0 := by
  have hl : DifferentiableAt ℂ (Baxter.leftShift p.T p.V) 0 :=
    (((hasDerivAt_id' (0:ℂ)).mul p.dT.hasDerivAt).sub p.dV.hasDerivAt).differentiableAt
  have hr : DifferentiableAt ℂ (Baxter.rightShift p.T p.V) 0 :=
    (((((hasDerivAt_id' (0:ℂ)).pow 2).sub_const 2).mul p.dV.hasDerivAt).sub
      hl.hasDerivAt).differentiableAt
  exact (((p.dA θ).mul (Baxter.moving_eval _ q hd hc hl.hasDerivAt).differentiableAt).add
    ((p.dD θ).mul (Baxter.moving_eval _ q hd hc hr.hasDerivAt).differentiableAt)).div
      (p.main_diff q hd hc) hn

theorem normalized (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1)
    (hc : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0)
    (hn : p.main q 0 ≠ 0) :
    ∀ᶠ z in 𝓝 0, ∀ τ, p.Scalar θ q z τ → p.eigen θ q z = p.scale n z * τ := by
  have hv := ((Complex.analyticAt_sinh.comp (((analyticAt_const
    (v := (2:ℂ))).mul p.hu).add p.hη)).mul
      ((Complex.analyticAt_sinh.comp p.hη).pow (2*(2*n)))).continuousAt
  filter_upwards [p.coord, (p.main_diff q hd hc).continuousAt.tendsto.eventually_ne hn,
    hv.tendsto.eventually_ne (p.den_ne n)] with z hz h₁ h₂
  intro τ hτ
  change normDen n (p.η z) (p.u z) ≠ 0 at h₂
  rw [eigen,div_eq_iff h₁,top,A,D,mul_assoc,mul_assoc (p.factor n z),
    ←mul_add,p.left_shift hz,p.right_shift hz,← hτ,factor,main]
  field_simp

def branch {D₀ P : ℂ[X]} (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1)
    (hc : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0)
    (h₀ : q 0 = D₀ * P.comp (X^2))
    (hn : p.main q 0 ≠ 0) (ht : p.total θ 0 = 0) :
    Baxter.Branch D₀ P (p.V 0) (p.T 0) (p.A θ 0) (deriv (p.total θ) 0)
      (deriv (p.eigen θ q) 0) where
  m := n+1
  q := q
  t := p.T
  v := p.V
  a := p.A θ
  d := p.D θ
  eig := p.eigen θ q
  degree := hd
  coeff := hc
  dt := p.dT
  dv := p.dV
  da := p.dA θ
  initial := h₀
  vzero := rfl
  tzero := rfl
  azero := rfl
  cancel := ht
  total := (p.dtotal θ).hasDerivAt
  rate := (p.eigen_diff θ q hd hc hn).hasDerivAt
  equation := by
    filter_upwards [(p.main_diff q hd hc).continuousAt.tendsto.eventually_ne hn] with z hz
    exact div_mul_cancel₀ (p.top θ q z) hz

end Path
end XXZ.Step60.Free.Physical
end
end
section
-- PhaseThreeFreePhysicalJoint

/-! Step 60, free point §4. Use an auxiliary spectral parameter to
select the group. At X=0 its eigenvalue only depends on D. Thus
the condition on the kernel is independent of P,R. At nonzero X
one only needs a common eigenvector of the original double rows and
the scalar Baxter identities. No smoothness of this eigenvector,
its eigenvalues or the group frames in X is required here. -/
noncomputable section
open Matrix Polynomial Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Physical
open Step33 Step37

variable {n : ℕ} {κ : Type} [Fintype κ]

namespace Path

def defect (p : Path) (θ : FcSite n) (D : ℂ[X]) : FcMat n :=
  p.transfer θ 0 - (p.total θ 0 * D.eval (-p.V 0) / D.eval (p.V 0)) • (1 : FcMat n)

theorem eigen_base (p : Path) (θ : FcSite n) {D P : ℂ[X]} {q : ℂ → ℂ[X]}
    (hq : q 0 = D * P.comp (X^2)) (hp : P.eval (p.V 0 ^ 2) ≠ 0) :
    p.eigen θ q 0 = p.total θ 0 * D.eval (-p.V 0) / D.eval (p.V 0) := by
  have h₁ : Baxter.leftShift p.T p.V 0 = -p.V 0 := by simp [Baxter.leftShift]
  have h₂ : Baxter.rightShift p.T p.V 0 = -p.V 0 := by
    rw [Baxter.rightShift,h₁];ring
  rw [eigen,main,top,h₁,h₂,hq,←add_mul,eval_mul,eval_mul,eval_comp,eval_comp,
    eval_pow,eval_pow,eval_X,eval_X,neg_sq,←mul_assoc,mul_div_mul_right _ _ hp,total]

def Acts (p : Path) (θ : FcSite n) (q : ℂ → ℂ[X]) (z : ℂ) (v : Word n → ℂ) : Prop :=
  ∃ τ : ℂ, Bethe.inhomogeneousSectorTransfer (2*n) n (p.η z) θ (p.u z) *ᵥ v = τ • v ∧
    p.Scalar θ q z τ

theorem acts_normalized (p : Path) (θ : FcSite n) (q : ℂ → ℂ[X])
    (hd : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1)
    (hc : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0)
    (hn : p.main q 0 ≠ 0) :
    ∀ᶠ z in 𝓝 0, ∀ v, p.Acts θ q z v → p.transfer θ z *ᵥ v = p.eigen θ q z • v := by
  filter_upwards [p.normalized θ q hd hc hn] with z hz
  rintro v ⟨τ,hτ,he⟩
  rw [transfer,smul_mulVec,hτ,hz τ he,smul_smul]

end Path

structure Group (J : Finset (Fin n)) (θ : FcSite n) (paths : Fin n → Path)
    (probe : Path) (D : ℂ[X]) (L : Matrix κ (Word n) ℂ) (R : Matrix (Word n) κ ℂ) :
    Prop where
  probe_ne : D.eval (probe.V 0) ≠ 0
  kernel : ∀ v, probe.defect θ D *ᵥ v = 0 → R *ᵥ (L *ᵥ v) = v
  nonzero : ∀ j ∈ J, D.eval ((paths j).V 0) ≠ 0
  opposite : ∀ j ∈ J, D.eval (-(paths j).V 0) ≠ 0
  scalar : ∀ j ∈ J, L * (paths j).transfer θ 0 = 0

structure State (J : Finset (Fin n)) (θ : FcSite n) (paths : Fin n → Path)
    (probe : Path) (D P : ℂ[X]) where
  q : ℂ → ℂ[X]
  degree : ∀ᶠ z in 𝓝 0, (q z).natDegree < n+1
  coeff : ∀ k, DifferentiableAt ℂ (fun z => (q z).coeff k) 0
  initial : q 0 = D * P.comp (X^2)
  probe_ne : P.eval (probe.V 0 ^ 2) ≠ 0
  nonzero : ∀ j ∈ J, P.eval ((paths j).V 0 ^ 2) ≠ 0
  physical : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∃ v : Word n → ℂ, v ≠ 0 ∧
    probe.Acts θ q z v ∧ ∀ j ∈ J, (paths j).Acts θ q z v

namespace State
variable {J : Finset (Fin n)} {θ : FcSite n} {paths : Fin n → Path}
  {probe : Path} {D P : ℂ[X]} {L : Matrix κ (Word n) ℂ} {R : Matrix (Word n) κ ℂ}
  (S : State J θ paths probe D P) (G : Group J θ paths probe D L R)

theorem main_ne {p : Path} (hd : D.eval (p.V 0) ≠ 0) (hp : P.eval (p.V 0 ^ 2) ≠ 0) :
    p.main S.q 0 ≠ 0 := by
  rw [Path.main,S.initial,eval_mul,eval_comp,eval_pow,eval_X]
  exact mul_ne_zero hd hp

include G in
theorem joint : (∀ j ∈ J, (paths j).eigen θ S.q 0 = 0) ∧ ∃ w : κ → ℂ, w ≠ 0 ∧ ∀ j ∈ J,
    (L * deriv ((paths j).transfer θ) 0 * R) *ᵥ w =
      deriv ((paths j).eigen θ S.q) 0 • w := by
  let K (z : ℂ) := probe.transfer θ z - probe.eigen θ S.q z • (1 : FcMat n)
  have hK : K 0 = probe.defect θ D := by
    unfold K
    rw [Path.defect,probe.eigen_base θ S.initial S.probe_ne]
  have hp := S.main_ne G.probe_ne S.probe_ne
  have hk : ContinuousAt K 0 := (probe.transfer_analytic θ).continuousAt.sub
    ((probe.eigen_diff θ S.q S.degree S.coeff hp).continuousAt.smul continuousAt_const)
  have hj (j) (h : j ∈ J) := S.main_ne (G.nonzero j h) (S.nonzero j h)
  refine Compression.joint J L R hk (by rw [hK];exact G.kernel)
    (fun j _ => ((paths j).transfer_analytic θ).differentiableAt.hasDerivAt)
    (fun j h => ((paths j).eigen_diff θ S.q S.degree S.coeff (hj j h)).hasDerivAt)
    G.scalar ?_
  filter_upwards [S.physical,
    (probe.acts_normalized θ S.q S.degree S.coeff hp).filter_mono nhdsWithin_le_nhds,
    (J.eventually_all.mpr fun j h =>
      (paths j).acts_normalized θ S.q S.degree S.coeff (hj j h)).filter_mono
        nhdsWithin_le_nhds] with z hz hp' hj'
  obtain ⟨v,hv,hp'',hj''⟩ := hz
  refine ⟨v,hv,?_,fun j h => hj' j h v (hj'' j h)⟩
  unfold K
  rw [sub_mulVec,smul_mulVec,one_mulVec,hp' v hp'',sub_self]

include S G in
theorem cancel (j : Fin n) (h : j ∈ J) : (paths j).total θ 0 = 0 := by
  have he := (S.joint G).1 j h
  rw [Path.eigen_base _ _ S.initial (S.nonzero j h)] at he
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right
    (G.nonzero j h))).resolve_right (G.opposite j h)

include G in
theorem branch (j : Fin n) (h : j ∈ J) :
    Nonempty (Baxter.Branch D P ((paths j).V 0) ((paths j).T 0) ((paths j).A θ 0)
      (deriv ((paths j).total θ) 0) (deriv ((paths j).eigen θ S.q) 0)) :=
  ⟨(paths j).branch θ S.q S.degree S.coeff S.initial (S.main_ne (G.nonzero j h)
    (S.nonzero j h)) (S.cancel G j h)⟩

end State
end XXZ.Step60.Free.Physical
end
end
section
-- PhaseThreeFreePathBase

/-! Step 60, free point §§3–4. The homogeneous path keeps p
constant. Reassemble the transfer matrix in the normalization of
Step 14 and differentiate each actual polynomial entry. The frame
at zero is the common real orthonormal frame of DirectFree. -/
noncomputable section
open Matrix Polynomial Filter Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed Direct

namespace Physical.Path
variable {n : ℕ}

def Fixed (p : Path) (r : ℂ) : Prop :=
  ∀ᶠ z in 𝓝 (0 : ℂ), sinh (p.u z) / sinh (p.u z+p.η z) = r

private theorem nested (P : ℚ[X][X]) (x r : ℂ) :
    tr_ev x r P = ((P.map (mapRingHom (algebraMap ℚ ℂ))).eval (C r)).eval x := by
  have hg : (evalRingHom x).comp (mapRingHom (algebraMap ℚ ℂ)) =
      eval₂RingHom (algebraMap ℚ ℂ) x := by
    apply RingHom.ext
    intro q
    exact eval_map _ _
  change _ = evalRingHom x ((P.map (mapRingHom (algebraMap ℚ ℂ))).eval (C r))
  rw [←eval₂_at_apply,eval₂_map,hg,coe_evalRingHom,eval_C,tr_ev_apply]

theorem actual_eval (n : ℕ) (x r : ℂ) :
    (actual n r).map (eval x) = (transferPoly n).map (tr_ev x r) := by
  apply Matrix.ext
  intro i j
  rw [actual,Matrix.map_apply,Matrix.map_apply,←transferOver_map (algebraMap ℚ ℂ),
    Matrix.map_apply,nested]
  rfl

-- Same change of variables as PhaseThreeImaginaryMem.complex_weight_identity.
theorem weight (η u : ℂ) (hd : sinh (u+η) ≠ 0) :
    (sinh η / sinh (u+η))^2 =
      1 - 2 * cosh η * (sinh u / sinh (u+η)) +
        (sinh u / sinh (u+η))^2 := by
  field_simp
  rw [sinh_add]
  linear_combination (sinh u)^2 * cosh_sq_sub_sinh_sq η -
    (sinh η)^2 * cosh_sq_sub_sinh_sq u

theorem homogeneous (n : ℕ) (η u : ℂ) (hn : sinh η ≠ 0) (hd : sinh (u+η) ≠ 0) :
    (sinh η / sinh (u+η))^(2*(2*n)) • Bethe.inhomogeneousSectorTransfer (2*n) n η 0 u =
      (actual n (sinh u / sinh (u+η))).map (eval (2*cosh η)) := by
  have ha : sinh η / sinh (u+η) * (sinh (u+η) / sinh η) = 1 := by field_simp
  have hb : sinh η / sinh (u+η) * (sinh u / sinh η) = sinh u / sinh (u+η) := by field_simp
  rw [actual_eval,tr_transferPoly_ev _ _ _ (weight η u hd),
    ←transfer_eq_inhomogeneous,←transfer_scale,ha,hb,mul_one]

variable {p : Path} {r : ℂ}

theorem Fixed.actual (h : p.Fixed r) (n : ℕ) :
    p.transfer (0 : FcSite n) =ᶠ[𝓝 0] fun z => (Free.actual n r).map (eval z) := by
  filter_upwards [h,p.coord,
    (Complex.analyticAt_sinh.comp p.hη).continuousAt.tendsto.eventually_ne p.nz,
    (Complex.analyticAt_sinh.comp (p.hu.add p.hη)).continuousAt.tendsto.eventually_ne p.nu]
    with z hz hc hn hd
  simpa only [hz,hc] using! homogeneous n (p.η z) (p.u z) hn hd

theorem Fixed.diff (h : p.Fixed r) (n : ℕ) :
    deriv (p.transfer (0 : FcSite n)) 0 = Free.diff (Free.actual n r) := by
  have ht := (p.transfer_analytic (0 : FcSite n)).differentiableAt.hasDerivAt.tendsto_slope
  apply Matrix.ext
  intro i j
  have he : Continuous (fun M : FcMat n => M i j) := by fun_prop
  have h₁ := (he.tendsto _).comp ht
  have h₂ := ((Free.actual n r i j).hasDerivAt (0:ℂ)).tendsto_slope
  apply tendsto_nhds_unique h₁
  refine h₂.congr' ?_
  filter_upwards [(h.actual n).filter_mono nhdsWithin_le_nhds] with z hz
  simp only [Function.comp_apply,slope_def_module,hz,(h.actual n).self_of_nhds]
  rfl

end Physical.Path

namespace FreeFrame
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p) (i : Word n)

def leftFrame : Matrix (F.Row i) (Word n) ℂ :=
  (toComplex F.U).transpose.submatrix (fun j => ((F.numberColumn i).symm j).val) id
def rightFrame : Matrix (Word n) (F.Row i) ℂ :=
  (toComplex F.U).submatrix id (fun j => ((F.numberColumn i).symm j).val)

theorem compress_frame (j : Fin n) :
    F.leftFrame i * diff (actual n (sample p j)) * F.rightFrame i =
      F.orderedCompression i j := by
  apply Matrix.ext
  intro a b
  simp only [leftFrame,rightFrame,orderedCompression,compression,submatrix_apply,
    Matrix.mul_apply,id_eq]

end FreeFrame
end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreePathConstants

/-! Step 60, free point §3. At fixed p derive all three constants
of (5) from the two physical numerators. For the vacuum derivative
only the coefficient of X=2 cosh η is needed. -/
noncomputable section
open Finset Filter Complex
open scoped Topology
namespace XXZ.Step60.Free.Physical.Path
open Step33 Step34 Step37 Fusion

theorem site_zero (n : ℕ) (u : ℂ) :
    sitePower (0 : FcSite n) u = sinh u ^ (2*(2*n)) := by
  simp [sitePower,FcWronskian.s,←pow_mul]

theorem sinh_id (u η : ℂ) :
    sinh (2*u+η) * sinh η = sinh (u+η)^2 - sinh u^2 := by
  have h := sinh_sub (u+η) η
  rw [add_sub_cancel_right] at h
  rw [show 2*u+η = (u+η)+u by ring,sinh_add (u+η)]
  linear_combination -sinh (u+η) * sinh_add u η + sinh u * h

variable {p : Path} {r : ℂ}

theorem factors (p : Path) {z : ℂ}
    (hz : 2*cosh (p.η z) = z) (hr : sinh (p.u z)/sinh (p.u z+p.η z) = r)
    (hn : sinh (p.η z) ≠ 0) (hd : sinh (p.u z+p.η z) ≠ 0) (hm : 1-r^2 ≠ 0) (n : ℕ) :
    p.A (0 : FcSite n) z = (2-z*r)/(1-r^2) ∧
    p.D (0 : FcSite n) z = ((z*r-2*r^2)/(1-r^2)) * (r^2)^(2*n) := by
  have hu := (div_eq_iff hd).mp hr
  have ha : cosh (p.u z) =
      (sinh (p.u z+p.η z)-sinh (p.u z)*cosh (p.η z))/sinh (p.η z) := by
    apply (eq_div_iff hn).mpr
    rw [sinh_add]
    ring
  have hb : cosh (p.u z+p.η z) =
      (sinh (p.u z+p.η z)*cosh (p.η z)-sinh (p.u z))/sinh (p.η z) := by
    apply (eq_div_iff hn).mpr
    have h := sinh_sub (p.u z+p.η z) (p.η z)
    rw [add_sub_cancel_right] at h
    linear_combination h
  have hc : sinh (2*p.u z+p.η z) =
      (1-r^2)*sinh (p.u z+p.η z)^2/sinh (p.η z) := by
    apply (eq_div_iff hn).mpr
    rw [sinh_id,hu]
    ring
  constructor
  · rw [A,factor,scale,Fusion.numeratorA,Fusion.normDen,site_zero,ha,hc,hu,
      div_pow,show 2-z*r = 2-(2*cosh (p.η z))*r by rw [hz]]
    field_simp
  · rw [D,factor,scale,Fusion.numeratorD,Fusion.normDen,site_zero,hb,hc,hu,
      div_pow,mul_pow,←pow_mul,show z*r-2*r^2 = 2*cosh (p.η z)*r-2*r^2 by rw [hz]]
    field_simp

theorem Fixed.values (h : p.Fixed r) (hm : 1-r^2 ≠ 0) (n : ℕ) :
    ∀ᶠ z in 𝓝 (0:ℂ), p.A (0 : FcSite n) z = (2-z*r)/(1-r^2) ∧
      p.D (0 : FcSite n) z = ((z*r-2*r^2)/(1-r^2)) * (r^2)^(2*n) := by
  filter_upwards [h,p.coord,
    (Complex.analyticAt_sinh.comp p.hη).continuousAt.tendsto.eventually_ne p.nz,
    (Complex.analyticAt_sinh.comp (p.hu.add p.hη)).continuousAt.tendsto.eventually_ne p.nu]
    with z hr hz hn hd
  exact p.factors hz hr hn hd hm n

theorem Fixed.A (h : p.Fixed r) (hm : 1-r^2 ≠ 0) (n : ℕ) :
    p.A (0 : FcSite n) 0 = fixedA r := by
  simpa only [fixedA,zero_mul,sub_zero] using (h.values hm n).self_of_nhds.1

theorem Fixed.vac (h : p.Fixed r) (hm : 1-r^2 ≠ 0) (n : ℕ) :
    deriv (p.total (0 : FcSite n)) 0 = fixedVac n r := by
  have hs : (∑ j ∈ range (2*n), (r^2)^j) * (r^2-1) = (r^2)^(2*n)-1 :=
    geom_sum_mul (r^2) (2*n)
  let c := (2-2*r^2*(r^2)^(2*n))/(1-r^2)
  have he : p.total (0 : FcSite n) =ᶠ[𝓝 0] fun z => c + z*fixedVac n r := by
    filter_upwards [h.values hm n] with z hz
    rw [total,hz.1,hz.2,fixedVac]
    unfold c
    field_simp
    linear_combination -z*r*hs
  have hd := ((hasDerivAt_id' (0:ℂ)).mul_const (fixedVac n r)).const_add c
  simpa only [one_mul] using (hd.congr_of_eventuallyEq he).deriv

theorem Fixed.arguments (h : p.Fixed r) (hn : 1+r^2 ≠ 0) :
    p.T 0 = fixedT r ∧ p.V 0 = -2*r/(1+r^2) := by
  have he : cosh (p.η 0) = 0 := (mul_eq_zero.mp p.coord.self_of_nhds).resolve_left
    (by norm_num)
  have hc : sinh (p.η 0)^2 = -1 := by rw [sinh_sq,he];ring
  have hb : sinh (p.u 0+p.η 0) = cosh (p.u 0) * sinh (p.η 0) := by
    rw [sinh_add,he,mul_zero,zero_add]
  have hs : sinh (p.u 0+p.η 0)^2 = -cosh (p.u 0)^2 := by rw [hb,mul_pow,hc];ring
  have hu := (div_eq_iff p.nu).mp h.self_of_nhds
  have h₁ : (1+r^2)*sinh (p.u 0+p.η 0)^2 = -1 := by
    have ht := cosh_sq_sub_sinh_sq (p.u 0)
    rw [hu] at ht
    linear_combination hs - ht
  have h₂ : p.T 0 = -(1-r^2)*sinh (p.u 0+p.η 0)^2 := by
    rw [T,cosh_two_mul,hu]
    linear_combination hs
  have h₃ : p.V 0 = 2*r*sinh (p.u 0+p.η 0)^2 := by
    rw [V,cosh_add,he,mul_zero,zero_add,sinh_two_mul,hu,hb]
    ring
  constructor
  · rw [fixedT,eq_div_iff hn,h₂]
    linear_combination -(1-r^2)*h₁
  · rw [eq_div_iff hn,h₃]
    linear_combination 2*r*h₁

end XXZ.Step60.Free.Physical.Path
end
end
section
-- PhaseThreeFreePhysicalSites

/-! Step 60, free point §§2–5. Input in terms of actual double rows.

The site variables need not be differentiable functions of the low
coefficients of f. The smoothness hypothesis concerns the numbered
nodes, two scalar functions from the Baxter identity and the
compressed derivative in X. In particular it allows a permutation
of the sites when choosing lifts of the site polynomial.

The kernel condition on the reference transfer and the scalar
action at the free nodes concern X=0 at general sites. For small
nonzero X the input is the ordinary joint eigenproblem with a
single q, before compression. The limit, compression, formula (5),
matrix recovery, separation at homogeneous sites, and the arithmetic
of the test products then follow. -/
noncomputable section
open Polynomial Matrix Filter Lagrange
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open XXZ.Step60.Free.ODE Recovery
open Step33 Step34 Step37

variable {n : ℕ} {p : Pairing n}

namespace FreeFrame

structure PhysicalSites (F : FreeFrame p) (i : Word n) where
  θ : F.Params i → FcSite n
  paths : F.Params i → Fin (2*n) → Physical.Path
  probe : F.Params i → Physical.Path
  L : F.Params i → Matrix (F.Row i) (Word n) ℂ
  R : F.Params i → Matrix (Word n) (F.Row i) ℂ
  centre : θ (F.base i) = 0
  fixed : ∀ k, (paths (F.base i) k).Fixed (point p k)
  left : L (F.base i) = F.leftFrame i
  right : R (F.base i) = F.rightFrame i
  smooth : ∀ᶠ u in 𝓝 (F.base i),
    (∀ k, DifferentiableAt ℂ (fun c => (paths c k).V 0) u) ∧
    ∀ j ∈ F.freeSet i,
      DifferentiableAt ℂ (fun c => (paths c (mode p j)).T 0) u ∧
      DifferentiableAt ℂ (fun c => (paths c (mode p j)).A (θ c) 0) u ∧
      DifferentiableAt ℂ (fun c => deriv ((paths c (mode p j)).total (θ c)) 0) u ∧
      DifferentiableAt ℂ (fun c =>
        L c * deriv ((paths c (mode p j)).transfer (θ c)) 0 * R c) u

namespace PhysicalSites
variable {F : FreeFrame p} {i : Word n} (S : F.PhysicalSites i)

def path (u : F.Params i) (j : Fin n) := S.paths u (mode p j)
def y (u : F.Params i) (a : Fin (2*n)) := (S.paths u a).V 0
def x (u : F.Params i) (j : Fin n) := (S.path u j).V 0 ^ 2
def D (u : F.Params i) := nodal (F.singleSet i) (S.y u)
def f (u : F.Params i) := nodal (F.freeSet i) (S.x u)

def variation : F.Variation i where
  y := S.y
  t := fun u j => (S.path u j).T 0
  a := fun u j => (S.path u j).A (S.θ u) 0
  s := fun u j => deriv ((S.path u j).total (S.θ u)) 0
  A := fun u j => S.L u * deriv ((S.path u j).transfer (S.θ u)) 0 * S.R u
  y₀ := by
    funext k
    rw [y,(point_spec p k).fixed_w]
    exact ((S.fixed k).arguments (point_spec p k).numerator_ne).2
  t₀ := fun j _ => ((S.fixed _).arguments (point_spec p (mode p j)).numerator_ne).1
  a₀ := by
    intro j _
    rw [S.centre]
    exact (S.fixed _).A (sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm) n
  s₀ := by
    intro j _
    rw [S.centre]
    exact (S.fixed _).vac (sub_ne_zero.mpr (point_spec p (mode p j)).sq_ne.symm) n
  A₀ := by
    intro j _
    rw [S.centre,S.left,S.right,path,(S.fixed _).diff]
    exact F.compress_frame i j
  smooth := S.smooth

def Good (u : F.Params i) : Prop :=
  low (F.doublesCount i) (S.f u) = u ∧
  Physical.Group (F.freeSet i) (S.θ u) (S.path u) (S.probe u) (S.D u) (S.L u) (S.R u) ∧
  ∀ P R, ODE.Pair (S.f u) P R →
    Nonempty (Physical.State (F.freeSet i) (S.θ u) (S.path u) (S.probe u) (S.D u) P)

theorem variation_good {u : F.Params i} (h : S.Good u) : S.variation.Good u := by
  refine ⟨h.1,?_⟩
  intro P R hp
  obtain ⟨B⟩ := h.2.2 P R hp
  obtain ⟨v,hv,he⟩ := (B.joint h.2.1).2
  exact ⟨fun j => deriv ((S.path u j).eigen (S.θ u) B.q) 0,v,hv,
    fun j hj => ⟨he j hj,B.nonzero j hj,B.branch h.2.1 j hj⟩⟩

end PhysicalSites
end FreeFrame

def PhysicalAt (n : ℕ) : Prop :=
  ∃ (p : Pairing n) (F : FreeFrame p), ∀ i, ∃ S : F.PhysicalSites i,
    closure {u | S.Good u} ∈ 𝓝 (F.base i)

theorem PhysicalAt.variations (h : PhysicalAt n) : VariationsAt n := by
  obtain ⟨p,F,h⟩ := h
  refine ⟨p,F,fun i => ?_⟩
  obtain ⟨S,hS⟩ := h i
  exact ⟨S.variation,Filter.mem_of_superset hS (closure_mono fun _ => S.variation_good)⟩

theorem physical_testProducts (h : ∀ᶠ n in atTop, PhysicalAt n) : TestProducts :=
  variations_testProducts (h.mono fun _ hn => hn.variations)

open Arithmetic Step22 in
theorem physical_log (h : ∀ᶠ n in atTop, PhysicalAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  variations_log (h.mono fun _ hn => hn.variations)

open Arithmetic Step22 in
theorem physical_limits (h : ∀ᶠ n in atTop, PhysicalAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  variations_limits (h.mono fun _ hn => hn.variations) hl

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreePathExistence

/-! Step 60, free point §§1–3. Existence of the analytic paths
used at the homogeneous sites. Choose the common branch of
2 cosh η = X near exp η = i. For fixed r the equation
sinh u = r sinh(u+η) has a simple solution there. The exclusions
r² ≠ 1 and 1+r² ≠ 0 hold at all the spectral points. -/
noncomputable section
open Complex Filter
open scoped Topology
namespace XXZ.Step60.Free.Physical.Path

theorem eta_exists : ∃ η : ℂ → ℂ, AnalyticAt ℂ η 0 ∧ cosh (η 0) = 0 ∧ sinh (η 0) = I ∧
    ∀ᶠ z in 𝓝 (0 : ℂ), 2*cosh (η z) = z := by
  let a := log I
  have hc : cosh a = 0 := by simp [a,cosh,exp_neg,exp_log I_ne_zero]
  have hs : sinh a = I := by
    rw [sinh,exp_neg,show exp a = I from exp_log I_ne_zero,inv_I]
    ring
  let g (w : ℂ × ℂ) := 2*cosh w.2-w.1
  have hg : AnalyticAt ℂ g (0,a) :=
    (analyticAt_const.mul (analyticAt_cosh.comp analyticAt_snd)).sub analyticAt_fst
  have hd : HasDerivAt (fun z : ℂ => g (0,z)) (2*I) a := by
    simpa [g,hs] using! (((hasDerivAt_cosh a).const_mul 2).sub_const 0)
  have he : fderiv ℂ g (0,a) (0,1) = 2*I :=
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) a
      ((hasDerivAt_const a (0:ℂ)).prodMk (hasDerivAt_id a))).unique hd
  obtain ⟨η,hη,h₀,h,_⟩ := exists_analytic_implicit_simple_root hg (by simp [g,hc])
    (he ▸ mul_ne_zero (by norm_num) I_ne_zero)
  exact ⟨η,hη,by rw [h₀,hc],by rw [h₀,hs],h.mono fun _ hh => sub_eq_zero.mp hh⟩

private theorem initial_root {r a : ℂ} (hn : 1+r^2 ≠ 0)
    (hc : cosh a = 0) (hs : sinh a = I) :
    ∃ u : ℂ, sinh u = r*sinh (u+a) := by
  have hm : (1-I*r)*(1+I*r) ≠ 0 := by
    rw [show (1-I*r)*(1+I*r) = 1+r^2 by linear_combination -r^2*I_sq]
    exact hn
  have h₁ := left_ne_zero_of_mul hm
  have h₂ := right_ne_zero_of_mul hm
  let u := log ((1+I*r)/(1-I*r))/2
  have he : exp u ^ 2 * (1-I*r) = 1+I*r := by
    rw [sq,←exp_add,show u+u = log ((1+I*r)/(1-I*r)) by unfold u;ring,
      exp_log (div_ne_zero h₂ h₁),div_mul_cancel₀ _ h₁]
  have h₃ : 2*exp u*sinh u = exp u^2-1 := by
    rw [sinh,exp_neg]
    field_simp
  have h₄ : 2*exp u*cosh u = exp u^2+1 := by
    rw [cosh,exp_neg]
    field_simp
  refine ⟨u,?_⟩
  rw [sinh_add,hc,hs,mul_zero,zero_add]
  apply mul_left_cancel₀ (mul_ne_zero (show (2:ℂ) ≠ 0 by norm_num) (exp_ne_zero u))
  linear_combination h₃-r*I*h₄+he

theorem of_eta {η : ℂ → ℂ} (hη : AnalyticAt ℂ η 0) (hc : cosh (η 0) = 0)
    (hs : sinh (η 0) = I) (hcoord : ∀ᶠ z in 𝓝 (0:ℂ), 2*cosh (η z) = z)
    {r : ℂ} (hn : 1+r^2 ≠ 0) (hm : r^2 ≠ 1) :
    ∃ p : Path, p.η = η ∧ p.Fixed r := by
  obtain ⟨b,hb⟩ := initial_root hn hc hs
  have hn' : sinh (η 0) ≠ 0 := hs.symm ▸ I_ne_zero
  have hh := sinh_sub (b+η 0) b
  rw [add_sub_cancel_left,hb] at hh
  have hd : (cosh b-r*cosh (b+η 0))*sinh (b+η 0) ≠ 0 := by
    rw [show (cosh b-r*cosh (b+η 0))*sinh (b+η 0) = sinh (η 0) by linear_combination -hh]
    exact hn'
  have hb' := right_ne_zero_of_mul hd
  have hden : sinh (2*b+η 0) ≠ 0 := by
    intro h
    apply mul_ne_zero (sub_ne_zero.mpr hm.symm) (pow_ne_zero 2 hb')
    have hx := sinh_id b (η 0)
    rw [hb,h] at hx
    linear_combination -hx
  let g (w : ℂ × ℂ) := sinh w.2-r*sinh (w.2+η w.1)
  have hη' : AnalyticAt ℂ (fun w : ℂ × ℂ => η w.1) (0,b) :=
    AnalyticAt.fun_comp_of_eq (g := η) (f := Prod.fst) hη analyticAt_fst rfl
  have hg : AnalyticAt ℂ g (0,b) :=
    (analyticAt_sinh.comp analyticAt_snd).sub (analyticAt_const.mul
      (analyticAt_sinh.comp (analyticAt_snd.add hη')))
  have hv : HasDerivAt (fun z : ℂ => g (0,z)) (cosh b-r*cosh (b+η 0)) b := by
    simpa [g] using! ((hasDerivAt_sinh b).sub
      ((((hasDerivAt_id b).add_const (η 0)).csinh).const_mul r))
  have he : fderiv ℂ g (0,b) (0,1) = cosh b-r*cosh (b+η 0) :=
    (hg.differentiableAt.hasFDerivAt.comp_hasDerivAt (f:=fun z : ℂ => ((0:ℂ),z)) b
      ((hasDerivAt_const b (0:ℂ)).prodMk (hasDerivAt_id b))).unique hv
  obtain ⟨u,hu,hu₀,h,_⟩ := exists_analytic_implicit_simple_root hg (sub_eq_zero.mpr hb)
    (he ▸ left_ne_zero_of_mul hd)
  have hn₀ : sinh (u 0+η 0) ≠ 0 := by rw [hu₀];exact hb'
  refine ⟨⟨η,u,hcoord,hη,hu,hn',hn₀,by rw [hu₀];exact hden⟩,rfl,?_⟩
  filter_upwards [h,(analyticAt_sinh.comp (hu.add hη)).continuousAt.tendsto.eventually_ne hn₀]
    with z hz hz'
  exact (div_eq_iff hz').mpr (sub_eq_zero.mp hz)

theorem common_exists : ∃ η : ℂ → ℂ, ∀ r : ℂ, 1+r^2 ≠ 0 → r^2 ≠ 1 →
    ∃ p : Path, p.η = η ∧ p.Fixed r := by
  obtain ⟨η,hη,hc,hs,h⟩ := eta_exists
  exact ⟨η,fun _ hn hm => of_eta hη hc hs h hn hm⟩

end XXZ.Step60.Free.Physical.Path
end
end
