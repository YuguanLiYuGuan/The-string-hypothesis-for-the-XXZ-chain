import XXZ.PhaseThreeFreeIntertwine
section
-- PhaseThreeFreeRankAlg

/-! A concrete analytic choice of frames in step60_free §4. The
auxiliary transfer minus its proposed scalar is K. When the kernel
has the prescribed dimension, the inverse of K + R₀ L₀ supplies a
right frame R and a left frame W. The only further normalization
is L := (W R)⁻¹ W. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Cycle
variable {ι κ σ : Type} [Fintype ι] [Fintype κ] [Fintype σ]

theorem analytic_mul {B : ℂ → Matrix ι κ ℂ} {A : ℂ → Matrix κ σ ℂ}
    (hB : AnalyticAt ℂ B 0) (hA : AnalyticAt ℂ A 0) :
    AnalyticAt ℂ (fun t => B t * A t) 0 := by
  classical
  have h (i : ι) (j : σ) : AnalyticAt ℂ (fun t => (B t * A t) i j) 0 := by
    simp only [Matrix.mul_apply]
    refine Finset.univ.analyticAt_fun_sum fun k _ => AnalyticAt.mul
      (((Matrix.entryLinearMap ℂ ℂ i k).toContinuousLinearMap.analyticAt _).comp hB)
      (((Matrix.entryLinearMap ℂ ℂ k j).toContinuousLinearMap.analyticAt _).comp hA)
  have hf : (fun t => B t * A t) =
      ∑ i, ∑ j, fun t => (B t * A t) i j • Matrix.single i j (1 : ℂ) := by
    funext t
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun j _ =>
    (h i j).smul analyticAt_const

variable [DecidableEq ι] [DecidableEq κ]

theorem analytic_inverse {A : ℂ → Matrix ι ι ℂ} (h : AnalyticAt ℂ A 0)
    (hu : IsUnit (A 0).det) : AnalyticAt ℂ (fun t => (A t)⁻¹) 0 := by
  have h₀ := (Matrix.isUnit_iff_isUnit_det _).mpr hu
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact (analyticAt_inverse (𝕜:=ℂ) h₀.unit).comp_of_eq (f:=A) h rfl

theorem unit_near {A : ℂ → Matrix ι ι ℂ} (h : AnalyticAt ℂ A 0)
    (hu : IsUnit (A 0).det) : ∀ᶠ t in 𝓝 (0:ℂ), IsUnit (A t).det := by
  have he := (continuous_id.matrix_det :
    Continuous (Matrix.det : Matrix ι ι ℂ → ℂ)).continuousAt.comp h.continuousAt
  exact (he.tendsto.eventually_ne (isUnit_iff_ne_zero.mp hu)).mono
    fun _ h => isUnit_iff_ne_zero.mpr h

namespace Project
variable (L₀ : Matrix κ ι ℂ) (R₀ : Matrix ι κ ℂ) (K : Matrix ι ι ℂ)

def shift := K + R₀ * L₀
def right := (shift L₀ R₀ K)⁻¹ * R₀
def raw := L₀ * (shift L₀ R₀ K)⁻¹
def norm := raw L₀ R₀ K * right L₀ R₀ K
def left := (norm L₀ R₀ K)⁻¹ * raw L₀ R₀ K

omit [DecidableEq κ] in
theorem right_init (hu : IsUnit (shift L₀ R₀ K).det)
    (hr : shift L₀ R₀ K * R₀ = R₀) : right L₀ R₀ K = R₀ := by
  have h := Matrix.nonsing_inv_mul_cancel_left _ R₀ hu
  rw [hr] at h
  exact h

omit [DecidableEq κ] in
theorem raw_init (hu : IsUnit (shift L₀ R₀ K).det)
    (hl : L₀ * shift L₀ R₀ K = L₀) : raw L₀ R₀ K = L₀ := by
  have h := Matrix.mul_nonsing_inv_cancel_right _ L₀ hu
  rw [hl] at h
  exact h

theorem norm_init (hu : IsUnit (shift L₀ R₀ K).det)
    (hl : L₀ * shift L₀ R₀ K = L₀) (hr : shift L₀ R₀ K * R₀ = R₀) (hn : L₀*R₀ = 1) :
    norm L₀ R₀ K = 1 := by
  rw [norm,right_init _ _ _ hu hr,raw_init _ _ _ hu hl,hn]

theorem left_init (hu : IsUnit (shift L₀ R₀ K).det)
    (hl : L₀ * shift L₀ R₀ K = L₀) (hr : shift L₀ R₀ K * R₀ = R₀) (hn : L₀*R₀ = 1) :
    left L₀ R₀ K = L₀ := by
  rw [left,norm_init _ _ _ hu hl hr hn,raw_init _ _ _ hu hl,inv_one,Matrix.one_mul]

theorem pair (hu : IsUnit (shift L₀ R₀ K).det)
    (hv : IsUnit (norm L₀ R₀ K).det) (hn : L₀*R₀ = 1) (hk : K * right L₀ R₀ K = 0) :
    left L₀ R₀ K * K = 0 ∧ left L₀ R₀ K * right L₀ R₀ K = 1 := by
  have hr : shift L₀ R₀ K * right L₀ R₀ K = R₀ := Matrix.mul_nonsing_inv_cancel_left _ _ hu
  rw [shift,Matrix.add_mul,hk,zero_add,Matrix.mul_assoc] at hr
  have ht := congrArg (fun B => L₀ * B) hr
  rw [← Matrix.mul_assoc,hn,Matrix.one_mul] at ht
  have hx : raw L₀ R₀ K * R₀ = 1 := by
    rw [raw,Matrix.mul_assoc]
    exact ht
  have hw : raw L₀ R₀ K * shift L₀ R₀ K = L₀ := by
    rw [raw,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,Matrix.mul_one]
  rw [shift,Matrix.mul_add,← Matrix.mul_assoc _ R₀,hx,Matrix.one_mul,
    add_eq_right] at hw
  constructor
  · rw [left,Matrix.mul_assoc,hw,Matrix.mul_zero]
  rw [left,Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ hv

end Project
end XXZ.Step60.Free.Cycle
end
end
section
-- PhaseThreeFreeRankStart

/-! Verify the normalization and analyticity of the candidate
frames from the actual homogeneous Slater columns and auxiliary
transfer. Only X=0 is used. -/
noncomputable section
open Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame
open Step33 Step34 Step37 Physical Fusion
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p)

theorem base_pair (i : Word n) : F.leftFrame i * F.rightFrame i = 1 := by
  have he : F.leftFrame i * F.rightFrame i =
      (1 : FcMat n).submatrix (F.rowLabel i) (F.rowLabel i) := by
    rw [←orthog_complex F.orth]
    rfl
  rw [he]
  have hi : Function.Injective (F.rowLabel i) := fun _ _ h =>
    (F.numberColumn i).symm.injective (Subtype.ext h)
  ext x y
  simp [Matrix.one_apply,hi.eq_iff]

theorem shifted_left (i : Word n) (q : Probe p) :
    F.leftFrame i * F.shifted i q.path 0 (F.leftFrame i) = F.leftFrame i := by
  have hd : F.shifted i q.path 0 (F.leftFrame i) * toComplex F.U =
      toComplex F.U * diagonal (F.gap i q) := by
    ext s j
    rw [mul_diagonal,F.shifted_col]
  have hm : F.leftFrame i * toComplex F.U =
      (1 : FcMat n).submatrix (F.rowLabel i) id := by
    rw [←orthog_complex F.orth]
    rfl
  have he : F.leftFrame i * F.shifted i q.path 0 (F.leftFrame i) * toComplex F.U =
      F.leftFrame i * toComplex F.U := by
    rw [Matrix.mul_assoc,hd,← Matrix.mul_assoc,hm]
    ext x j
    rw [mul_diagonal,submatrix_apply,Matrix.one_apply]
    by_cases h : F.rowLabel i x = j
    · subst j
      rw [gap,ite_eq_left (F.row_mem i x),mul_one]
    simp [h]
  have e := congrArg (fun A : Matrix (F.Row i) (Word n) ℂ => A * (toComplex F.U).transpose) he
  simp only [Matrix.mul_assoc,mul_eq_one_comm.mp (orthog_complex F.orth),Matrix.mul_one] at e
  exact e

namespace Motion.Arc
variable {F} {i : Word n} {q : Probe p} {M : F.Motion i q}
  {a : F.Params i} {hn : 0 < n} {ζ : ℂ} (H : M.Arc a hn ζ)

theorem analytic_K : AnalyticAt ℂ H.K 0 := by
  have hs (v : ℂ) : AnalyticAt ℂ (fun t => sitePower (H.θ t) v) 0 :=
    (sitePower_analytic H.analytic (v:=fun _ => v) analyticAt_const).comp
      (f:=fun t : ℂ => (t,(0:ℂ))) (analyticAt_id.prod analyticAt_const)
  have ht : AnalyticAt ℂ (fun t => q.path.total (H.θ t) 0) 0 :=
    (analyticAt_const.mul (analyticAt_const.mul (hs _))).add
      (analyticAt_const.mul (analyticAt_const.mul (hs _)))
  have hp : AnalyticAt ℂ (fun t => q.path.transfer (H.θ t) 0) 0 :=
    (analyticAt_const (v:=q.path.scale n 0)).smul (Physical.transfer_analyticAt n
      (η:=fun _ => q.path.η 0) analyticAt_const q.path.nz H.analytic
      (u:=fun _ => q.path.u 0) analyticAt_const)
  exact hp.sub (((ht.mul analyticAt_const).div_const).smul analyticAt_const)

theorem commute (t : ℂ) (j : Fin n) : H.T t j * H.K t = H.K t * H.T t j := by
  have he := Bethe.inhomogeneousSectorTransfer_commute (2*n) n (q.path.η 0)
    q.path.nz (H.θ t) ((M.path (along a t) j).u 0) (q.path.u 0)
  simp only [K,T,Physical.Path.defect,Physical.Path.transfer,path,M.η,
    Matrix.mul_sub,Matrix.sub_mul,smul_mul_assoc,mul_smul_comm,Matrix.mul_one,Matrix.one_mul]
  unfold path at he
  rw [he.eq]

end Motion.Arc
end XXZ.Step60.Free.FreeFrame
end
end
section
-- PhaseThreeFreeRankLarge

/-! A rank lower bound for the common kernel suffices. The upper
bound follows from invertibility of K + R₀L₀, hence the candidate
right frame spans the full kernel. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.Cycle.Project
variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι]
    {K : Matrix ι ι ℂ} {L₀ : Matrix κ ι ℂ} {R₀ : Matrix ι κ ℂ}

theorem image {W : Submodule ℂ (ι → ℂ)}
    (hu : IsUnit (shift L₀ R₀ K).det)
    (hd : Fintype.card κ ≤ Module.finrank ℂ W)
    (hk : ∀ x ∈ W, K *ᵥ x = 0) : ∀ x, right L₀ R₀ K *ᵥ x ∈ W := by
  let f := L₀.mulVecLin.comp W.subtype
  have hm (x : W) : shift L₀ R₀ K *ᵥ x.val = R₀ *ᵥ f x := by
    rw [shift,Matrix.add_mulVec,hk x.val x.property,zero_add,←Matrix.mulVec_mulVec]
    rfl
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    apply Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    rw [hm,hm,he]
  have he : Module.finrank ℂ W = Module.finrank ℂ (κ → ℂ) :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
      (by simpa only [Module.finrank_fintype_fun_eq_card] using hd)
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  intro x
  obtain ⟨v,rfl⟩ := hs x
  rw [right,←Matrix.mulVec_mulVec,←hm,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec]
  exact v.property

theorem kill {W : Submodule ℂ (ι → ℂ)}
    (hu : IsUnit (shift L₀ R₀ K).det)
    (hd : Fintype.card κ ≤ Module.finrank ℂ W)
    (hk : ∀ x ∈ W, K *ᵥ x = 0)
    {T : Matrix ι ι ℂ} (ht : ∀ x ∈ W, T *ᵥ x = 0) :
    T * right L₀ R₀ K = 0 := by
  classical
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←Matrix.mulVec_mulVec,ht _ (image hu hd hk _),Matrix.zero_mulVec]

variable [DecidableEq κ]
theorem kill_left {T : Matrix ι ι ℂ} {R : Matrix ι κ ℂ} {L : Matrix κ ι ℂ}
    (h : Eigen K L R) (ht : T * R = 0) (hc : T * K = K * T) : L * T = 0 := by
  have hh : L * T * K = 0 := by
    rw [Matrix.mul_assoc,hc,←Matrix.mul_assoc,h.left,Matrix.zero_mul]
  have he := h.unique_left hh
  rw [Matrix.mul_assoc L T, ht, Matrix.mul_zero, Matrix.zero_mul] at he
  exact he.symm

end XXZ.Step60.Free.Cycle.Project
end
end
section
-- PhaseThreeFreeRankConstruct

/-! The rank condition is needed only at points accumulating at
the origin. Analyticity of the ordered curves extends the two matrix
identities to a neighbourhood, including the centre. -/
noncomputable section
open Matrix Filter Complex
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame.Motion.Arc
open Step33 Step34 Step37 Physical XXZ.Step60.Free.Cycle
variable {n : ℕ} {p : Pairing n} {F : FreeFrame p} {i : Word n} {q : Probe p}
  {M : F.Motion i q} {a : F.Params i} {hn : 0 < n} {ζ : ℂ}
  (H : M.Arc a hn ζ)

theorem analytic_T (j : Fin n) : AnalyticAt ℂ (fun t => H.T t j) 0 := by
  let v := fun t => M.path (along a t) j
  have ha : AnalyticAt ℂ (fun t : ℂ => (t,(0:ℂ))) 0 := analyticAt_id.prod analyticAt_const
  obtain ⟨hη,hu⟩ := pair_analytic (M:=M) (a:=a) hn j
  have he : AnalyticAt ℂ (fun t => (v t).η 0) 0 :=
    hη.comp (f:=fun t : ℂ => (t,(0:ℂ))) ha
  have hv : AnalyticAt ℂ (fun t => (v t).u 0) 0 :=
    hu.comp (f:=fun t : ℂ => (t,(0:ℂ))) ha
  have hs : AnalyticAt ℂ (fun t => (v t).scale n 0) 0 :=
    ((analyticAt_sinh.comp he).div (analyticAt_sinh.comp (hv.add he)) (v 0).nu).pow _
  exact hs.smul (Physical.transfer_analyticAt n he (v 0).nz H.analytic hv)

def Large (t : ℂ) : Prop :=
  ∃ W : Submodule ℂ (Word n → ℂ), Fintype.card (F.Row i) ≤ Module.finrank ℂ W ∧
    (∀ v ∈ W, H.K t *ᵥ v = 0) ∧ ∀ j ∈ F.freeSet i, ∀ v ∈ W, H.T t j *ᵥ v = 0

set_option maxHeartbeats 900000 in
theorem bases (h : ∃ᶠ t in 𝓝[≠] (0:ℂ), H.Large t) : Nonempty H.Bases := by
  let l := F.leftFrame i
  let r := F.rightFrame i
  let A := fun t => Project.shift l r (H.K t)
  let R := fun t => Project.right l r (H.K t)
  let W := fun t => Project.raw l r (H.K t)
  let Z := fun t => Project.norm l r (H.K t)
  let L := fun t => Project.left l r (H.K t)
  have hK : H.K 0 = q.path.defect 0 (F.singlePoly i) := by rw [K,H.zero]
  have hu : IsUnit (A 0).det := by
    unfold A
    rw [hK]
    exact F.shifted_unit i q
  have hL : l * A 0 = l := by
    unfold A
    rw [hK]
    exact F.shifted_left i q
  have hR : A 0 * r = r := by
    unfold A
    rw [hK]
    exact F.shifted_right i q
  have hlr : l * r = 1 := F.base_pair i
  have h₁ : L 0 = l := Project.left_init _ _ _ hu hL hR hlr
  have h₂ : R 0 = r := Project.right_init _ _ _ hu hR
  have h₃ : Z 0 = 1 := Project.norm_init _ _ _ hu hL hR hlr
  have ha : AnalyticAt ℂ A 0 := H.analytic_K.add analyticAt_const
  have hi := Cycle.analytic_inverse ha hu
  have hr : AnalyticAt ℂ R 0 := Cycle.analytic_mul hi analyticAt_const
  have hw : AnalyticAt ℂ W 0 := Cycle.analytic_mul analyticAt_const hi
  have hz : AnalyticAt ℂ Z 0 := Cycle.analytic_mul hw hr
  have hzu : IsUnit (Z 0).det := by rw [h₃,det_one];exact isUnit_one
  have hl : AnalyticAt ℂ L 0 := Cycle.analytic_mul (Cycle.analytic_inverse hz hzu) hw
  have h' := h.and_eventually ((Cycle.unit_near ha hu).filter_mono nhdsWithin_le_nhds)
  have hk : ∀ᶠ t in 𝓝 (0:ℂ), H.K t * R t = 0 := by
    apply (Cycle.analytic_mul H.analytic_K hr).frequently_zero_iff_eventually_zero.mp
    refine h'.mono ?_
    rintro t ⟨⟨V,hd,hv,_⟩,hu'⟩
    exact Project.kill hu' hd hv hv
  have ht (j) (hj : j ∈ F.freeSet i) : ∀ᶠ t in 𝓝 (0:ℂ), H.T t j * R t = 0 := by
    apply (Cycle.analytic_mul (H.analytic_T j) hr).frequently_zero_iff_eventually_zero.mp
    refine h'.mono ?_
    rintro t ⟨⟨V,hd,hv,ht⟩,hu'⟩
    exact Project.kill hu' hd hv (ht j hj)
  have hp : ∀ᶠ t in 𝓝 (0:ℂ), L t * H.K t = 0 ∧ H.K t * R t = 0 ∧ L t * R t = 1 := by
    filter_upwards [Cycle.unit_near ha hu,Cycle.unit_near hz hzu,hk] with t hu' hv he
    obtain ⟨h₄,h₅⟩ := Project.pair l r (H.K t) hu' hv hlr he
    exact ⟨h₄,he,h₅⟩
  refine ⟨⟨L,R,hl,hr,h₁,h₂,hp,?_⟩⟩
  have hreg : IsUnit (H.K 0 + R 0 * L 0).det := by rw [h₁,h₂];exact hu
  filter_upwards [hp,Cycle.unit_near (H.analytic_K.add (Cycle.analytic_mul hr hl)) hreg,
    (F.freeSet i).eventually_all.mpr ht] with t h₀ hu' he j hj
  have hE : Cycle.Eigen (H.K t) (L t) (R t) := ⟨hu',h₀.1,h₀.2.1,h₀.2.2⟩
  exact ⟨Project.kill_left hE (he j hj) (H.commute t j),he j hj⟩

end XXZ.Step60.Free.FreeFrame.Motion.Arc
end
end
section
-- PhaseThreeFreeRankFinal

/-! Step 60, free point §4. It now suffices to verify the lower
bound on the dimension of the common kernel at X=0. This assertion
does not involve differentiating the transfer or choosing a frame. -/
noncomputable section
open Matrix Filter
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37

def RankAt (n : ℕ) : Prop :=
  ∃ (Y : MovingFamily n) (hn : 0 < n), ∀ i, 0 < Y.F.doublesCount i →
    ∀ a : Y.F.Params i, FreeFrame.Motion.Arc.OnCurve Y.F i Y.q a →
      ∃ (ζ : ℂ) (_ : IsPrimitiveRoot ζ (2*(2*n))) (H : (Y.M i).Arc a hn ζ),
        ∃ᶠ t in 𝓝[≠] (0:ℂ), H.Large t

theorem RankAt.kernels {n : ℕ} (h : RankAt n) : KernelsAt n := by
  obtain ⟨Y,hn,h⟩ := h
  refine ⟨Y,hn,fun i hi a ha => ?_⟩
  obtain ⟨ζ,hζ,H,hH⟩ := h i hi a ha
  exact ⟨ζ,hζ,H,H.bases hH⟩

theorem rank_testProducts (h : ∀ᶠ n in atTop, RankAt n) : TestProducts :=
  arcs_testProducts (h.mono fun _ hn => hn.kernels.arcs)

open Arithmetic Step22 in
theorem rank_log (h : ∀ᶠ n in atTop, RankAt n) :
    ∀ᶠ n in atTop, 0 ≤ Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ∧
      Real.log (((xxzPoly n).eval 0 : ℤ) : ℝ) ≤
        52 * dimR n * lengthR n * Real.log (2 * lengthR n) :=
  arcs_log (h.mono fun _ hn => hn.kernels.arcs)

open Arithmetic Step22 in
theorem rank_limits (h : ∀ᶠ n in atTop, RankAt n) (hl : LeadingBound) :
    (∃ c : ℝ, ∀ᶠ n in atTop, |angleValue (xxzPoly n) 2| ≤
      c * (Real.log (2 * lengthR n) / lengthR n)) ∧
    Tendsto (fun n => angleValue (xxzPoly n) 2) atTop (𝓝 0) ∧
    Tendsto geometricMean atTop (𝓝 (1/2)) :=
  arcs_limits (h.mono fun _ hn => hn.kernels.arcs) hl

end XXZ.Step60.Free
end
end
