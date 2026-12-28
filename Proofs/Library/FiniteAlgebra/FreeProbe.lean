import XXZ.PhaseThreeFreeCommon
section
-- PhaseThreeFreeProbePath

/-! Step 60, free point §4. Use a single auxiliary transfer
to separate the clusters at X=0. Step37Separation already
provides a positive rational parameter, at most 1/2, where the
products of the mu factors distinguish the single sets. -/
noncomputable section
open Polynomial Filter Lagrange Finset
open scoped Topology
namespace XXZ.Step60.Free
open Step33 Step34 Step37 Step61.Fixed
variable {n : ℕ} {p : Pairing n}

theorem eigenC_evaluate (p : Pairing n) (w : Word n) (r : ℝ) :
    (eigenC p w).eval (r:ℂ) = (↑(scalarAt n r) : ℂ) *
      ∏ j ∈ singles p w, (mu r (node p j) : ℂ) := by
  change ((freeEigen p w).map Complex.ofRealHom).eval (Complex.ofRealHom r) = _
  rw [eval_map_apply,freeEigen_eval,map_mul,map_prod]
  rfl

theorem separating_real (p : Pairing n) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/2 ∧ ∀ i j : Word n,
      (eigenC p i).eval (r:ℂ) = (eigenC p j).eval (r:ℂ) ↔ singles p i = singles p j := by
  obtain ⟨r,hr,ht,he⟩ := sep_exists_separating_pos p
  have hn : (scalarAt n r : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    exact (add_pos_of_pos_of_nonneg zero_lt_one (V1_zero_zero_nonneg _ _)).ne'
  refine ⟨r,by exact_mod_cast hr,by simpa using (Rat.cast_le (K := ℝ)).mpr ht,fun i j => ?_⟩
  rw [eigenC_evaluate,eigenC_evaluate,mul_right_inj' hn,←Complex.ofReal_prod,
    ←Complex.ofReal_prod,Complex.ofReal_inj,←prod_mu_singles,←prod_mu_singles]
  exact he _ _

namespace Physical.Path
variable {r : ℝ} {q : Path}

theorem Fixed.vacuum (h : q.Fixed r) (hm : 1-(r:ℂ)^2 ≠ 0) (n : ℕ) :
    q.total (0 : FcSite n) 0 = (scalarAt n r : ℂ) := by
  obtain ⟨ha,hd⟩ := (h.values hm n).self_of_nhds
  have hw := congrArg (eval r) (vacuum_factor n)
  simp only [eval_mul,eval_sub,eval_pow,eval_C,eval_X,eval_one,vacuum_eval] at hw
  have hs := congrArg Complex.ofReal hw
  push_cast at hs
  rw [total,ha,hd,zero_mul,sub_zero,zero_sub,div_mul_eq_mul_div,
    ←add_div,div_eq_iff hm]
  rw [pow_succ] at hs
  linear_combination hs

theorem Fixed.ratio (h : q.Fixed r) (p : Pairing n) (a : Fin (2*n)) :
    Free.ratio (signedNode p a) (q.V 0) = (mu r (node p a) : ℂ) := by
  have hr : 1+(r:ℂ)^2 ≠ 0 := by
    exact_mod_cast (show 1+r^2 ≠ 0 by positivity)
  have hn : (node p a : ℂ) ≠ 0 := by exact_mod_cast node_ne_zero p a
  rw [(h.arguments hr).2,Free.ratio,signedNode,mu]
  push_cast
  have hs : (sOf r : ℂ) = r / (1 + (r:ℂ)^2) := by unfold sOf;push_cast;rfl
  rw [hs,show -2/(node p a : ℂ) + -2*r/(1+(r:ℂ)^2) =
      (1+r/(1+(r:ℂ)^2)*node p a) * (-2/node p a) by field_simp;ring,
    show -2/(node p a : ℂ) - -2*r/(1+(r:ℂ)^2) =
      (1-r/(1+(r:ℂ)^2)*node p a) * (-2/node p a) by field_simp;ring]
  exact mul_div_mul_right _ _ (div_ne_zero (by norm_num) hn)

theorem Fixed.nodal_ne (h : q.Fixed r) (p : Pairing n) (s : Finset (Fin (2*n))) :
    (nodal s (signedNode p)).eval (q.V 0) ≠ 0 := by
  have he := nodal_ratio (p := p) s (q.V 0)
  simp only [h.ratio,←Complex.ofReal_prod] at he
  intro hz
  rw [hz,div_zero] at he
  exact (Complex.ofReal_ne_zero.mpr (sep_prod_mu_pos p r s).ne') he.symm

theorem Fixed.cluster (h : q.Fixed r) (hm : 1-(r:ℂ)^2 ≠ 0)
    (p : Pairing n) (w : Word n) :
    q.total (0 : FcSite n) 0 * (nodal (singles p w) (signedNode p)).eval (-q.V 0) /
      (nodal (singles p w) (signedNode p)).eval (q.V 0) = (eigenC p w).eval (r:ℂ) := by
  rw [mul_div_assoc,nodal_ratio,eigenC_evaluate,h.vacuum hm]
  simp only [h.ratio]

end Physical.Path

structure Probe (p : Pairing n) where
  r : ℝ
  path : Physical.Path
  fixed : path.Fixed r
  regular : 1-(r:ℂ)^2 ≠ 0
  separates : ∀ i j : Word n, (eigenC p i).eval (r:ℂ) = (eigenC p j).eval (r:ℂ) ↔
    singles p i = singles p j

theorem probe_exists (p : Pairing n) : ∃ q : Probe p, ∀ z : ℂ, 1+z^2 ≠ 0 → z^2 ≠ 1 →
    ∃ v : Physical.Path, v.η = q.path.η ∧ v.Fixed z := by
  obtain ⟨η,h⟩ := Physical.Path.common_exists
  obtain ⟨r,hr,ht,he⟩ := separating_real p
  have hm : (r:ℂ)^2 ≠ 1 := by exact_mod_cast (show r^2 ≠ 1 by nlinarith)
  have hn : 1+(r:ℂ)^2 ≠ 0 := by exact_mod_cast (show 1+r^2 ≠ 0 by positivity)
  obtain ⟨v,hv,h'⟩ := h r hn hm
  refine ⟨⟨r,v,h',sub_ne_zero.mpr hm.symm,he⟩,fun z hz hz' => ?_⟩
  obtain ⟨w,hw,hw'⟩ := h z hz hz'
  exact ⟨w, hw.trans hv.symm,hw'⟩

end XXZ.Step60.Free
end
end
section
-- PhaseThreeFreeProbeProjection

/-! Step 60, free point §4. The orthogonal group projector at
homogeneous sites, and a matrix which is the identity on that
group and invertible on its complement. -/
noncomputable section
open Polynomial Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free.FreeFrame
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n} (F : FreeFrame p)

theorem eval_column (z : ℂ) (s j : Word n) :
    (ev (actual n z) * toComplex F.U) s j =
      (toComplex F.U) s j * (eigenC p (F.σ j)).eval z := by
  have h := (F.val_A j z).2
  rw [F.lift,proj] at h
  have he := congrArg (fun M => (M * toComplex F.U) s j) h
  simp only [Matrix.mul_assoc,orthog_complex F.orth,mul_one,Matrix.smul_mul,
    Matrix.smul_apply,smul_eq_mul] at he
  rw [←Matrix.mul_assoc,unitAt,mul_diagonal,mul_diagonal] at he
  simpa only [Pi.single_eq_same,mul_one,one_mul,mul_comm] using he

def rowLabel (i : Word n) (r : F.Row i) := ((F.numberColumn i).symm r).val

theorem row_mem (i : Word n) (r : F.Row i) : F.rowLabel i r ∈ F.columns i :=
  ((F.numberColumn i).symm r).property

theorem projection_column (i s j : Word n) :
    (F.rightFrame i * F.leftFrame i * toComplex F.U) s j =
      if j ∈ F.columns i then toComplex F.U s j else 0 := by
  have hm : F.leftFrame i * toComplex F.U =
      (1 : Matrix (Word n) (Word n) ℂ).submatrix (F.rowLabel i) id := by
    rw [←orthog_complex F.orth]
    rfl
  rw [Matrix.mul_assoc,hm,Matrix.mul_apply]
  simp only [Matrix.submatrix_apply,Matrix.one_apply,id_eq,mul_ite,mul_one,mul_zero]
  split_ifs with hj
  · let r := F.numberColumn i ⟨j,hj⟩
    have hr : F.rowLabel i r = j := by simp [rowLabel,r]
    rw [sum_eq_single r,ite_eq_left hr]
    · change toComplex F.U s (F.rowLabel i r) = _
      rw [hr]
    · intro a _ ha
      exact ite_eq_right fun he => ha <| (F.numberColumn i).symm.injective
        (Subtype.ext (he.trans hr.symm))
    exact fun h => (h (mem_univ _)).elim
  exact sum_eq_zero fun a _ => ite_eq_right fun he : F.rowLabel i a = j => hj (he ▸ F.row_mem i a)

def shifted (i : Word n) (v : Physical.Path) (θ : FcSite n)
    (L : Matrix (F.Row i) (Word n) ℂ) : FcMat n :=
  v.defect θ (F.singlePoly i) + F.rightFrame i * L

def gap (i : Word n) (q : Probe p) (j : Word n) :=
  if j ∈ F.columns i then 1 else
    (eigenC p (F.σ j)).eval (q.r:ℂ) - (eigenC p (F.σ i)).eval (q.r:ℂ)

theorem gap_ne (i : Word n) (q : Probe p) (j : Word n) : F.gap i q j ≠ 0 := by
  rw [gap]
  split_ifs with hj
  · exact one_ne_zero
  exact sub_ne_zero.mpr fun he => hj <| mem_filter.mpr ⟨mem_univ _,(q.separates _ _).mp he⟩

theorem shifted_col (i : Word n) (q : Probe p) (s j : Word n) :
    (F.shifted i q.path 0 (F.leftFrame i) * toComplex F.U) s j =
      (toComplex F.U) s j * F.gap i q j := by
  have he : q.path.transfer (0 : FcSite n) 0 = ev (actual n q.r) :=
    (q.fixed.actual n).self_of_nhds
  rw [shifted,Physical.Path.defect,he,singlePoly,singleSet,q.fixed.cluster q.regular,
    Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,one_mul,Matrix.add_apply,Matrix.sub_apply,
    Matrix.smul_apply,smul_eq_mul,F.eval_column,F.projection_column,gap]
  split_ifs with hj
  · rw [(q.separates _ _).mpr (mem_filter.mp hj).2]
    ring
  ring

theorem shifted_unit (i : Word n) (q : Probe p) :
    IsUnit (F.shifted i q.path 0 (F.leftFrame i)).det := by
  have he : F.shifted i q.path 0 (F.leftFrame i) * toComplex F.U =
      toComplex F.U * diagonal (F.gap i q) := by
    ext s j
    rw [mul_diagonal,F.shifted_col]
  have hd : (toComplex F.U).det ≠ 0 := by
    have h := congrArg Matrix.det (orthog_complex F.orth)
    rw [det_mul,det_one] at h
    exact right_ne_zero_of_mul (h.trans_ne one_ne_zero)
  have ht := congrArg Matrix.det he
  rw [det_mul,det_mul,det_diagonal] at ht
  exact isUnit_iff_ne_zero.mpr <| left_ne_zero_of_mul <| ht.trans_ne
    (mul_ne_zero hd (prod_ne_zero_iff.mpr fun j _ => F.gap_ne i q j))

theorem shifted_right (i : Word n) (q : Probe p) :
    F.shifted i q.path 0 (F.leftFrame i) * F.rightFrame i = F.rightFrame i := by
  ext s j
  change (F.shifted i q.path 0 (F.leftFrame i) * toComplex F.U) s (F.rowLabel i j) = toComplex F.U s (F.rowLabel i j)
  rw [F.shifted_col,gap,ite_eq_left (F.row_mem i j),mul_one]

end XXZ.Step60.Free.FreeFrame
end
end
section
-- PhaseThreeFreeProbeShifted

/-! Step 60, free point §4. The kernel of the auxiliary transfer
minus the prescribed eigenvalue need only lie in the image of the
moving right frame. Given a continuous left frame L, take the
inverse of defect + R₀ L and apply it to R₀. No assumption about
the dimension of this kernel away from the centre is used. -/
noncomputable section
open Polynomial Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step60.Free
open Step33 Step34 Step37
variable {n : ℕ} {p : Pairing n}

theorem Physical.Path.continuous_defect (v : Physical.Path) (n : ℕ) (D : ℂ[X]) :
    Continuous (fun θ : FcSite n => v.defect θ D) := by
  have hp (z : ℂ) : Continuous (fun θ : FcSite n => Fusion.sitePower θ z) := by
    unfold Fusion.sitePower FcWronskian.s
    exact continuous_finsetProd _ fun j _ =>
      continuous_const.sub ((Complex.continuous_sinh.comp (continuous_apply j)).pow _)
  have ht : Continuous (fun θ : FcSite n => v.total θ 0) :=
    (continuous_const.mul (continuous_const.mul (hp _))).add
      (continuous_const.mul (continuous_const.mul (hp _)))
  exact ((continuous_const (y := v.scale n 0)).smul (fcTransfer_continuous n (v.η 0) (v.u 0))).sub
    (((ht.mul continuous_const).div_const _).smul continuous_const)

namespace FreeFrame
variable (F : FreeFrame p)

def movingRight (i : Word n) (q : Probe p) (θ : FcSite n)
    (L : Matrix (F.Row i) (Word n) ℂ) :=
  (F.shifted i q.path θ L)⁻¹ * F.rightFrame i

theorem movingRight_zero (i : Word n) (q : Probe p) :
    F.movingRight i q 0 (F.leftFrame i) = F.rightFrame i := by
  have he := Matrix.nonsing_inv_mul_cancel_left _ (F.rightFrame i) (F.shifted_unit i q)
  rw [F.shifted_right i q] at he
  exact he

set_option maxHeartbeats 500000 in
theorem movingRight_kernel (i : Word n) (q : Probe p) (θ : F.Params i → FcSite n)
    (L : F.Params i → Matrix (F.Row i) (Word n) ℂ)
    (ht : ContinuousAt θ (F.base i)) (hl : ContinuousAt L (F.base i))
    (h0 : θ (F.base i) = 0) (hl₀ : L (F.base i) = F.leftFrame i) :
    ∀ᶠ u in 𝓝 (F.base i), ∀ v, q.path.defect (θ u) (F.singlePoly i) *ᵥ v = 0 →
      F.movingRight i q (θ u) (L u) *ᵥ (L u *ᵥ v) = v := by
  have hL : Continuous (fun A : Matrix (F.Row i) (Word n) ℂ => F.rightFrame i * A) :=
    continuous_const.matrix_mul continuous_id
  have hd : ContinuousAt (fun u => F.shifted i q.path (θ u) (L u)) (F.base i) :=
    ((q.path.continuous_defect n (F.singlePoly i)).continuousAt.comp ht).add
      (hL.continuousAt.comp hl)
  have he := (continuous_id.matrix_det : Continuous (Matrix.det : FcMat n → ℂ)).continuousAt.comp hd
  have hn : (F.shifted i q.path (θ (F.base i)) (L (F.base i))).det ≠ 0 := by
    rw [h0,hl₀]
    exact isUnit_iff_ne_zero.mp (F.shifted_unit i q)
  filter_upwards [he.tendsto.eventually_ne hn] with u hu
  change (F.shifted i q.path (θ u) (L u)).det ≠ 0 at hu
  intro v hv
  have hh : F.shifted i q.path (θ u) (L u) *ᵥ v = F.rightFrame i *ᵥ (L u *ᵥ v) := by
    rw [shifted,add_mulVec,hv,zero_add,mulVec_mulVec]
  rw [movingRight,←mulVec_mulVec,←hh,mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),one_mulVec]

end FreeFrame
end XXZ.Step60.Free
end
end
