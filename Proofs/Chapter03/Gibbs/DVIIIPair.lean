import AnnalsGibbs.DVIIINorm

/-! Adapt NormRaiseCyclic, NormSymmetric and NormDensity. Use the two real coordinates 2 and 4 to separate the two raising terms. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.Sine
open Matrix Complex Finset Filter
open scoped ComplexConjugate Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.MetricForm
open Step61.Site.Fusion.Spin.Exchange
set_option maxHeartbeats 1100000
variable {M k : ℕ} {η v w : ℂ} {G : EndSpace M} {Q : EndSpace M → ℝ}

open PassNorm Step61.Site.Fusion.Spin.Pass Paper117B.Periodic
variable {m : ℕ} {R C : PairMatrix m m} {ε : ℂ} {ρ : ℕ → ℝ}

variable {a t : ℝ} {i j : ℕ}
section
variable {D : Module.End ℂ (Pairs M M)}

theorem raise_all (h : RaisesBA η w v D)
    (haxis : ∀ k : ℕ, k ≤ M → D (Exchange.basis M 0 k) = 0)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M → p η k ≠ 0) (hw : Shifts η w)
    (hj : j ≤ M) (i : ℕ) : D (Exchange.basis M j i) = 0 := by
  induction j generalizing i with
  | zero =>
    by_cases he : i ≤ M
    · exact haxis i he
    have hz : Exchange.basis M 0 i = 0 := by
      funext q
      simp [Exchange.basis,show q.2.val ≠ i by omega]
    rw [hz,map_zero]
  | succ j ih =>
    by_cases he : i ≤ M
    · have hd := h.equation he (by omega : j ≤ M) (ih (by omega) i)
      rw [ih (by omega) (i+1),smul_zero,add_zero] at hd
      exact (smul_eq_zero.mp hd).resolve_left
        (mul_ne_zero (hp _ (by omega) (by omega)) (hw _))
    have hz : Exchange.basis M (j+1) i = 0 := by
      funext q
      simp [Exchange.basis,show q.2.val ≠ i by omega]
    rw [hz,map_zero]

theorem line_zero (h : |t| < a) (h0 : D (Exchange.basis M 0 0) = 0)
    (hn : ∀ x : ℝ, Real.sin (x/2) ≠ 0 →
      RaisesBA a (pt M a x (-t) + a) (pt M a x t + a) D) : D = 0 := by
  have ha := (abs_nonneg _).trans_lt h
  have hp (k : ℕ) (hk : 0 < k) (hm : k ≤ M) := reg M ha k hk (by omega)
  have hx : Real.sin (2/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  have hx' : Real.sin (4/2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])).ne'
  have hd : sinh (-I) ≠ 0 := by
    rw [sinh_neg,neg_ne_zero]
    have he := sinh_mul_I (1:ℂ)
    rw [one_mul,←ofReal_one,←ofReal_sin] at he
    rw [he]
    exact mul_ne_zero (ofReal_ne_zero.mpr (by simpa using hx)) I_ne_zero
  have he (u : ℝ) : pt M a 4 u + a = pt M a 2 u + a + -I := by
    unfold pt
    push_cast
    ring
  have h₁ := hn 2 hx
  have h₂ := hn 4 hx'
  rw [he,he] at h₂
  have hs : ∀ k : ℕ, 0 < k → k ≤ M →
      sinh (k*(a:ℂ) - ((pt M a 2 t + a) - (pt M a 2 (-t) + a))) ≠ 0 := by
    rw [add_sub_add_right_eq_sub,delta]
    intro k hk _
    have hh : a ≤ k*a := le_mul_of_one_le_left ha.le (by exact_mod_cast hk)
    apply sinh_off
    simp only [sub_re,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,natCast_re]
    linarith [(abs_lt.mp h).2]
  have haxis := fun k => h₁.axis (i:=k) h₂ h0 hd hp hs
  apply LinearMap.pi_ext
  intro i z
  have he : Pi.single i z = z • Exchange.basis M i.1.val i.2.val := by
    funext q
    simp [Pi.single_apply,Exchange.basis,Prod.ext_iff,Fin.ext_iff]
  rw [he,map_smul,raise_all h₁ haxis hp (pt_shifts M a (-t) hx).next (by omega),smul_zero]
  rfl
end

variable {T : PairMatrix m m}

theorem unique_form (h : |t| < a) (ht : IsUnit T)
    (h₁ : T *ᵥ Exchange.basis m 0 0 = Exchange.basis m 0 0)
    (h₂ : Tᴴ *ᵥ Exchange.basis m 0 0 = Exchange.basis m 0 0)
    (hs : ∀ x : ℝ, Real.sin (x/2) ≠ 0 → fixes m a (pt m a x t) (pt m a x (-t)) T) :
    T.IsHermitian := by
  have hi := Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det _).mp ht)
  have hv := congrArg (T⁻¹ *ᵥ ·) h₁
  rw [mulVec_mulVec,hi,one_mulVec] at hv
  have he : Tᴴ * T⁻¹ - 1 = 0 := by
    apply Matrix.toLin'.injective
    rw [map_zero]
    apply line_zero h
    · rw [Matrix.toLin'_apply,sub_mulVec,one_mulVec,←mulVec_mulVec,←hv,h₂,sub_self]
    intro x hx
    apply raisesBA_of_commuting
    apply (hs x hx).commute ht
    exact (pt_shifts m a t hx).scalar_ne _
  have he' := congrArg (· * T) (sub_eq_zero.mp he)
  rw [Matrix.mul_assoc,hi,Matrix.mul_one,Matrix.one_mul] at he'
  exact he'

def radR (m : ℕ) (a t : ℝ) := matrix m m a t

def metricPair (m : ℕ) (a t : ℝ) : PairMatrix m m :=
  (radR m a t (0,0) (0,0))⁻¹ • (radR m a t * flipD m (den m a))

theorem pair_apply (i j : DoubleIndex m m) :
    metricPair m a t i j = (radR m a t (0,0) (0,0))⁻¹ *
      (radR m a t i j.swap * PassNorm.weight (den m a) j) := by
  have hs (x : DoubleIndex m m) : flipD m (den m a) x j =
      if x=j.swap then PassNorm.weight (den m a) j else 0 := by
    by_cases e : x=j.swap
    · subst x; simp [flipD,PassNorm.weight,mul_comm]
    have hn : x.swap ≠ j := fun h => e (by rw [←h,Prod.swap_swap])
    simp [flipD,e,hn]
  simp [metricPair,Matrix.mul_apply,hs,mul_ite]

theorem pair_unit (h : |t| < a) : IsUnit (metricPair m a t) := by
  have hu := rad_unit m h
  have hn := vacuum_nonzero hu
  have hf : IsUnit (flipD m (den m a)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro f g e
    funext i
    have he := congrFun e i.swap
    have hp (k : Fin (m+1)) : (den m a k.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (den_pos (M:=m) (k:=k.val) ((abs_nonneg _).trans_lt h) (by omega)).ne'
    simp only [Matrix.mulVec,dotProduct,flipD,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,mem_univ,ite_true,Prod.swap_swap] at he
    exact mul_left_cancel₀ (show PassNorm.weight (den m a) i.swap ≠ 0 from
      mul_ne_zero (inv_ne_zero (hp _)) (inv_ne_zero (hp _))) he
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g e
  rw [metricPair,Matrix.smul_mulVec,Matrix.smul_mulVec] at e
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (hu.mul hf))
    (smul_right_injective _ (inv_ne_zero hn) e)

theorem pair_fixes (h : |t| < a) (x : ℝ) (hx : Real.sin (x/2) ≠ 0) :
    fixes m a (pt m a x t) (pt m a x (-t)) (metricPair m a t) := by
  have ha := (abs_nonneg _).trans_lt h
  exact (Sine.fixes_raw (bal m ha) (mirror_pt m a x t) (sinh_off ha.ne')
    (pt_shifts m a (-t) hx) (R:=radR m a t) (by rw [delta];rfl)).smul _

theorem pair_hermitian (h : |t| < a) : (metricPair m a t).IsHermitian := by
  have hn := vacuum_nonzero (rad_unit m h)
  have hw : PassNorm.weight (den m a) ((0,0) : DoubleIndex m m) = 1 := by
    simp [PassNorm.weight,den]
  have he : Exchange.basis m 0 0 = (Pi.single (0,0) 1 : DoubleIndex m m → ℂ) := by
    funext i
    have hi : (i.1.val = 0 ∧ i.2.val = 0) ↔ i = (0,0) := by
      exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun h => by simp [h]⟩
    simp only [Exchange.basis,Pi.single_apply,hi]
  apply unique_form h (pair_unit (m:=m) h) _ _ (pair_fixes h)
  · rw [he,mulVec_single_one]
    funext i
    change metricPair m a t i (0,0) = _
    rw [pair_apply,hw,mul_one,show ((0,0) : DoubleIndex m m).swap = (0,0) by rfl,radR,vacuum_col _ _ i]
    by_cases e : i=(0,0) <;> simp [e,hn]
  · rw [he,mulVec_single_one]
    funext i
    change (metricPair m a t)ᴴ i (0,0) = _
    rw [Matrix.conjTranspose_apply,pair_apply,radR,vacuum_row _ _ i.swap]
    by_cases e : i=(0,0)
    · subst i; rw [hw]; simp [hn]
    have he' : i.swap ≠ (0,0) := fun h' => e (by rw [← Prod.swap_swap i,h'];rfl)
    simp [e,he']

#print axioms raise_all
#print axioms line_zero
#print axioms unique_form
#print axioms pair_apply
#print axioms pair_unit
#print axioms pair_fixes
#print axioms pair_hermitian
end XXZ.AnnalsGibbs.Product.Sine
end