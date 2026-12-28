import StringsIX.OpEdges
import AnnalsGibbs.DVIIIExchange
import AnnalsGibbs.Reorder

/-! Reflected exchange for real η. We adapt the proof of Spin.Pass.regroup in
PhaseFourSiteStripOpposite and Rows, keeping exactly its matrix and coefficients.
The Nonvanishing assumptions here concern imaginary parts and cover Re v = 0. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Sine
open Complex Matrix Finset
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.Exchange Step61.Site.Fusion.Spin.MetricForm
open Fusion.SineEnds
set_option maxHeartbeats 1200000
variable {M N n : ℕ} {η v w r : ℂ}

theorem sin_half {x : ℝ} (hx : Real.sin (2*x) ≠ 0) : Real.sin x ≠ 0 := by
  intro h
  apply hx
  rw [Real.sin_two_mul,h]
  ring

theorem spin_unit (M : ℕ) (η v : ℂ) (hi : η.im = 0) (hv : Real.sin v.im ≠ 0) :
    IsUnit (transposeSpin (L M η v)) := by
  have hu : IsUnit (L M η (-v-M*η)) := L_unit
    (sinh_ne_im (by simpa [hi, S] using hv)) (sinh_ne_im (by simpa [hi] using hv))
  have hs : Function.Injective (swing (M:=M)) := by
    intro f g h
    have hh := congrArg swing h
    rwa [swing_sq,swing_sq,neg_inj] at hh
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g h
  rw [transpose_action,transpose_action] at h
  exact hs (Matrix.mulVec_injective_iff_isUnit.mpr hu (hs h))

theorem trans_unit (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.im = 0)
    (hr : Real.sin r.im ≠ 0) : IsUnit (transposeA (matrix M N η r)) := by
  apply (restricts M N hs r).transpose.unit
  apply ordered_transpose_unit
  · intro i
    exact spin_unit M η _ hi (by simpa [descending,hi] using hr)
  exact List.nodup_reverse.mpr (List.nodup_ofFn.mpr Function.injective_id)

theorem sin_crossing (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0) (v : ℂ) :
    liftB M (L N η w) * liftR (crossed M N η v w) * liftA N (L M η v) =
      liftA N (L M η v) * liftR (crossed M N η v w) * liftB M (L N η w) := by
  let u := reflected N η w
  have hu : Real.sin u.im ≠ 0 := by simpa [u,reflected,hi] using hw
  have hn : Product.Sine.Shifts η u := fun k => sinh_ne_im (by simpa [hi,S] using hu)
  have he := Product.Sine.lift_exchange M N (v:=v) hs hn
  have hg : liftB M (L N η w) * liftB M (L N η u) =
      (-(S η u N * sinh (u-η))) • (1:WideMatrix M N) := by
    have h := L_inverse N η u
    rw [show reflected N η u=w by unfold u reflected;ring] at h
    rw [liftB_mul,h,liftB_scalar]
  have hn : -(S η u N*sinh (u-η)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (hn N)
      (sinh_ne_im (v:=u-η) (by simpa [hi] using hu)))
  exact reflected_exchange he hg hn

theorem sin_crossing_block (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0)
    (v : ℂ) (a b : Bool) :
    (∑ c : Bool, auxA N (block M η v a c) * crossed M N η v w * auxB M (block N η w c b)) =
      ∑ c : Bool, auxB M (block N η w a c) * crossed M N η v w * auxA N (block M η v c b) := by
  have he := congrArg (fun Z => part Z a b) (sin_crossing M N hs hi hw v).symm
  simp only [part_mul _ (liftA _ _),part_mul _ (liftB _ _),part_mul_right] at he
  exact he

theorem sin_opposite_pass (M N : ℕ) (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0)
    (v : ℂ) (x y : Bits n) :
    (∑ z : Bits n, auxA N (single M η v x z) * crossed M N η v w * auxB M (backward N η w z y)) =
      ∑ z : Bits n, auxB M (backward N η w x z) * crossed M N η v w * auxA N (single M η v z y) := by
  induction n with
  | zero =>
    have ha : auxA N (1:EndSpace M) = 1 := by
      ext q r
      by_cases h : q.2=r.2 <;> simp [auxA,Matrix.one_apply,Prod.ext_iff,h]
    have hb : auxB M (1:EndSpace N) = 1 := by
      ext q r
      by_cases h : q.1=r.1 <;> simp [auxB,Matrix.one_apply,Prod.ext_iff,h]
    simp [Pass.single,backward,ha,hb]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
    obtain ⟨⟨a,x⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨b,y⟩,rfl⟩ := e.surjective y
    rw [←Equiv.sum_comp e,Fintype.sum_prod_type,←Equiv.sum_comp e,Fintype.sum_prod_type]
    simp only [e,Fin.consEquiv_apply,single_cons,backward_cons,auxA_prod,auxB_prod]
    let R := crossed M N η v w
    rw [Finset.sum_comm]
    calc
      _ = ∑ z : Bits n, auxA N (single M η v x z) *
          (∑ c : Bool, auxA N (block M η v a c)*R*auxB M (block N η w c b)) *
            auxB M (backward N η w z y) := by
        simp only [R,Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]
      _ = ∑ c : Bool, auxB M (block N η w a c) *
          (∑ z : Bits n, auxA N (single M η v x z)*R*auxB M (backward N η w z y)) *
            auxA N (block M η v c b) := by
        simp only [R,sin_crossing_block M N hs hi hw v,Finset.mul_sum,Finset.sum_mul]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun c _ => sum_congr rfl fun z _ => ?_
        simp only [Matrix.mul_assoc]
        rw [←Matrix.mul_assoc,aux_comm,Matrix.mul_assoc,
          aux_comm (block M η v c b) (backward N η w z y)]
      _ = _ := by
        simp only [R,ih x y]
        simp only [Finset.mul_sum,Finset.sum_mul,Matrix.mul_assoc]

theorem sin_resolved_block (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0)
    (v : ℂ) (x y : Bits n) (i : Fin (M+1)) (l : Fin (N+1)) :
    let R := crossed M N η v w
    transposeA R *ᵥ (fun p =>
        (row M η v 1 i p.1 * row N η w Fin.revPerm p.2 l : Matrix (Bits n) (Bits n) ℂ) x y) =
      fun q => ∑ p : DoubleIndex M N, R (i,p.2) (p.1,l) *
        (row N η w Fin.revPerm q.2 p.2 * row M η v 1 p.1 q.1 : Matrix (Bits n) (Bits n) ℂ) x y := by
  dsimp only
  funext q
  have e := congrArg (fun Z : PairMatrix M N => Z (i,q.2) (q.1,l))
    (sin_opposite_pass M N hs hi hw v x y)
  simp only [Matrix.sum_apply,sandwich_left,sandwich_right] at e
  rw [Finset.sum_comm] at e
  simp only [Matrix.mulVec,dotProduct,transposeA,Matrix.of_apply,Matrix.mul_apply,
    Finset.mul_sum,row_up,backward_entry]
  exact e.trans Finset.sum_comm

theorem sin_resolve (n : ℕ) (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0)
    (hx : Real.sin (v-reflected N η w).im ≠ 0) (i : Fin (M+1)) (l : Fin (N+1)) (u : DoubleIndex M N) :
    (row M η v 1 i u.1 * row N η w Fin.revPerm u.2 l : Matrix (Bits n) (Bits n) ℂ) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N η v w) i l u q p •
          (row N η w Fin.revPerm q.2 p.2 * row M η v 1 p.1 q.1) := by
  have hR : IsUnit (transposeA (crossed M N η v w)) := trans_unit M N hs hi hx
  ext x y
  have he := congrArg ((transposeA (crossed M N η v w))⁻¹ *ᵥ ·)
    (sin_resolved_block hs hi hw v x y i l)
  rw [mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hR),
    one_mulVec] at he
  have he' := congrFun he u
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum] at he'
  rw [he']
  simp only [coefficient,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem regroup (n : ℕ) (hs : sinh η ≠ 0) (hi : η.im=0) (hw : Real.sin w.im ≠ 0)
    (hx : Real.sin (v-reflected N η w).im ≠ 0) (i j : Fin (M+1)) (k l : Fin (N+1)) :
    (row M η v Fin.revPerm i j * row M η v 1 j i) *
      (row N η w Fin.revPerm k l * row N η w 1 l k) =
      ∑ q : DoubleIndex M N, ∑ p : DoubleIndex M N,
        coefficient (crossed M N η v w) j l (i,k) q p •
          ((row M η v Fin.revPerm i j * row N η w Fin.revPerm q.2 p.2) *
           (row M η v 1 p.1 q.1 * row N η w 1 l k) : Matrix (Bits n) (Bits n) ℂ) := by
  rw [Matrix.mul_assoc,←Matrix.mul_assoc (row M η v 1 j i),
    sin_resolve n hs hi hw hx j l (i,k)]
  simp only [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,Matrix.mul_assoc]

#print axioms trans_unit
#print axioms regroup
end XXZ.AnnalsGibbs.Inversion.Reorder.Sine
end
