import AnnalsGibbs.NormSymmetric
import AnnalsGibbs.NormValid
import AnnalsGibbs.NormVac

/-! The highest weight normalization of the inverse metric. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open Step61.Site.Fusion.Spin.Exchange Line
variable {b : Bool} {a t : ℝ}

def T (m : ℕ) (b : Bool) (a t : ℝ) : PairMatrix m m :=
  (rad m a t (0,0) (0,0))⁻¹ • (rad m a t * flipD m (density m b a))

theorem T_apply (i j : DoubleIndex m m) :
    T m b a t i j = (rad m a t (0,0) (0,0))⁻¹ *
      (rad m a t i j.swap * weight (density m b a) j) := by
  have hs (x : DoubleIndex m m) : flipD m (density m b a) x j =
      if x=j.swap then weight (density m b a) j else 0 := by
    by_cases e : x=j.swap
    · subst x; simp [flipD,weight,mul_comm]
    have hn : x.swap ≠ j := fun h => e (by rw [←h,Prod.swap_swap])
    simp [flipD,e,hn]
  simp [T,Matrix.mul_apply,hs,mul_ite]

theorem T_unit (h : Valid m b a t) : IsUnit (T m b a t) := by
  have hu := valid_unit h
  have hn := vacuum_nonzero hu
  have hf : IsUnit (flipD m (density m b a)) := by
    apply Matrix.mulVec_injective_iff_isUnit.mp
    intro f g e
    funext i
    have he := congrFun e i.swap
    have hp (k : Fin (m+1)) : (density m b a k.val : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (density_pos h _ (by omega)).ne'
    simp only [Matrix.mulVec,dotProduct,flipD,Matrix.of_apply,ite_mul,zero_mul,
      Finset.sum_ite_eq,mem_univ,ite_true,Prod.swap_swap] at he
    exact mul_left_cancel₀ (show weight (density m b a) i.swap ≠ 0 from
      mul_ne_zero (inv_ne_zero (hp _)) (inv_ne_zero (hp _))) he
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro f g e
  rw [T,Matrix.smul_mulVec,Matrix.smul_mulVec] at e
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (hu.mul hf))
    (smul_right_injective _ (inv_ne_zero hn) e)

theorem T_fixes (h : Valid m b a t) (x : ℝ) (hx : x ≠ 0) :
    fixes m (anisotropy a) (point m b a x t) (point m b a x (-t)) (T m b a t) := by
  have hs := valid_strip h hx
  exact (fixes_raw (hs.balance ()) (hs.mirror ()) (hs.nonzero ()) (hs.pure ())
    (hs.second_ne ()) (R:=rad m a t) (by rw [delta];rfl)).smul _

theorem T_hermitian (h : Valid m b a t) : (T m b a t).IsHermitian := by
  have hn := vacuum_nonzero (valid_unit h)
  have hw : weight (density m b a) ((0,0) : DoubleIndex m m) = 1 := by
    simp [weight,density]
  have he : Exchange.basis m 0 0 = (Pi.single (0,0) 1 : DoubleIndex m m → ℂ) := by
    funext i
    have hi : (i.1.val = 0 ∧ i.2.val = 0) ↔ i = (0,0) := by
      exact ⟨fun h => Prod.ext (Fin.ext h.1) (Fin.ext h.2),fun h => by simp [h]⟩
    simp only [Exchange.basis,Pi.single_apply,hi]
  apply unique_hermitian h (T_unit h) _ _ (T_fixes h)
  · rw [he,mulVec_single_one]
    funext i
    change T m b a t i (0,0) = _
    rw [T_apply,hw,mul_one,show ((0,0) : DoubleIndex m m).swap = (0,0) by rfl,rad,vacuum_col _ _ i]
    by_cases e : i=(0,0) <;> simp [e,hn]
  · rw [he,mulVec_single_one]
    funext i
    change (T m b a t)ᴴ i (0,0) = _
    rw [Matrix.conjTranspose_apply,T_apply,rad,vacuum_row _ _ i.swap]
    by_cases e : i=(0,0)
    · subst i; rw [hw]; simp [hn]
    have he' : i.swap ≠ (0,0) := fun h' => e (by rw [← Prod.swap_swap i,h'];rfl)
    simp [e,he']

#print axioms T_unit
#print axioms T_hermitian
end XXZ.AnnalsGibbs.Product.PassNorm
end
