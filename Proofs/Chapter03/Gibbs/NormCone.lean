import AnnalsGibbs.NormDensity
import AnnalsGibbs.NormPositive

/-! Transport positivity over the entire interval of shifts. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.PassNorm
open Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexConjugate
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm Paper117B.Periodic
set_option maxHeartbeats 800000
variable {I : Type} [Fintype I] [DecidableEq I] {m n : ℕ} {η v : ℂ}

open scoped ComplexOrder
open Step61.Site.Fusion.Spin.Exchange Line
variable {b : Bool} {a t : ℝ}

theorem T_zero (h : Valid m b a t) :
    T m b a 0 = Matrix.diagonal (weight (m:=m) (density m b a)) := by
  have hs := valid_strip h one_ne_zero
  obtain ⟨c,hc,he⟩ := exchange_zero (hs.regular ()) (hs.pure ())
  have hu (i j : DoubleIndex m m) :
      rad m a 0 i j = if i.swap=j then c else 0 := by
    unfold rad
    rw [show anisotropy 0 = 0 by simp [anisotropy], matrix,LinearMap.toMatrix'_apply,he]
    simp [LinearMap.smul_apply,Exchange.swap,Pi.single_apply,mul_ite]
    rfl
  ext i j
  rw [T_apply,hu,hu,Matrix.diagonal_apply]
  by_cases e : i=j
  · subst j; simp [hc]
  simp [e]

theorem T_pos (h : Valid m b a t) : (T m b a t).PosDef := by
  let U := Set.Icc (0:ℝ) 1
  let s : U := ⟨0,le_rfl,zero_le_one⟩
  let e : U := ⟨1,zero_le_one,le_rfl⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hh (z : U) : Valid m b a (z.val*t) := by
    apply h.shorter
    rw [abs_mul,abs_of_nonneg z.property.1]
    exact mul_le_of_le_one_left (abs_nonneg _) z.property.2
  have hr : Continuous (fun z : U => rad m a (z.val*t)) :=
    matrix_continuous m continuous_const (by unfold anisotropy;fun_prop)
  have hv : Continuous (fun z : U => rad m a (z.val*t) (0,0) (0,0)) := by fun_prop
  have ht : Continuous (fun z : U => T m b a (z.val*t)) :=
    (hv.inv₀ (fun z => vacuum_nonzero (valid_unit (hh z)))).smul (hr.mul continuous_const)
  have hs : (T m b a (s.val*t)).PosDef := by
    rw [show s.val*t=0 by simp [s], T_zero h, Matrix.posDef_diagonal_iff]
    intro i
    have hp (k : Fin (m+1)) := density_pos h k.val (by omega)
    unfold weight
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact Complex.zero_lt_real.mpr (mul_pos (inv_pos.mpr (hp _)) (inv_pos.mpr (hp _)))
  have he := posDef_of_preconnected ht (fun z => T_unit (hh z)) (fun z =>
    T_hermitian (hh z)) hs e
  simpa only [e,one_mul] using he

#print axioms T_pos
end XXZ.AnnalsGibbs.Product.PassNorm
end
