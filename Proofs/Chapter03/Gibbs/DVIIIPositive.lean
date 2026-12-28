import AnnalsGibbs.DVIIIPair
import AnnalsGibbs.DVIIIMean

/-! Positivity and continuity of the inverse metric, extending NormCone and NormContinuous. -/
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

open scoped ComplexOrder
variable {a t : ℝ} {X : Type} [TopologicalSpace X] {α y u : X → ℝ}

theorem pair_zero (h : |t| < a) :
    metricPair m a 0 = Matrix.diagonal (PassNorm.weight (m:=m) (den m a)) := by
  have ha := (abs_nonneg _).trans_lt h
  obtain ⟨c,hc,he⟩ := Sine.exchange_zero (reg m ha) ha
  have hu (i j : DoubleIndex m m) :
      radR m a 0 i j = if i.swap=j then c else 0 := by
    unfold radR
    rw [ofReal_zero, matrix,LinearMap.toMatrix'_apply,he]
    simp [LinearMap.smul_apply,Exchange.swap,Pi.single_apply,mul_ite]
    rfl
  ext i j
  rw [pair_apply,hu,hu,Matrix.diagonal_apply]
  by_cases e : i=j
  · subst j; simp [hc]
  simp [e]

theorem pair_pos (h : |t| < a) : (metricPair m a t).PosDef := by
  let U := Set.Ioo (-a) a
  have ha := (abs_nonneg _).trans_lt h
  let s : U := ⟨0,neg_neg_of_pos ha,ha⟩
  let e : U := ⟨t,abs_lt.mp h⟩
  let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioo
  have hh (z : U) : |z.val| < a := abs_lt.mpr z.property
  have hr : Continuous (fun z : U => radR m a (z.val)) :=
    matrix_continuous (α:=fun _ : U => (a:ℂ)) (r:=fun z => (z.val:ℂ)) m continuous_const (by fun_prop)
  have hv : Continuous (fun z : U => radR m a (z.val) (0,0) (0,0)) := by fun_prop
  have ht : Continuous (fun z : U => metricPair m a (z.val)) :=
    (hv.inv₀ (fun z => vacuum_nonzero (rad_unit m (hh z)))).smul (hr.mul continuous_const)
  have hs : (metricPair m a (s.val)).PosDef := by
    rw [show s.val=0 by rfl, pair_zero h, Matrix.posDef_diagonal_iff]
    intro i
    have hp (k : Fin (m+1)) := den_pos (M:=m) (k:=k.val) ((abs_nonneg _).trans_lt h) (by omega)
    unfold PassNorm.weight
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    exact Complex.zero_lt_real.mpr (mul_pos (inv_pos.mpr (hp _)) (inv_pos.mpr (hp _)))
  have he := posDef_of_preconnected ht (fun z => pair_unit (hh z)) (fun z =>
    pair_hermitian (hh z)) hs e
  exact he

theorem radR_cont (m : ℕ) (ha : Continuous α) (hy : Continuous y) :
    Continuous (fun z => radR m (α z) (y z)) :=
  matrix_continuous m (continuous_ofReal.comp ha) (continuous_ofReal.comp hy)

theorem pair_cont (ha : Continuous α) (hy : Continuous y)
    (h : ∀ z, |y z| < α z) : Continuous (fun z => metricPair m (α z) (y z)) := by
  have hs (z : X) := (abs_nonneg _).trans_lt (h z)
  have hr := radR_cont m ha hy
  have hv := hr.matrix_elem (0,0) (0,0)
  refine (hv.inv₀ (fun z => vacuum_nonzero (rad_unit m (h z)))).smul (hr.mul ?_)
  apply continuous_matrix
  intro i j
  by_cases e : i.swap = j
  · have hw (k : Fin (m+1)) : Continuous (fun z => (den m (α z) k.val : ℂ)⁻¹) :=
      (Complex.continuous_ofReal.comp (den_cont ha hs m k.val)).inv₀
        (fun z => Complex.ofReal_ne_zero.mpr (den_pos (M:=m) (k:=k.val) (hs z) (by omega)).ne')
    simp only [flipD,Matrix.of_apply,e,ite_true]
    exact (hw i.1).mul (hw i.2)
  simp only [flipD,Matrix.of_apply,e,ite_false]
  exact continuous_const

#print axioms pair_zero
#print axioms pair_pos
#print axioms radR_cont
#print axioms pair_cont
end XXZ.AnnalsGibbs.Product.Sine
end