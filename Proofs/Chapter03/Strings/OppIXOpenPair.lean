import StringsIX.ReturnIXPass
import StringsIX.ReturnIXVariation
import AnnalsGibbs.Reorder

/-! The opposite shifts of (K) for two auxiliary spaces of order M.
The site scalar is Spin.scalar M η u = sinh (u+(M+1)η) sinh u.
It stays fixed during differentiation. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 540000

def pair (M L : ℕ) (η u G z : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : DoubleIndex M M) : Product.Physical L :=
  (G^L)⁻¹ • (row M η (u+η+z/4) σ i.1 j.1 * row M η (u-z/4) σ i.2 j.2)

def error (M L : ℕ) (η u G d : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : DoubleIndex M M) : Product.Physical L :=
  derivM (fun z => Opp.pair M L η u G z σ i j) - ((L:ℂ)*d) • Opp.pair M L η u G 0 σ i j

variable {M L : ℕ} {η u G z : ℂ}

theorem pair_zero (M L : ℕ) (η u G : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : DoubleIndex M M) :
    Opp.pair M L η u G 0 σ i j =
      (G^L)⁻¹ • (row M η (u+η) σ i.1 j.1 * row M η u σ i.2 j.2) := by
  rw [Opp.pair,zero_div,add_zero,sub_zero]

theorem pair_data (a : Data M M) (σ : Equiv.Perm (Fin L)) (i j : DoubleIndex M M) :
    Opp.pair M L a.η a.v a.g 0 σ i j = a.pair σ i j :=
  pair_zero _ _ _ _ _ _ _ _

private theorem row_run (η v : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : Fin (M+1)) (x y : Bits L) :
    row M η v σ i j x y =
      Returns.run (fun xy : Model.Letter => block M η v xy.1 xy.2) (Model.letters σ x y) i j := by
  rw [row_entry,Returns.run,Model.letters,List.map_reverse,List.map_ofFn]
  rfl

theorem row_analytic {v : ℂ → ℂ} (hv : AnalyticAt ℂ v z) (η : ℂ)
    (σ : Equiv.Perm (Fin L)) (i j : Fin (M+1)) (x y : Bits L) :
    AnalyticAt ℂ (fun t => row M η (v t) σ i j x y) z := by
  have ha (xy : Model.Letter) (r s : Fin (M+1)) :
      AnalyticAt ℂ (fun t => block M η (v t) xy.1 xy.2 r s) z := by
    simp only [block,Spin.L,Matrix.of_apply,Spin.S]
    fun_prop
  simp only [row_run]
  induction Model.letters σ x y generalizing i j with
  | nil => exact analyticAt_const
  | cons a w ih =>
    simp only [Returns.run_cons,Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun k _ => (ha a i k).mul (ih k j)

theorem pair_analytic (M L : ℕ) (η u G : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : DoubleIndex M M) (x y : Bits L) (z : ℂ) :
    AnalyticAt ℂ (fun t => Opp.pair M L η u G t σ i j x y) z := by
  have ha : AnalyticAt ℂ (fun t => u+η+t/4) z := by fun_prop
  have hb : AnalyticAt ℂ (fun t => u-t/4) z := by fun_prop
  exact analyticAt_const.mul (Finset.analyticAt_fun_sum Finset.univ fun k _ =>
    (row_analytic ha η σ i.1 j.1 x k).mul (row_analytic hb η σ i.2 j.2 k y))

theorem pair_diff (M L : ℕ) (η u G : ℂ) (σ : Equiv.Perm (Fin L))
    (i j : DoubleIndex M M) (x y : Bits L) :
    DifferentiableAt ℂ (fun t => Opp.pair M L η u G t σ i j x y) 0 :=
  (pair_analytic M L η u G σ i j x y 0).differentiableAt

variable {ι : Type} [Fintype ι]

theorem derivM_sum (A : ι → ℂ → Product.Physical L)
    (ha : ∀ i x y, DifferentiableAt ℂ (fun z => A i z x y) 0) :
    derivM (fun z => ∑ i, A i z) = ∑ i, derivM (A i) := by
  ext x y
  simp only [derivM,Matrix.sum_apply]
  exact (HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ => (ha i x y).hasDerivAt)).deriv

theorem derivM_smul_mul (A B : ℂ → Product.Physical L) {k : ℂ → ℂ}
    (hk : DifferentiableAt ℂ k 0)
    (ha : ∀ x y, DifferentiableAt ℂ (fun z => A z x y) 0)
    (hb : ∀ x y, DifferentiableAt ℂ (fun z => B z x y) 0) (x y : Bits L) :
    HasDerivAt (fun z => (k z • (A z * B z)) x y)
      ((deriv k 0 • (A 0 * B 0) + k 0 • (derivM A * B 0 + A 0 * derivM B)) x y) 0 :=
  hk.hasDerivAt.mul (Returns.mul_deriv (A:=A) (B:=B) ha hb x y)

/-- Subtract the bulk contribution of each pass before inserting any
boundary values. The boundary derivative has no length prefactor. -/
theorem center_two (A B X Y : Product.Physical L) (k t d : ℂ) :
    t • (A * B) + k • (X * B + A * Y) - ((2:ℂ)*L*d) • (k • (A * B)) =
      t • (A * B) + k • ((X - ((L:ℂ)*d) • A) * B + A * (Y - ((L:ℂ)*d) • B)) := by
  rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm]
  ext x y
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  ring

#print axioms XXZ.StringsIX.Resonance.Opp.pair_zero
#print axioms XXZ.StringsIX.Resonance.Opp.pair_data
#print axioms XXZ.StringsIX.Resonance.Opp.row_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.pair_analytic
#print axioms XXZ.StringsIX.Resonance.Opp.pair_diff
#print axioms XXZ.StringsIX.Resonance.Opp.derivM_sum
#print axioms XXZ.StringsIX.Resonance.Opp.derivM_smul_mul
#print axioms XXZ.StringsIX.Resonance.Opp.center_two
end XXZ.StringsIX.Resonance.Opp
end
