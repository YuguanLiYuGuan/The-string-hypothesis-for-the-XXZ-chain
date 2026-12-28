import StringsIX.SelectRoots
import StringsIX.SelectLog

/-! The ordinary polynomial used by open chains and by the periodic
rational chain. Its degree can be smaller than the sector number.
The logarithmic identity applies away from the zeros. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Polynomial Finset
variable {M r : ℕ}

def ordinary (q : Fin (M+1) → ℂ) : ℂ[X] := ∑ j, X ^ j.val * C (q j)

theorem ordinary_eval (q : Fin (M+1) → ℂ) (x : ℂ) :
    (ordinary q).eval x = ∑ j, x ^ j.val * q j := by
  simp only [ordinary,eval_finsetSum,eval_mul,eval_pow,eval_X,eval_C]

theorem ordinary_degree (q : Fin (M+1) → ℂ) : (ordinary q).natDegree ≤ M := by
  unfold ordinary
  apply natDegree_sum_le_of_forall_le
  intro j _
  apply natDegree_mul_le.trans
  rw [natDegree_X_pow,natDegree_C,add_zero]
  exact Nat.le_of_lt_succ j.isLt

theorem ordinary_ne {q : Fin (M+1) → ℂ} {F : ℂ → ℂ}
    (h : (fun z => (ordinary q).eval (F z)) ≠ 0) : ordinary q ≠ 0 := by
  intro he
  exact h (funext fun z => by rw [he,eval_zero]; rfl)

theorem factor_log {A y : ℂ} (hA : A ≠ 0) {f : Fin r → ℂ}
    (he : y = A * ∏ i, f i) (hy : y ≠ 0) :
    (∀ i, f i ≠ 0) ∧ Real.log ‖y‖ = Real.log ‖A‖ + ∑ i, Real.log ‖f i‖ := by
  have hp : ∏ i, f i ≠ 0 := (mul_ne_zero_iff.mp (he ▸ hy : A * ∏ i, f i ≠ 0)).2
  have hi (i) := prod_ne_zero_iff.mp hp i (mem_univ i)
  exact ⟨hi,by rw [he,log_mul_norm hA hp,log_prod_norm hi]⟩

def rootKernel (F : ℂ → ℂ) (c : ℂ → ℝ) (w u : ℂ) :=
  Real.log ‖F (w-u)‖ - c u

def planeSource (u : ℂ) := Real.log ((1+‖u‖)/2)

theorem rational_periodic {q : Fin (M+1) → ℂ} {Q : ℂ → ℂ}
    (hn : Q ≠ 0) (he : ∀ w, Q w = (ordinary q).eval (w/2)) :
    let k := (ordinary q).natDegree
    ∃ (u : Fin k → ℂ) (C : ℝ), k ≤ M ∧ k+(M-k) = M ∧
      (∀ w, Q w = (ordinary q).leadingCoeff * ∏ i, ((w-u i)/2)) ∧
      ∀ w, Q w ≠ 0 →
        Real.log ‖Q w‖ = C + ∑ i, rootKernel (fun z => z/2) planeSource w (u i) := by
  have hp := ordinary_ne (q:=q) (F:=fun w => w/2) ((funext he) ▸ hn)
  obtain ⟨x,hA,hx⟩ := split_all hp
  let u := fun i => 2 * x i
  have hfac (w) : Q w = (ordinary q).leadingCoeff * ∏ i, ((w-u i)/2) := by
    rw [he,hx]
    congr 1
    exact prod_congr rfl fun i _ => by unfold u; ring
  have hd := ordinary_degree q
  refine ⟨u,Real.log ‖(ordinary q).leadingCoeff‖ + ∑ i, planeSource (u i),hd,
    Nat.add_sub_of_le hd,hfac,fun w hw => ?_⟩
  rw [(factor_log hA (hfac w) hw).2]
  simp only [rootKernel,sum_sub_distrib]
  ring

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ordinary_eval
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.ordinary_degree
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.factor_log
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.rational_periodic
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
