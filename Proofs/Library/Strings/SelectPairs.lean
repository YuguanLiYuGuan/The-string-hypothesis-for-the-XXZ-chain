import StringsIX.SelectOrdinary
import StringsIX.SelectLift

/-! Open chains. Multiplicity is inherited from polynomial factorization
in the variable φ(w)^2. Each finite index contributes both lifts. Each
missing degree contributes one pair of endpoints. The endpoint terms
cancel for the cylinder and are zero individually on the sphere. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open Finset
variable {M k : ℕ} {F : ℂ → ℂ}

def pairSum (F : ℂ → ℂ) (c : ℂ → ℝ) (u : Fin k → ℂ) (w : ℂ) :=
  ∑ i, (rootKernel F c w (u i) + rootKernel F c w (-u i))

theorem pair_log {w A y : ℂ} {u : Fin k → ℂ} (c : ℂ → ℝ)
    (hA : A ≠ 0) (he : y = A * ∏ i, (F (w-u i) * F (w+u i))) (hy : y ≠ 0) :
    Real.log ‖y‖ = Real.log ‖A‖ + (∑ i, (c (u i) + c (-u i))) + pairSum F c u w := by
  obtain ⟨hn,hlog⟩ := factor_log hA he hy
  rw [hlog,pairSum,add_assoc,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp (hn i)
  rw [log_mul_norm ha hb,rootKernel,rootKernel,sub_neg_eq_add]
  ring

theorem Lifts.potential (h : Lifts F) {q : Fin (M+1) → ℂ} {Q : ℂ → ℂ}
    (hn : Q ≠ 0) (he : ∀ w, Q w = (ordinary q).eval (F w ^ 2)) (c : ℂ → ℝ) :
    let k := (ordinary q).natDegree
    ∃ (u : Fin k → ℂ) (C : ℝ), k ≤ M ∧ 2*k+2*(M-k) = 2*M ∧
      (∀ x, (ordinary q).eval x = (ordinary q).leadingCoeff * ∏ i, (x-F (u i)^2)) ∧
      (∀ w, Q w = (ordinary q).leadingCoeff * ∏ i, (F (w-u i) * F (w+u i))) ∧
      ∀ w, Q w ≠ 0 → Real.log ‖Q w‖ = C + pairSum F c u w := by
  have hp := ordinary_ne (q:=q) (F:=fun w => F w ^ 2) ((funext he) ▸ hn)
  obtain ⟨x,hA,hx⟩ := split_all hp
  choose u hu using fun i => h.onto (x i)
  have hr (z : ℂ) : (ordinary q).eval z = (ordinary q).leadingCoeff * ∏ i, (z-F (u i)^2) := by
    simp only [hx,hu]
  have hfac (w) : Q w = (ordinary q).leadingCoeff * ∏ i, (F (w-u i) * F (w+u i)) := by
    rw [he,hr]
    simp only [h.pair]
  have hd := ordinary_degree q
  refine ⟨u,_,hd,?_,hr,hfac,fun w hw => pair_log c hA (hfac w) hw⟩
  omega

theorem open_expansion (s : ℂ → ℂ) (q : Fin (M+1) → ℂ) (L : ℕ)
    (c τ : ℂ → ℂ) (η : ℂ) (b d : ℝ) (w : ℂ) :
    (Q.openEnds L M s c τ η b d).eval q w = (ordinary q).eval (s (w/2)^2) := by
  rw [ordinary_eval]
  rfl

theorem open_potential (s : ℂ → ℂ) (hl : Lifts (fun w => s (w/2)))
    {q : Fin (M+1) → ℂ} {L : ℕ} {c τ : ℂ → ℂ} {η : ℂ} {b d : ℝ}
    (hn : (Q.openEnds L M s c τ η b d).RealSolution q) (a : ℂ → ℝ) :
    let Q := (Q.openEnds L M s c τ η b d).eval q
    let k := (ordinary q).natDegree
    ∃ (u : Fin k → ℂ) (C : ℝ), k ≤ M ∧ 2*k+2*(M-k) = 2*M ∧
      (∀ x, (ordinary q).eval x = (ordinary q).leadingCoeff * ∏ i, (x-s (u i/2)^2)) ∧
      (∀ w, Q w = (ordinary q).leadingCoeff * ∏ i, (s ((w-u i)/2) * s ((w+u i)/2))) ∧
      ∀ w, Q w ≠ 0 → Real.log ‖Q w‖ = C + pairSum (fun z => s (z/2)) a u w :=
  hl.potential hn.1 (open_expansion s q L c τ η b d) a

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.pair_log
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Lifts.potential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.open_expansion
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.open_potential
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
