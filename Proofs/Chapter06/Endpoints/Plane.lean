import AFZJoin
import AFZPerChains
import AFZPerCharts
import AFZOpEdge
import AFZShift
import AFZInvLaw
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
open Lines LinesAxis Lim Axis Seg Asg Plane EndChart
open XXZ.AnnalsGibbs.TBA.Inv XXZ.AnnalsGibbs.TBA.Trunc
open Gibbs.Bond (pressure)
open scoped LogQuad
set_option linter.ambiguousOpen false

section PlaneRows
variable {α : ℝ} {Λ : ℕ∞} {K : Lines.Rule (π*α)} {b z ν : ℝ}
  (hν0 : 0 < ν) (hν1 : ν ≤ 1/2) (hz : HasDerivAt (pressure b (Real.cos (π*α))) (ν - 1/2) z)
  (C : Chains (rulePlane K) ν)
include hν0 hν1 hz

theorem small_ordinaryC (hL : IsLen α Λ) {j : ℕ} (hj : 1 ≤ j)
    (hj' : ((j+1:ℕ):ℕ∞) ≤ Λ) (e : Bdry) (k : Fin 3) :
    Small (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L)
      (fun L i => planeE α C.e L ((hyperbolic α).Q (C.r L i)) (C.e.r*C.m L) j ∩
        (hyperbolic α).centres e) (hyperbolicCoord k) := by
  let Y := planeChart k
  let S := fun L i => planeE α C.e L ((hyperbolic α).Q (C.r L i)) (C.e.r*C.m L) j
  let H := fun n => C.e.h Complex.sinh Complex.cosh ((π*α:ℝ)*Complex.I) n
  let F := rowsP C
  let P := C.law (Real.cos (π*α)) b
  have hn : Tendsto (fun L => C.e.r * L) atTop atTop := tendsto_id.const_mul_atTop' C.e.r_pos
  have ha : (rowTau α j).re = 0 := by simp [rowTau]
  have hle : (j:ℕ∞) ≤ Λ := le_trans (by exact_mod_cast (Nat.le_succ j)) hj'
  have he (i : ℕ) (hi : i = 0 ∨ i = (row α j).v ∨ i = (row α j).u + (row α j).v ∨
      i = (row α j).u + 2*(row α j).v) :
      Y.Edges P (fun L => C.e.r * L) H (rowTau α j) i := by
    exact EndChart.edge_good (R := hyperbolic α) Y (off_hyperbolic α) Sym.sinh C.e P i ha
        (plane_ne k (ordinary_shift hL hj hle i hi)) (plane_cont k)
  have cap : Y.FusedCaps (fun L => C.e.r * L) F (rowTau α j) :=
    fun i j hij => cap_P C Y i j hij ha
  have hg := ordinary_good hn cap (Plane.u_pos α j hj) (Plane.v_pos α j)
    (he _ (Or.inl rfl)) (he _ (Or.inr (Or.inl rfl))) (he _ (Or.inr (Or.inr (Or.inl rfl))))
    (he _ (Or.inr (Or.inr (Or.inr rfl))))
    (fun _ _ _ hx => close_ordinaryC hL hν0 hν1 hz C hx hj hj')
  obtain ⟨-, -, -, hF, -⟩ := data_planeC hL.pos hL.le_half hν0 hν1 hz C
  rw [← plane_y k]
  apply small (S := S) (T := fun n i => QuotientTerms.ordinary (H n) (F n i)
    (row α j).u (row α j).v) (a := rowTau α j) hn (plane_window k α e) hg
  · intro n i x hx hx'
    simp only [QuotientTerms.ordinary_ratio]
    have hr := (reached_iff hL.pos hL.le_half _).2 (hL.eq_len ▸ hj')
    exact (plane_avail C.e n (C.r n i) (hF n i) hL.pos hL.le_half hj hr hx' (C.e.r*C.m n)).1 hx
  · simp only [QuotientTerms.ordinary_ratio]
    exact fun _ _ huv hx => imaginary_ordinaryC hL hν0 hν1 hz C huv hx hj hj'

theorem small_terminalC {J : ℕ} (hJ : Complete α J) {j : ℕ} (hj : Main.Listed α j)
    (d : Bool) (hd : kind α j = lastSp J d) (e : Bdry) (k : Fin 3) :
    Small (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L)
      (fun L i => planeE α C.e L ((hyperbolic α).Q (C.r L i)) (C.e.r*C.m L) j ∩
        (hyperbolic α).centres e) (hyperbolicCoord k) := by
  let Y := planeChart k
  let S := fun L i => planeE α C.e L ((hyperbolic α).Q (C.r L i)) (C.e.r*C.m L) j
  let H := fun n => C.e.h Complex.sinh Complex.cosh ((π*α:ℝ)*Complex.I) n
  let F := rowsP C
  let P := C.law (Real.cos (π*α)) b
  let ω := fun n (_ : Sector n (C.m n)) => signJ α J (C.e.r*C.m n)
  have hw : ∀ n i, ‖ω n i‖ = 1 := by
    intro n i
    have h : ω n i * ω n i = 1 := signJ_sq _ _ _
    rcases mul_self_eq_one_iff.mp h with h|h <;> simp [h]
  have hn : Tendsto (fun L => C.e.r * L) atTop atTop := tendsto_id.const_mul_atTop' C.e.r_pos
  let l := lastTy α J d
  have ha : l.1.re = 0 := by cases d <;> simp [l,lastTy,lastTau,lastTauV]
  have he (i : ℕ) (hi : i = 0 ∨ i = l.2.1 ∨ i = l.2.1 + l.2.2) :
      Y.Edges P (fun L => C.e.r * L) H l.1 i := by
    exact EndChart.edge_good (R := hyperbolic α) Y (off_hyperbolic α) Sym.sinh C.e P i ha
        (plane_ne k (terminal_shift hJ d i hi)) (plane_cont k)
  have cap : Y.FusedCaps (fun L => C.e.r * L) F l.1 :=
    fun i j hij => cap_P C Y i j hij ha
  have hp : 1 ≤ l.2.1 ∧ 1 ≤ l.2.2 := by
    cases d
    · exact ⟨Plane.u_pos α J hJ.one_le,Plane.v_pos α J⟩
    · exact ⟨Plane.v_pos α J, Plane.u_pos α J hJ.one_le⟩
  have hg := terminal_good hn cap hp.1 hp.2
    (he _ (Or.inl rfl)) (he _ (Or.inr (Or.inl rfl))) (he _ (Or.inr (Or.inr rfl))) hw
    (fun _ _ _ hx => close_terminalC hJ hν0 hν1 hz C hx d)
  obtain ⟨-, -, -, hF, -⟩ := data_planeC hJ.pos hJ.le_half hν0 hν1 hz C
  rw [← plane_y k]
  apply small (S := S) (T := fun n i => QuotientTerms.terminal (ω n i) (F n i)
    l.2.1 l.2.2) (a := l.1) hn (plane_window k α e) hg
  · intro n i x hx hx'
    simp only [QuotientTerms.terminal_ratio]
    have eq := (kind_avail C.e n (C.r n i) (hF n i) hJ hj hx').1 hx
    rw [hd,psiS_last] at eq
    exact eq
  · simp only [QuotientTerms.terminal_ratio]
    exact fun _ _ huv hx => imaginary_terminalC hJ hν0 hν1 hz C huv hx d

theorem small_rationalC {J : ℕ} (hJ : Complete α J) {j : ℕ} (hj : Main.Listed α j)
    (e : Bdry) (k : Fin 3) :
    Small (C.law (Real.cos (π*α)) b) (fun L => C.e.r * L)
      (fun L i => planeE α C.e L ((hyperbolic α).Q (C.r L i)) (C.e.r*C.m L) j ∩
        (hyperbolic α).centres e) (hyperbolicCoord k) := by
  by_cases hlt : j < J
  · exact small_ordinaryC hν0 hν1 hz C hJ.isLen hj.1 (by exact_mod_cast hlt) e k
  by_cases hr : Reached α j
  · have h := (reached_le hJ).mp hr
    refine small_terminalC hν0 hν1 hz C hJ hj false ?_ e k
    rw [kind, ite_eq_left hr, show j = J by omega]; rfl
  · refine small_terminalC hν0 hν1 hz C hJ hj true ?_ e k
    have h := (reached_le hJ).mp hj.2
    have ht := mt (reached_le hJ).mpr hr
    rw [kind, ite_eq_right hr, show j-1 = J by omega]; rfl

end PlaneRows
#print axioms small_ordinaryC
#print axioms small_terminalC
#print axioms small_rationalC

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
