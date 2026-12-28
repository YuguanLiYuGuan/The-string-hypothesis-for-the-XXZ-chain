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
section Isotropic
variable {l T : ℝ → ℝ → ℕ → ℝ → ℝ} (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z) (C : Chains (ruleZ model_rational) ν)
include hl hT hν0 hν1 hz


theorem small_isotropicC {j : ℕ} (hj : 1 ≤ j) (e : Bdry) (k : Fin 2) :
    Small (C.law 1 b) (fun L => C.e.r * L)
      (fun L i => posE rational C.e L (rational.Q (C.r L i)) j ∩ rational.centres e)
      (rationalCoord k) := by
  let Y := ratChart k
  let S := fun L i => posE rational C.e L (rational.Q (C.r L i)) j
  let H := (fun n => C.e.h id (fun _ => 1) Complex.I n)
  let F := (rowsR C)
  have hn : Tendsto (fun L => C.e.r * L) atTop atTop := tendsto_id.const_mul_atTop' C.e.r_pos
  have ha : (rowSh 1 j).re = 0 := by simp [rowSh]
  have he (i : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = j+1 ∨ i = j+2*1) :
      Y.Edges (C.law 1 b) (fun L => C.e.r * L) H (rowSh 1 j) i := by
    have eq : (rational.t : ℂ) * Complex.I = Complex.I := by change ((1:ℝ):ℂ) * Complex.I = _; simp
    have hh := Y.edge_good off_rational Sym.linear C.e (C.law 1 b) i ha
      (rat_ne k (axis_shift hj (t := 1) one_pos i hi)) (rat_cont k)
    rw [eq] at hh
    exact hh
  have cap : Y.FusedCaps (fun L => C.e.r * L) F (rowSh 1 j) :=
    fun i j hij => cap_R C Y i j hij ha
  have hg := ordinary_good hn cap hj (show 1 ≤ (1:ℕ) from le_rfl)
    (he 0 (by omega)) (he 1 (by omega)) (he (j+1) (by omega)) (he (j+2*1) (by omega))
    (fun _ _ _ hx => close_isotropicC hl hT hν0 hν1 hz C hx hj)
  obtain ⟨-, -, -, hF, -⟩ := data_isotropicC hl hT hν0 hν1 hz C
  rw [← rat_y k]
  apply small (S := S) (T := fun n i => QuotientTerms.ordinary (H n) (F n i) j 1)
    (a := (rowSh 1 j)) hn (rat_window k e) hg
  · intro n i x hx hx'
    rw [QuotientTerms.ordinary_ratio]
    exact (avail_line (hF n i) hj hx').1 hx
  · simp only [QuotientTerms.ordinary_ratio]
    exact fun _ _ huv hx => imaginary_isotropicC hl hT hν0 hν1 hz C huv hx hj

#print axioms small_isotropicC
end Isotropic

section EasyAxis
variable {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → Circ → ℝ}
  (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
  (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1/2)
  (hz : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (ν - 1 / 2) z) (C : Chains (ruleZ (model_trigonometric hΔ)) ν)
include hΔ hl hT hν0 hν1 hz


theorem small_easyAxisC {j : ℕ} (hj : 1 ≤ j) (e : Bdry) (k : Fin 3) :
    Small (C.law Δ b) (fun L => C.e.r * L)
      (fun L i => posE (trigonometric Δ) C.e L ((trigonometric Δ).Q (C.r L i)) j ∩ (trigonometric Δ).centres e)
      (circleCoord k) := by
  let Y := circChart k
  let S := fun L i => posE (trigonometric Δ) C.e L ((trigonometric Δ).Q (C.r L i)) j
  let H := (fun n => C.e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) n)
  let F := (rowsC hΔ C)
  have hn : Tendsto (fun L => C.e.r * L) atTop atTop := tendsto_id.const_mul_atTop' C.e.r_pos
  have ha : (rowSh (Real.arcosh Δ) j).re = 0 := by simp [rowSh]
  have he (i : ℕ) (hi : i = 0 ∨ i = 1 ∨ i = j+1 ∨ i = j+2*1) :
      Y.Edges (C.law Δ b) (fun L => C.e.r * L) H (rowSh (Real.arcosh Δ) j) i := by
    exact Y.edge_good (off_trigonometric Δ) Sym.sin C.e (C.law Δ b) i ha
      (circ_ne k (axis_shift hj (Real.arcosh_pos hΔ) i hi)) (circ_cont k)
  have cap : Y.FusedCaps (fun L => C.e.r * L) F (rowSh (Real.arcosh Δ) j) :=
    fun i j hij => cap_C hΔ C Y i j hij ha
  have hg := ordinary_good hn cap hj (show 1 ≤ (1:ℕ) from le_rfl)
    (he 0 (by omega)) (he 1 (by omega)) (he (j+1) (by omega)) (he (j+2*1) (by omega))
    (fun _ _ _ hx => close_easyAxisC hΔ hl hT hν0 hν1 hz C hx hj)
  obtain ⟨-, -, -, hF, -⟩ := data_easyAxisC hΔ hl hT hν0 hν1 hz C
  rw [← circ_y k]
  apply small (S := S) (T := fun n i => QuotientTerms.ordinary (H n) (F n i) j 1)
    (a := (rowSh (Real.arcosh Δ) j)) hn (circ_window k Δ e) hg
  · intro n i x hx hx'
    rw [QuotientTerms.ordinary_ratio]
    exact (avail_circ (hF n i) hj hx').1 hx
  · simp only [QuotientTerms.ordinary_ratio]
    exact fun _ _ huv hx => imaginary_easyAxisC hΔ hl hT hν0 hν1 hz C huv hx hj

#print axioms small_easyAxisC
end EasyAxis


end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
