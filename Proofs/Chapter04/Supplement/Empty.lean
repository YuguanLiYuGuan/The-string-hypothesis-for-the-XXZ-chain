import AFLog

/- annals_final 4.4. Work on a single displacement neighbourhood for all
   D and all spectral points including the edge of the strip. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open AxisPair ExtraAxis
open Column (el GD dh dl RP BP LamV resid ChainData FusionData Elim onCirc phiR_diff phiR_im phiT_diff phiT_im)
open Raw (phiR phiT)
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1300000
variable {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {c : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

open XXZ.Bethe
variable {W : Q.Weights}

/-- With no pairs the actual eigenvalues are constant in the spectral
parameter. No division by the vanishing total number of sites. -/
theorem thermal_zero (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ)
    {D : ℕ} (hD : 1 ≤ D) (lam : Fin 0 → ℂ) (y : ℂ) :
    colT hW hw z 0 D lam y = (chi z D : ℂ) ∧
      redT 0 (colT hW hw z 0) D lam y = (chi z D : ℂ) := by
  obtain ⟨U,F⟩ := fusion_thermal hW hw z 0
  have he : lam = 0 := Subsingleton.elim _ _
  subst lam
  have e : colT hW hw z 0 D 0 y = (chi z D : ℂ) := by simpa using F.vacuum D hD y
  refine ⟨e,?_⟩
  by_cases hd : D = 1
  · simp [redT, hd, chi_one]
  · simpa only [redT,hd,ite_false] using e

theorem empty_data (hW : Physical W) (hw : W.s W.η ≠ 0) (z t : ℝ) (ϕ : ℂ → ℂ) :
    FusionData ϕ t z (fun _ : Fin 0 => 1) (fun _ => 0) Set.univ
      (colT hW hw z 0) (redT 0 (colT hW hw z 0)) := by
  obtain ⟨U,F⟩ := fusion_thermal hW hw z 0
  have h1 := fun {D} (hD : 1 ≤ D) lam y => (thermal_zero hW hw z hD lam y).1
  have h2 := fun {D} (hD : 1 ≤ D) lam y => (thermal_zero hW hw z hD lam y).2
  refine ⟨univ_mem, fun lam _ y => ?_, fun lam _ D hd y => ?_,
    fun lam _ D hd y => ?_, fun lam _ D hd => ?_, fun D hd y => ?_, fun lam _ D hd y _ => ?_⟩
  · simp [h1 le_rfl,chi_one,Column.remP]
  · have h : lam ∈ U := (Subsingleton.elim 0 lam) ▸ mem_of_mem_nhds F.nhds
    have h3 := F.plucker lam h D 1 le_rfl hd y
    have hp : 1 ≤ D := by omega
    have hq : 1 ≤ D+1 := by omega
    have hr : 1 ≤ D-1 := by omega
    simpa only [h1 hp,h1 hq,h1 hr,h1 le_rfl] using h3
  · simp [h1 hd,h2 hd,Column.remP]
  · rw [show redT 0 (colT hW hw z 0) D lam = fun _ => (chi z D : ℂ) from funext (h2 hd lam)]
    exact differentiable_const _
  · simp [h1 hd]
  · have hn : (chi z D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chi_pos z hd).ne'
    simp [h2 hd, div_self hn]

theorem log_empty (hW : Physical W) (hw : W.s W.η ≠ 0) (z t : ℝ) :
    LogStrip t (redT 0 (colT hW hw z 0)) := by
  refine ⟨univ,univ_mem,fun D hd y _ lam _ => ?_⟩
  have hn : (chi z D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (chi_pos z hd).ne'
  have he : ∀ lam y, GD (redT 0 (colT hW hw z 0)) D lam y = 0 := by
    intro l u
    rw [GD,(thermal_zero hW hw z hd _ _).2,(thermal_zero hW hw z hd _ _).2,
      div_self hn,Complex.log_one]
  rw [(thermal_zero hW hw z hd _ _).2]
  refine ⟨hn,?_,by rw [he]; norm_num⟩
  simp only [he]
  exact analyticAt_const

#print axioms thermal_zero
#print axioms empty_data
#print axioms log_empty
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
