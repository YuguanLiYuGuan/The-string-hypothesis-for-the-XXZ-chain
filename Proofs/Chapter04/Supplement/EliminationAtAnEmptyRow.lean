import AFEmpty
import Bridge.StepsAxisCol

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
abbrev emptyK : Fin 0 → ℕ := fun _ => 1
abbrev emptyC : Fin 0 → ℝ := fun _ => 0

abbrev empty_isotropic (z : ℝ) := colT Physical.linear Complex.I_ne_zero z 0

theorem elim_empty_isotropic (z : ℝ) : ∀ᶠ lam in 𝓝 (0 : Fin 0 → ℂ),
    (∀ j, 1 ≤ j → ∀ x : ℝ,
      Tendsto (fun y => (empty_isotropic z) j lam y * (empty_isotropic z) (j+2) lam y / ((empty_isotropic z) 1 lam (y + (j+1:ℕ) * Complex.I) * (empty_isotropic z) 1 lam (y - (j+1:ℕ) * Complex.I)))
        (𝓝[≠] (x:ℂ)) (𝓝 (el phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) j lam x)) ∧
      Tendsto (fun y => (empty_isotropic z) (j+1) lam (y + Complex.I) * (empty_isotropic z) (j+1) lam (y - Complex.I) /
        ((empty_isotropic z) 1 lam (y + (j+1:ℕ) * Complex.I) * (empty_isotropic z) 1 lam (y - (j+1:ℕ) * Complex.I)))
        (𝓝[≠] (x:ℂ)) (𝓝 (1 + el phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) j lam x)) ∧
      el phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ)) ∧
    Elim lineModel (fun D x => GD (redT 0 (empty_isotropic z)) D lam x) (fun j x => dh phiR Complex.I emptyK emptyC z (redT 0 (empty_isotropic z)) j lam x)
      (fun j x => dl phiR Complex.I emptyK emptyC z (redT 0 (empty_isotropic z)) j lam x) (fun j x => RP phiR Complex.I emptyK emptyC j lam x)
      (fun j x => BP phiR Complex.I emptyK emptyC j lam x)
      (Complex.log (LamV phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) lam / LamV phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) 0)) ∧
    LamV phiR Complex.I emptyK emptyC (redT 0 (empty_isotropic z)) 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by

  have F := empty_data Physical.linear Complex.I_ne_zero z 1 phiR
  have h1 := fun {lam} (hl : lam ∈ (univ : Set (Fin 0 → ℂ))) (hS : Column.SmallLam phiR 1 emptyK lam)
      {j} (hj : 1 ≤ j) x => levels F phiR_diff phiR_im one_pos hl hS hj x
  have h2 := F.Lam_zero phiR_diff phiR_im (fun _ => le_rfl) one_pos
  simp only [eta_one] at h1 h2
  filter_upwards [Column.smallLam one_pos (Column.small_R one_pos) emptyK,
    Column.elimination_isotropic F] with lam hS hE
  exact ⟨fun j hj x => h1 (mem_univ lam) hS hj x, hE, h2⟩

#print axioms elim_empty_isotropic

abbrev empty_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) := colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z 0

theorem elim_empty_easyAxis {Δ : ℝ} {hΔ : 1 < Δ} (z : ℝ) : ∀ᶠ lam in 𝓝 (0 : Fin 0 → ℂ),
    (∀ j, 1 ≤ j → ∀ x : ℝ,
      Tendsto (fun y => (empty_easyAxis hΔ z) j lam y * (empty_easyAxis hΔ z) (j+2) lam y /
        ((empty_easyAxis hΔ z) 1 lam (y + (j+1:ℕ) * (Real.arcosh Δ * Complex.I)) * (empty_easyAxis hΔ z) 1 lam (y - (j+1:ℕ) * (Real.arcosh Δ * Complex.I))))
        (𝓝[≠] (x:ℂ)) (𝓝 (el phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) j lam x)) ∧
      Tendsto (fun y => (empty_easyAxis hΔ z) (j+1) lam (y + Real.arcosh Δ * Complex.I) * (empty_easyAxis hΔ z) (j+1) lam (y - Real.arcosh Δ * Complex.I) /
        ((empty_easyAxis hΔ z) 1 lam (y + (j+1:ℕ) * (Real.arcosh Δ * Complex.I)) * (empty_easyAxis hΔ z) 1 lam (y - (j+1:ℕ) * (Real.arcosh Δ * Complex.I))))
        (𝓝[≠] (x:ℂ)) (𝓝 (1 + el phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) j lam x)) ∧
      el phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ)) ∧
    (∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => GD (redT 0 (empty_easyAxis hΔ z)) j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dh phiT (Real.arcosh Δ * Complex.I) emptyK emptyC z (redT 0 (empty_easyAxis hΔ z)) j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dl phiT (Real.arcosh Δ * Complex.I) emptyK emptyC z (redT 0 (empty_easyAxis hΔ z)) j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => RP phiT (Real.arcosh Δ * Complex.I) emptyK emptyC j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => BP phiT (Real.arcosh Δ * Complex.I) emptyK emptyC j lam x) (2 * π)) ∧
    Elim (circleModel Δ hΔ) (fun D => onCirc fun x => GD (redT 0 (empty_easyAxis hΔ z)) D lam x)
      (fun j => onCirc fun x => dh phiT (Real.arcosh Δ * Complex.I) emptyK emptyC z (redT 0 (empty_easyAxis hΔ z)) j lam x)
      (fun j => onCirc fun x => dl phiT (Real.arcosh Δ * Complex.I) emptyK emptyC z (redT 0 (empty_easyAxis hΔ z)) j lam x)
      (fun j => onCirc fun x => RP phiT (Real.arcosh Δ * Complex.I) emptyK emptyC j lam x)
      (fun j => onCirc fun x => BP phiT (Real.arcosh Δ * Complex.I) emptyK emptyC j lam x)
      (Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) lam / LamV phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) 0)) ∧
    LamV phiT (Real.arcosh Δ * Complex.I) emptyK emptyC (redT 0 (empty_easyAxis hΔ z)) 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by

  have ht := Real.arcosh_pos hΔ
  have F := empty_data (Physical.sin (Real.arcosh Δ)) (trig_ne ht) z (Real.arcosh Δ) phiT
  have hp (lam : Fin 0 → ℂ) (D : ℕ) (hD : 1 ≤ D) (y : ℂ) :
      empty_easyAxis hΔ z D lam (y + 2 * π) = empty_easyAxis hΔ z D lam y :=
    (thermal_zero _ _ z hD _ _).1.trans (thermal_zero _ _ z hD _ _).1.symm
  filter_upwards [Column.smallLam ht (Column.small_T ht) emptyK,
    Column.elimination_easyAxis hΔ F fun lam _ => hp lam] with lam hS hE
  exact ⟨fun j hj x => levels F phiT_diff phiT_im ht (mem_univ lam) hS hj x, hE.1, hE.2,
    F.Lam_zero phiT_diff phiT_im (fun _ => le_rfl) ht⟩

#print axioms elim_empty_easyAxis

end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
