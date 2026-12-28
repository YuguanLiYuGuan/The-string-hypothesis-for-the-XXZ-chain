import AFOReplace

/-! Physical spin trace before replacement and the derivative after replacement. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Division
open Finset Gibbs Gibbs.Bond Gibbs.Centered Filter
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge.Grid
open scoped Matrix.Norms.L2Operator Topology Real
variable {m : ℕ} {W : Q.Weights} {z Δ : ℝ} {u : ℂ}

theorem replace_limit (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : Coefficient W m u z Δ) (k : ℕ) :
    Tendsto (fun L : ℕ => insertionCoeff W m u z Δ k L -
      (1 / (L : ℂ)) * iteratedDeriv k (observable z Δ (deriv (Steps.passP W m L u) 0)) 0)
      atTop (𝓝 0) := by
  refine (replacement_error hc k).congr' ?_
  obtain ⟨_,_,h⟩ := hc
  obtain ⟨_,_,hk⟩ := h k
  filter_upwards [hk,eventually_ge_atTop 2] with L hL hl
  unfold insertionCoeff
  rw [← replacement_eq hW hw hΔ hl k, ratioCoeff_sub hW hw hΔ hl k _ _ hL.2.2.1]

theorem replace_tendsto (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : Coefficient W m u z Δ) (k : ℕ) {r : ℂ}
    (ht : Tendsto (fun L : ℕ => (1 / (L : ℂ)) * iteratedDeriv k
      (observable z Δ (deriv (Steps.passP W m L u) 0)) 0) atTop (𝓝 r)) :
    Tendsto (insertionCoeff W m u z Δ k) atTop (𝓝 r) := by
  simpa only [sub_add_cancel,zero_add] using (replace_limit hW hw hΔ hc k).add ht

theorem replace_iff (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (hc : Coefficient W m u z Δ) (k : ℕ) (r : ℂ) :
    Tendsto (insertionCoeff W m u z Δ k) atTop (𝓝 r) ↔
      Tendsto (fun L : ℕ => (1 / (L : ℂ)) * iteratedDeriv k
        (observable z Δ (deriv (Steps.passP W m L u) 0)) 0) atTop (𝓝 r) := by
  refine ⟨fun ht => ?_, replace_tendsto hW hw hΔ hc k⟩
  simpa only [sub_sub_cancel, sub_zero] using ht.sub (replace_limit hW hw hΔ hc k)

#print axioms replace_limit
#print axioms replace_tendsto
#print axioms replace_iff
end XXZ.AnnalsGibbs.TBA.Bridge.Division
end
