import StringsIX.MuIXDerivative
import StringsIX.FlipIXLimit

noncomputable section
namespace XXZ.StringsIX.TraceLimit
open Complex Filter Metric
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 900000
variable {n k m : ℕ} {x y d C B r q p : ℝ} {t : ℂ} {f : ℂ → ℂ}
variable {Z A : ℕ → ℂ → ℂ}
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Gibbs Gibbs.Bond Gibbs.Bond.Energy
open Product Centered Centered.Cluster Finset Matrix 
open XXZ.StringsIX.Resonance.Model XXZ.Step61.Site.Fusion.Spin.Pass
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open scoped Matrix.Norms.L2Operator
variable {b z Δ ε γ : ℝ} {P Q : ChainOp} {ι : Bool}
open SeriesEnd
variable {U : (k : ℕ) → Physical (k+1)} {δ : ℝ}


theorem local_derivative
    (hr : LocalReturns (freeExponent b z Δ) U B δ)
    (hB : 0 < B) (hd : 0 < δ)
    (hc : BergamaschiChen (linkTemperature b z Δ))
    {s : ℕ → ℕ → ℕ} {l : ℕ → ℕ}
    (hs : ∀ k, Tendsto (s k) atTop atTop) (hl : Tendsto l atTop atTop) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t =>
        ∑ k ∈ range (l n), mean (freeExponent t z Δ (s k n)) (middle U k (s k n))) b)
      atTop (𝓝 (iteratedDeriv m (fun t =>
        ∑' k, bulkMean (freeExponent t z Δ) (translates false U) k) b)) := by
  have hp := cutConstant_pos (16*Bond.size b z Δ)
  have ha := hr.translates (free_self b z Δ) hB.le hp (xxz_cut le_rfl) false
  obtain ⟨ε,d,C,h⟩ := links hc
  obtain ⟨η,a,hi,hs'⟩ := h.shrink hd
  exact hi.middle_derivative ha (by positivity) hs' hs hl m

theorem finite_mu {c : XXZ.StringsIX.Resonance.Model} (h : c.strip) (a : Bool)
    (hc : BergamaschiChen (linkTemperature b z Δ)) (m : ℕ) :
    Tendsto (fun n => iteratedDeriv m (fun t => c.finiteMu a t z Δ n) b)
      atTop (𝓝 (iteratedDeriv m (fun t => c.mu a t z Δ) b)) := by
  obtain ⟨T,γ,hT,hg,ha⟩ := uniform_returns h false a b z Δ
  let s := fun k n : ℕ => n+(k+1)+n
  have hs : ∀ k, Tendsto (s k) atTop atTop := fun k =>
    tendsto_atTop_mono (f := fun n => n) (fun n => by dsimp [s]; omega) tendsto_id
  have hv := local_derivative ha.self_of_nhds hT hg hc hs (l:=id) tendsto_id m
  have he (k n : ℕ) (t : ℝ) :
      c.paddingMean a t z Δ k n =
        mean (freeExponent t z Δ (s k n)) (middle (c.localOps false a) k (s k n)) := by
    unfold paddingMean central middle
    rw [translated_array, dif_pos (show k < s k n by dsimp [s]; omega)]
    dsimp [s]
    congr 3 <;> omega
  unfold mu localSeries finiteMu
  simp only [he,translated_array]
  exact hv

#print axioms local_derivative
#print axioms finite_mu
end XXZ.StringsIX.TraceLimit
end
