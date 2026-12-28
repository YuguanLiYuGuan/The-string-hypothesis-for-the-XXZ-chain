import StringsIX.ThermoEnsemble

/-! Spin reversal in each sector. Compare the two fixed-sector laws at
the minority population; no continuity of a varying boundary is used. -/
noncomputable section
namespace XXZ.StringsIX.Ensemble
open AnnalsGibbs.Gibbs.Bond Filter Set
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 600000

def fewer (L k : ℕ) : Fin (L+1) :=
  ⟨min k (L-k), Nat.lt_succ_of_le (min_le_of_right_le (Nat.sub_le L k))⟩

theorem minority_limit {m : ℕ → ℕ} {ν : ℝ} (hν : ν ≤ 1/2) (hm : ∀ L, m L ≤ L)
    (h : Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 ν)) :
    Tendsto (fun L => ((fewer L (m L)).val:ℝ)/L) atTop (𝓝 ν) := by
  have h' : Tendsto (fun L => ((L-m L:ℕ):ℝ)/L) atTop (𝓝 (1-ν)) := by
    apply (tendsto_const_nhds.sub h).congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with L hL
    change (1:ℝ) - m L / L = _
    rw [Nat.cast_sub (hm L),sub_div,div_self (by positivity)]
  have hp := h.min h'
  rw [min_eq_left (by linarith : ν ≤ 1-ν)] at hp
  exact hp.congr fun L => by simp only [fewer, Nat.cast_min, min_div_div_right (Nat.cast_nonneg L)]

abbrev Loss := (L : ℕ) → Fin (L+1) → ℝ

def Splice (f g : Loss) (L k : ℕ) :=
  if k ≤ L-k then f L (fewer L k) else g L (fewer L k)

def Vanishes (ν : ℝ) (f : Loss) : Prop :=
  ∀ m : (L : ℕ) → Fin (L+1), Tendsto (fun L => ((m L).val:ℝ)/L) atTop (𝓝 ν) →
    Tendsto (fun L => f L (m L)) atTop (𝓝 0)

theorem spliced (b Δ z gL gR φ : ℝ) (per : Bool) {f g : Loss} {ν : ℝ}
    (hν : ν ≤ 1/2) (hz : HasDerivAt (pressure b Δ) (ν-1/2) z)
    (hf : ∀ L k, f L k ∈ Icc (0:ℝ) 1) (hg : ∀ L k, g L k ∈ Icc (0:ℝ) 1)
    (hu : Vanishes ν f) (hv : Vanishes ν g) :
    Tendsto (fun L => ∑ k ∈ Finset.range (L+1),
      thermalWeights b Δ z gL gR φ per L k * Splice f g L k) atTop (𝓝 0) := by
  have hval (L k : ℕ) : Splice f g L k ∈ Icc (0:ℝ) 1 := by
    unfold Splice
    split <;> first | apply hf | apply hg
  have hseq (m : ℕ → ℕ) (hm : ∀ L, m L ≤ L)
      (h : Tendsto (fun L => (m L:ℝ)/L) atTop (𝓝 (thermalDensity b Δ z))) :
      ∃ _ : ℕ, Tendsto (fun L => Splice f g L (m L)) atTop (𝓝 0) := by
    rw [thermalDensity,hz.deriv,sub_add_cancel] at h
    have h' := minority_limit hν hm h
    have he := (hu _ h').add (hv _ h')
    rw [add_zero] at he
    refine ⟨0,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun L => (hval L _).1) ?_⟩
    intro L
    dsimp only [Splice]
    split
    · exact le_add_of_nonneg_right (hg _ _).1
    exact le_add_of_nonneg_left (hf _ _).1
  obtain ⟨_,h⟩ := thermal_mixture b Δ z gL gR φ per (fun _ => Splice f g)
    (fun _ => hval) hseq
  exact h

#print axioms minority_limit
#print axioms spliced
end XXZ.StringsIX.Ensemble
end
