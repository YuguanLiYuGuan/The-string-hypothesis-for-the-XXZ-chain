import AFOIrrLocal

/-! A common subsequence for every row and both equations.
Postcomposition by the two scalar nonlinearities is continuous for the compact-open topology. -/
noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical
namespace XXZ.AnnalsGibbs.TBA.Plane

namespace IrrCompact

variable {α b z C : ℝ} {w Y R : ℕ → ℕ → ℝ →ᵇ ℝ}

theorem subsequence (hL : IsLen α ⊤)
    (hb : ∀ n i, ‖w n i‖ ≤ C ∧ ‖Y n i‖ ≤ C ∧ ‖R n i‖ ≤ C)
    (ha : ∀ t δ, 0 < δ → ∀ᶠ n in atTop, App α b z t δ C (w n) (Y n) (R n)) :
    ∃ (φ : ℕ → ℕ) (W U V : ℕ → ℝ →ᵇ ℝ), StrictMono φ ∧
      (∀ t, RSol α ⊤ b z t W U V) ∧
      (∀ i, 1 ≤ i → ConvOnCompacts (fun n => w (φ n) i) (W i)) ∧
      (∀ i, ConvOnCompacts (fun n => R (φ n) i) (V i)) ∧
      (∀ i, 1 ≤ i → ConvOnCompacts (fun n => KB α ⊤ (R (φ n)) i) (KB α ⊤ V i)) := by
  obtain ⟨f, p, hp, hf⟩ := extract hL (B := Y) (fun n i => (hb n i).2.1)
  obtain ⟨g, q, hq, hg⟩ := extract hL (B := fun n => R (p n)) (fun n i => (hb (p n) i).2.2)
  let φ := p ∘ q
  have hφ : StrictMono φ := hp.comp hq
  have hA := fun t δ (hδ : 0 < δ) => hφ.tendsto_atTop.eventually (ha t δ hδ)
  have hF (i : ℕ) (hi : 1 ≤ i) :
      Tendsto (fun n => (KB α ⊤ (Y (φ n)) i).toContinuousMap) atTop (𝓝 (f (i-1))) := by
    cases i with
    | zero => omega
    | succ i => exact (hf i).comp hq.tendsto_atTop
  have hG (i : ℕ) (hi : 1 ≤ i) :
      Tendsto (fun n => (KB α ⊤ (R (φ n)) i).toContinuousMap) atTop (𝓝 (g (i-1))) := by
    cases i with
    | zero => omega
    | succ i => exact hg i
  have hw : ∀ i, ∃ W, 1 ≤ i → ConvOnCompacts (fun n => w (φ n) i) W := by
    intro i
    by_cases hi : 1 ≤ i
    · obtain ⟨W, hW⟩ := of_approx ((hF i hi).add_const (inA α (ampl α b) i).toContinuousMap)
        (F := fun n => w (φ n) i) (fun n => (hb (φ n) i).1)
        (fun δ hδ => (hA i δ hδ).mono fun n hn x =>
          ((w (φ n) i - (KB α ⊤ (Y (φ n)) i + inA α (ampl α b) i)).norm_coe_le_norm x).trans
            (hn.w_eq i hi le_rfl))
      exact ⟨W, fun _ => hW⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose W hW using hw
  have hu : ∀ i, ∃ U, ConvOnCompacts (fun n => Y (φ n) i) U := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hA 0 1 one_pos] with n hn
      exact congrArg BoundedContinuousFunction.toContinuousMap hn.Y0.symm
    · let P : C(ℝ,ℝ) := ⟨_, continuous_phi (wt_wt α i z)⟩
      have ht := ((ContinuousMap.continuous_postcomp P (X := ℝ)).tendsto _).comp (hW i hi)
      exact of_approx ht (F := fun n => Y (φ n) i) (fun n => (hb (φ n) i).2.1)
        (fun δ hδ => (hA i δ hδ).mono fun _ hn => hn.phi_eq i hi le_rfl)
  choose U hU using hu
  have hv : ∀ i, ∃ V, ConvOnCompacts (fun n => R (φ n) i) V := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [hA 0 1 one_pos] with n hn
      exact congrArg BoundedContinuousFunction.toContinuousMap hn.R0.symm
    · let P : C(ℝ,ℝ) := ⟨_, continuous_fl (wt_wt α i z)⟩
      have ht := ((ContinuousMap.continuous_postcomp P (X := ℝ)).tendsto _).comp (hW i hi)
      have ht' := ht.mul ((hG i hi).add_const (inA α 1 i).toContinuousMap)
      exact of_approx ht' (F := fun n => R (φ n) i) (fun n => (hb (φ n) i).2.2)
        (fun δ hδ => (hA i δ hδ).mono fun _ hn => hn.R_eq i hi le_rfl)
  choose V hV using hv
  refine ⟨φ,W,U,V,hφ, close_equations (w := fun n => w (φ n)) (Y := fun n => Y (φ n))
    (R := fun n => R (φ n)) (fun n i => hb (φ n) i) hA hW hU hV, hW, hV, ?_⟩
  intro i hi
  have e : (KB α ⊤ V i).toContinuousMap = g (i-1) := by
    ext x
    exact tendsto_nhds_unique (pass_KB (α := α) (B := fun n => R (φ n))
      (fun n j => (hb (φ n) j).2.2) hV i x)
      (((continuous_eval_const x : Continuous (fun f : C(ℝ,ℝ) => f x)).tendsto _).comp (hG i hi))
  unfold ConvOnCompacts
  rw [e]
  exact hG i hi

#print axioms subsequence
end IrrCompact
end XXZ.AnnalsGibbs.TBA.Plane
end
