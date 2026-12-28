import StringsIX.FlipIXReturn
import Mathlib.Analysis.Normed.Group.Tannery

/-! The exact equality of the central sequences does not by itself
prove convergence. Here existence of each bulk limit at one field and
the strip estimate imply absolute summability and a common limit of
the finite sums at opposite fields. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Bond
open Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product Centered Centered.Cluster
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option maxHeartbeats 640000
variable {c : Model} {b z Δ : ℝ} {a : Bool}

def paddingMean (c : Model) (a : Bool) (b z Δ : ℝ) :=
  central (freeExponent b z Δ) (c.array false a)

def finiteMu (c : Model) (a : Bool) (b z Δ : ℝ) (N : ℕ) :=
  ∑ k ∈ range N, c.paddingMean a b z Δ k N

theorem paddingMean_spin (c : Model) (a : Bool) (b z Δ : ℝ) :
    c.paddingMean a b z Δ = c.paddingMean (!a) b (-z) Δ :=
  funext (c.spin_central false a b z Δ)

theorem finiteMu_spin (c : Model) (a : Bool) (b z Δ : ℝ) :
    c.finiteMu a b z Δ = c.finiteMu (!a) b (-z) Δ := by
  funext N
  rw [finiteMu,finiteMu,c.paddingMean_spin a b z Δ]

theorem strip.padding_bound (h : c.strip) (a : Bool) (b z Δ : ℝ) :
    ∃ d : ℕ → ℝ, Summable d ∧ ∀ N k, ‖c.paddingMean a b z Δ k N‖ ≤ d k := by
  obtain ⟨T,δ,hT,hδ,ht⟩ := uniform_returns h false a b z Δ
  let J := 16 * Bond.size b z Δ
  let B := (1+cutConstant J)*T
  have hr := (ht.self_of_nhds).xxz hT.le (J:=J) le_rfl (c.array_inserted false a)
  refine ⟨fun k => B * Real.exp (-δ*k),(geoms hδ B 0).summable,?_⟩
  intro N k
  exact (mean_le_freeNorm (H:=freeExponent b z Δ) (free_self b z Δ (N+(k+1)+N))
    (c.array false a _ k ⟨N,by omega⟩)).trans (hr.decay _ _ _)

theorem limit_padding {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (ht : ∀ k, Tendsto (f k) atTop (𝓝 (g k)))
    (hd : ∃ d : ℕ → ℝ, Summable d ∧ ∀ N k, ‖f k N‖ ≤ d k) :
    Summable (fun k => ‖g k‖) ∧
    Tendsto (fun N => ∑ k ∈ range N, f k N) atTop (𝓝 (∑' k, g k)) := by
  obtain ⟨d,hs,hb⟩ := hd
  have hg (k) : ‖g k‖ ≤ d k :=
    le_of_tendsto (ht k).norm (Eventually.of_forall fun n => hb n k)
  refine ⟨Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hg hs,?_⟩
  let F (N k : ℕ) := if k < N then f k N else 0
  have hF (N : ℕ) : (∑' k, F N k) = ∑ k ∈ range N, f k N := by
    rw [tsum_eq_sum (f:=F N) (s:=range N) (fun k hk => ite_eq_right (mt mem_range.mpr hk))]
    exact sum_congr rfl fun k hk => ite_eq_left (mem_range.mp hk)
  have hp (k) : Tendsto (fun N => F N k) atTop (𝓝 (g k)) := by
    refine (ht k).congr' ?_
    filter_upwards [eventually_gt_atTop k] with N hN
    simp only [F,ite_eq_left hN]
  have hn (N k) : ‖F N k‖ ≤ d k := by
    unfold F
    split
    · exact hb N k
    rw [norm_zero]
    exact (norm_nonneg _).trans (hb N k)
  have hl := tendsto_tsum_of_dominated_convergence (f:=F) hs hp
    (Eventually.of_forall hn)
  exact hl.congr' (Eventually.of_forall hF)

structure ReturnLimit (c : Model) (a : Bool) (b z Δ : ℝ) : Prop where
  terms : ∀ k, Tendsto (c.paddingMean a b z Δ k) atTop (𝓝 (c.localSeries a b z Δ k))
  absolute : Summable (fun k => ‖c.localSeries a b z Δ k‖)
  hasSum : HasSum (c.localSeries a b z Δ) (c.mu a b z Δ)
  finite : Tendsto (c.finiteMu a b z Δ) atTop (𝓝 (c.mu a b z Δ))

theorem ReturnLimit.spin (h : c.ReturnLimit a b z Δ) : c.ReturnLimit (!a) b (-z) Δ := by
  constructor
  · rw [← c.paddingMean_spin a b z Δ,← c.spin_localSeries a b z Δ]
    exact h.terms
  · rw [← c.spin_localSeries a b z Δ]
    exact h.absolute
  · rw [← c.spin_localSeries a b z Δ,← c.spin_mu a b z Δ]
    exact h.hasSum
  rw [← c.finiteMu_spin a b z Δ,← c.spin_mu a b z Δ]
  exact h.finite

theorem strip.returnLimit (h : c.strip)
    (ht : ∀ k, ∃ u, Tendsto (c.paddingMean a b z Δ k) atTop (𝓝 u)) :
    c.ReturnLimit a b z Δ := by
  have hk (k) : Tendsto (c.paddingMean a b z Δ k) atTop (𝓝 (c.localSeries a b z Δ k)) := by
    obtain ⟨u,hu⟩ := ht k
    change Tendsto _ _ (𝓝 (limUnder atTop (c.paddingMean a b z Δ k)))
    rw [hu.limUnder_eq]
    exact hu
  obtain ⟨hs,hl⟩ := limit_padding hk (h.padding_bound a b z Δ)
  exact ⟨hk,hs,hs.of_norm.hasSum,hl⟩

theorem strip.returnLimit_one (h : c.strip) {C γ : ℝ} {f : ℕ → ℂ}
    (hg : 0 < γ) (hp : OnePoint (freeExponent b z Δ) (c.array false a) f C γ) :
    c.ReturnLimit a b z Δ := by
  exact h.returnLimit fun k => ⟨f k,central_tendsto hg (c.array_inserted false a) hp k⟩

theorem strip.returnLimit_local (h : c.strip) (hi : LocalIndistinguishability)
    (a : Bool) (b z Δ : ℝ) : c.ReturnLimit a b z Δ := by
  obtain ⟨C,γ,_,hg,hx⟩ := free_one hi b z Δ
  obtain ⟨f,hf⟩ := hx false (c.localOps false a)
  rw [← c.translated_array] at hf
  exact h.returnLimit_one hg hf

theorem strip.returnLimit_bulk (h : c.strip) (hu : uniformBulk b z Δ) (a : Bool) :
    c.ReturnLimit a b z Δ := by
  obtain ⟨C,γ,_,hg,hx⟩ := hu
  have hf := hx.self_of_nhds.1 (c.localOps false a) (c.local_charge false a)
  rw [← c.translated_array] at hf
  exact h.returnLimit_one hg hf

theorem strip.spin_limits (h : c.strip) (hu : uniformBulk b z Δ) :
    c.ReturnLimit true b z Δ ∧ c.ReturnLimit false b (-z) Δ ∧
      c.mu true b z Δ = c.mu false b (-z) Δ := by
  have ht := h.returnLimit_bulk hu true
  exact ⟨ht,ht.spin,c.mu_s_eq_mu_zero b z Δ⟩

#print axioms XXZ.StringsIX.Resonance.Model.strip.padding_bound
#print axioms XXZ.StringsIX.Resonance.Model.finiteMu_spin
#print axioms XXZ.StringsIX.Resonance.Model.limit_padding
#print axioms XXZ.StringsIX.Resonance.Model.ReturnLimit.spin
#print axioms XXZ.StringsIX.Resonance.Model.strip.returnLimit
#print axioms XXZ.StringsIX.Resonance.Model.strip.returnLimit_one
#print axioms XXZ.StringsIX.Resonance.Model.strip.returnLimit_local
#print axioms XXZ.StringsIX.Resonance.Model.strip.returnLimit_bulk
#print axioms XXZ.StringsIX.Resonance.Model.strip.spin_limits
end XXZ.StringsIX.Resonance.Model
end
