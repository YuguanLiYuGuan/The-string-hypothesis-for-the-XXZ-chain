import Bridge.CluLink
import StringsIX.MuIXMiddle

/-! Thermal/03_gibbs.tex, lines 127–145. A common bound on the XXZ
links gives a neighbourhood in both real variables. The deletion
estimate works for every local matrix, independently of its charge. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Original
open Filter Gibbs Gibbs.Bond Gibbs.Centered Gibbs.Centered.Cluster Product
open XXZ.StringsIX.Resonance.Model
open scoped Topology Matrix.Norms.L2Operator

/-- A fixed normalization of all links is valid as both the coupling
and the field vary in a neighbourhood of the given real point. -/
theorem gibbs_real_links (b z Δ : ℝ) :
    ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z),
      LinkChain (linkTemperature b z Δ) (freeExponent w.1 w.2 Δ) := by
  have hc : Continuous (fun w : ℝ × ℝ => pairBound w.1 Δ + 2 * |w.2|) := by
    unfold pairBound
    fun_prop
  have ht : pairBound b Δ + 2 * |z| < linkTemperature b z Δ := by
    unfold linkTemperature
    linarith
  exact ((hc.tendsto (b,z)).eventually (gt_mem_nhds ht)).mono fun _ h =>
    free_links (linkTemperature_pos b z Δ) h.le

/-- Uniform comparison to the infinite-volume expectation, with no
restriction on the local spin matrices or their translates. -/
theorem gibbs_real_one_point (b z Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z),
      let H := freeExponent w.1 w.2 Δ
      ∀ (r : Bool) (X : (k : ℕ) → Physical (k+1)),
        OnePoint H (translates r X) (bulkMean H (translates r X)) C γ := by
  obtain ⟨c,γ,κ,μ,τ,hc,hγ,hκ,hμ,hτ,_,hp⟩ :=
    TBA.Bridge.Clu.bergamaschiChen _ (linkTemperature_pos b z Δ)
  let D := max 2 (κ * (1+c))
  let δ := min (μ * Real.log 2) (γ * τ)
  have hD : 2 ≤ D := le_max_left ..
  have hδ : 0 < δ := lt_min (mul_pos hμ (Real.log_pos (by norm_num))) (mul_pos hγ hτ)
  refine ⟨max 1 (Cluster.cost D δ),δ/2,le_max_left ..,half_pos hδ,?_⟩
  filter_upwards [gibbs_real_links b z Δ] with w hw
  dsimp only
  intro r X
  have hdel := prefix_deletion (hp _ hw) hD (marginal_decay hc hγ hκ hμ hτ)
  obtain ⟨a,ha⟩ := hdel.one (by linarith : 0 ≤ D) hδ r X
  rw [bulk_unique (half_pos hδ) (translates_inserted r X) ha]
  exact ha

/-- The shorter of the two exterior intervals has length at least l
exactly when k+2*l < n. The local matrix acts on k+1 sites. -/
theorem gibbs_real_bulk (b z Δ : ℝ) :
    ∃ C γ : ℝ, 1 ≤ C ∧ 0 < γ ∧ ∀ᶠ w : ℝ × ℝ in 𝓝 (b,z),
      ∀ X : (k : ℕ) → Physical (k+1), ∀ n k l : ℕ, k+2*l < n →
        ‖mean (freeExponent w.1 w.2 Δ n) (XXZ.StringsIX.TraceLimit.middle X k n) -
          bulkMean (freeExponent w.1 w.2 Δ) (translates false X) k‖ ≤
            C^(k+2) * ‖X k‖ * Real.exp (-γ*l) := by
  obtain ⟨C,γ,hC,hγ,h⟩ := gibbs_real_one_point b z Δ
  refine ⟨C,γ,hC,hγ,?_⟩
  filter_upwards [h] with w hw X n k l hl
  have hk : k < n := by omega
  rw [← (XXZ.StringsIX.TraceLimit.middle_place (U:=X) hk (freeExponent w.1 w.2 Δ)).2,
    XXZ.StringsIX.TraceLimit.middle,dite_eq_left hk]
  exact hw false X n k l ⟨(n-k-1)/2,by omega⟩ (by dsimp; omega) (by dsimp; omega)

#print axioms gibbs_real_links
#print axioms gibbs_real_one_point
#print axioms gibbs_real_bulk

end XXZ.AnnalsGibbs.Original
end
