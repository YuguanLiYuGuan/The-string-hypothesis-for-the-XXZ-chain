import StringsIX.OppStrictThermal

/-! Same Gibbs law for Proposition 3.2 and the opposite derivative.
The auxiliary Hamiltonian with J = −2 and physical field zero is
used only to specialize the existing compact bounds to coupling b. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp.General
open AnnalsGibbs AnnalsGibbs.Gibbs AnnalsGibbs.Gibbs.Centered
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Matrix Finset Product
set_option maxHeartbeats 1600000
open Gibbs.Bond Filter WithLp AnnalsGibbs.Inversion Q.Generic
open scoped Topology Matrix.Norms.L2Operator InnerProductSpace
variable {c : Model} {b z Δ B C : ℝ}
  {ν gL gR : ℝ} {φ : ℕ → ℝ} {periodic : Bool}
  {m : ℕ → ℕ}
  [∀ L, Nonempty (Sector L (m L))]
  {E : ∀ L, Sector L (m L) → ℝ}
  {V : ∀ L, Inversion.Reorder.Fusion.Selection.Frame L (m L)}

open Prob Inversion.Reorder Inversion.Reorder.Fusion Inversion.Reorder.Fusion.Selection
open Spin.MetricForm Spin.MetricForm.Line Model
variable {f : Ends.Values m} {q : ∀ L, Coeff L (m L)}
variable {M : ℕ} {phaseBit : Bool} {t x y : ℝ}


variable {a g δ : ℝ}

theorem product_control (b : ℝ)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ Twisted.domain phaseBit δ) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Twisted.domain phaseBit δ ∧
      ∃ γ : ℝ, Inversion.Control (law periodic t a g V b).p
        (fun L i ζ => product periodic (M+1) L t a g (Twisted.start M t ζ) (f L i) - 1) U γ := by
  cases periodic
  · obtain ⟨U,ho,h₀,h₁,_,γ,hγ,_⟩ := (Ends.mk t a g).compact_basis (open_levels hn h)
      (-2) 0 b hm hi ht' hp hd K hK hk
    rw [Ends.probabilityH_eq,neg_neg,show 2*b/2=b by ring] at hγ
    exact ⟨U,ho,h₀,h₁,γ,hγ⟩
  obtain ⟨U,ho,h₀,h₁,_,γ,hγ,_⟩ := (Twisted.on_compact_for_basis (periodic_levels hn h)
    (J:=-2) (by norm_num) 0 b hm hi hp hd).2 K hK hk
  rw [Twisted.probabilityH_eq,neg_neg,show 2*b/2=b by ring] at hγ
  exact ⟨U,ho,h₀,h₁,γ,hγ⟩

theorem product_tends (b : ℝ)
    (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed periodic L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase phaseBit) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    {v : ℂ} (hv : v ∈ Twisted.domain phaseBit δ) :
    Vanishing (law periodic t a g V b) (fun L i =>
      product periodic (M+1) L t a g (Twisted.start M t v) (f L i) - 1) := by
  obtain ⟨U,_,hv',_,γ,hγ,⟨C,hC⟩,_⟩ := product_control b hn ht' h hm hi hp hd
    {v} isCompact_singleton (Set.singleton_subset_iff.mpr hv)
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hγ)
  have hc : Tendsto (fun L : ℕ => C * Real.exp (-γ * L)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,neg_mul,mul_zero] using ht.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hc ?_ ?_
  · exact Eventually.of_forall fun _ => sum_nonneg fun i _ =>
      mul_nonneg ((law periodic t a g V b).pos _ i) (norm_nonneg _)
  filter_upwards [hC] with L hL
  exact hL v (hv' rfl)

#print axioms product_control
#print axioms product_tends
end XXZ.StringsIX.Resonance.Opp.General
end
