import AnnalsGibbs.PassMean

/-! Pointwise and compact estimates for Proposition 3.2.
The operator expansions and bounds are inputs. -/
noncomputable section
open Filter Real Set
open scoped Topology Classical
namespace XXZ.AnnalsGibbs.Inversion

variable {ι H : ℕ → Type} [∀ L, Fintype (ι L)]
  [∀ L, NormedAddCommGroup (H L)] [∀ L, InnerProductSpace ℂ (H L)]
  {p : ∀ L, ι L → ℝ} {v : ∀ L, ι L → H L}
  {U : Set ℂ} {N : ℕ} {A B γ : ℝ}

def Control (p : ∀ L, ι L → ℝ) (f : ∀ L, ι L → ℂ → ℂ)
    (U : Set ℂ) (γ : ℝ) : Prop :=
  0 < γ ∧ (∃ C : ℝ, ∀ᶠ L in atTop, ∀ z ∈ U,
      ∑ i, p L i * ‖f L i z‖ ≤ C * exp (-γ * L)) ∧
    ∀ K ⊆ U, IsCompact K →
      Tendsto (fun L => bad (p L) (f L) K (exp (-(γ/2)*L))) atTop (𝓝 0)

theorem of_expansion {f : ∀ L, ι L → ℂ → ℂ}
    (hu : IsOpen U) (hp : ∀ L i, 0 ≤ p L i) (hs : ∀ L, ∑ i, p L i = 1)
    (hv : ∀ L i, ‖v L i‖ = 1) (ha : 0 ≤ A) (hb : 0 ≤ B) (hg : 0 < γ)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (f L i) U)
    (he : ∀ᶠ L in atTop, ∀ z ∈ U, Expansion (p L) (v L) (fun i => f L i z)
      N A (B * (((L:ℝ)+1)*exp (-γ * L)))) :
    Control p f U (γ/2) := by
  have hm : ∀ᶠ L in atTop, ∀ z ∈ U, ∑ i, p L i * ‖f L i z‖ ≤
      (N * (A * B) * (1+2/γ)) * exp (-(γ/2) * L) := by
    filter_upwards [he] with L hl
    intro z hz
    refine (expansion_mean (hp L) (hs L) (hv L) ha (by positivity) (hl z hz)).trans ?_
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (absorb hg L)
      (show 0 ≤ (N:ℝ) * (A * B) by positivity)
  exact ⟨half_pos hg, ⟨_,hm⟩, fun K hku hk =>
    uniform_in_probability hk hu hku p f (half_pos hg) hp hf hm⟩

theorem last_level {X P : ∀ L, ι L → ℂ → ℂ} {C T : ℝ}
    (hu : IsOpen U) (hp : ∀ L i, 0 ≤ p L i)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (hx : Control p X U γ)
    (hc : ∀ᶠ L in atTop, ∀ z ∈ U, ∀ i, ‖P L i z‖ ≤ C ∧
      ∃ ω r : ℂ, ‖ω‖ = 1 ∧ ‖r‖ ≤ T ∧
        P L i z = (1+ω*X L i z)*(1+r*(ω*X L i z))) :
    Control p (fun L i z => P L i z - 1) U γ := by
  obtain ⟨hg,⟨M,hm⟩,_⟩ := hx
  let a := max (2+C+3*T) 0
  have ha : 0 ≤ a := le_max_right _ _
  have he : ∀ᶠ L in atTop, ∀ z ∈ U, ∑ i, p L i * ‖P L i z-1‖ ≤
      (a*M)*exp (-γ * L) := by
    filter_upwards [hc, hm] with L hc' hm'
    intro z hz
    rw [mul_assoc a]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hm' z hz) ha)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hc₁,ω,r,hw,hr,hc₂⟩ := hc' z hz i
    rw [mul_left_comm a]
    exact mul_le_mul_of_nonneg_left ((cycle_estimate hc₂ hw hc₁ hr).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (hp L i)
  refine ⟨hg,⟨_,he⟩,?_⟩
  intro K hku hk
  refine uniform_in_probability hk hu hku p (fun L i z => P L i z - 1) hg hp ?_ he
  filter_upwards [hf] with L hl
  exact fun i => (hl i).sub (differentiableOn_const _)

end XXZ.AnnalsGibbs.Inversion
end
