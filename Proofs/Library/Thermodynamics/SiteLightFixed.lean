import XXZ.PhaseFourSiteLightCover
import XXZ.PhaseFourSiteLightCauchy

/-! Step 70, §1.1. From a geometric bound on a sum of analytic
functions to one simultaneous choice of exceptional columns. The
sets of retained columns are independent of the spectral point. -/
noncomputable section
open Real Metric Filter Finset
open scoped Topology
namespace XXZ.Step70.Fusion.Band
variable {W : ℕ → Type} [∀ n, Fintype (W n)]
  {A : ℕ → ℤ → ℂ → Prop} {F : ∀ n, ℕ → ℤ → ℂ → W n → ℂ}

def LocalEstimate (A : ℕ → ℤ → ℂ → Prop) (F : ∀ n, ℕ → ℤ → ℂ → W n → ℂ) : Prop :=
  ∀ (z : ℂ) (i : ℤ) (M : ℕ), A M i z → ∃ C r R : ℝ,
    0≤C ∧ 0≤r ∧ r<1 ∧ 0<R ∧ ∀ᶠ n in atTop,
      (∀ l, DifferentiableOn ℂ (fun w => F n M i w l) (closedBall z R)) ∧
      ∀ w ∈ sphere z R, (∑ l, ‖F n M i w l‖) ≤ C*r^(2*n/(3*(M+1)))*2^(2*n)

theorem LocalEstimate.disk (h : LocalEstimate A F) (hD : ∀ n, Fintype.card (W n)=n.centralBinom)
    {z : ℂ} {M : ℕ} {i : ℤ} (hz : A M i z) :
    ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ δ : ℝ, 0<δ → ∀ᶠ n in atTop,
      ∃ E : Finset (W n), (E.card:ℝ) ≤ δ*((Fintype.card (W n):ℝ)*exp (-√(n:ℝ))) ∧
        ∀ r, r ∉ E → ∀ w ∈ closedBall z R, ‖F n M i w r‖ ≤ exp (-c*n) := by
  obtain ⟨C,r,R,hC,hr,hr',hR,he⟩ := h z i M hz
  obtain ⟨c,hc,hcost⟩ := absorb hC hr hr' (show 0<3*(M+1) by omega)
  have hh : 0<c/3 := by positivity
  refine ⟨R/2,c/3,half_pos hR,hh,?_⟩
  intro δ hd
  filter_upwards [he,hcost,eventual_cost hh hd] with n hn h₁ h₂
  refine markov_disk n hh hR (fun r w => F n M i w r)
    (finite_majorant hR hn.1 ?_) h₂
  intro w hw
  rw [show 3*(c/3)=c by ring,hD]
  exact (hn.2 w hw).trans h₁

theorem LocalEstimate.select (h : LocalEstimate A F) (hD : ∀ n, Fintype.card (W n)=n.centralBinom) :
    ∃ E : ∀ n, Finset (W n),
      (∀ n, ((E n).card:ℝ) ≤ (Fintype.card (W n):ℝ)*exp (-√(n:ℝ))) ∧
      ∀ r : ∀ n, W n, (∀ᶠ n in atTop, r n ∉ E n) →
        ∀ (z : ℂ) (i : ℤ) (M : ℕ), A M i z →
          ∃ R c : ℝ, 0<R ∧ 0<c ∧ ∀ᶠ n in atTop, ∀ w ∈ closedBall z R,
            ‖F n M i w (r n)‖ ≤ exp (-c*n) :=
  countable_disks (budget:=fun n => (Fintype.card (W n):ℝ)*exp (-√(n:ℝ)))
    (fun _ => by positivity) A F (fun _ _ _ hz => h.disk hD hz)

end XXZ.Step70.Fusion.Band
end
