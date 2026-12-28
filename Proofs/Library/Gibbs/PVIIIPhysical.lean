import AnnalsGibbs.PVIIIWidth
import AnnalsGibbs.EModelVII

/-! Return to the spectral variable ζ and the physical Hamiltonian.
The longitudinal-field shift cancels exactly from the probability. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
open Complex Matrix Finset Filter
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open Step61.Site.Fusion.Spin.MetricForm.Line
open WithLp
open Product.PassNorm Product.ScalarQuotient
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000

variable {α φ δ : ℝ} {m : ℕ → ℕ} {M : ℕ} {b : Bool} {K U : Set ℂ}

def physicalEnergy (α φ J h : ℝ) (B : Ends.Bases m) (L : ℕ) (i : Sector L (m L)) :=
  -(J/2) * energy α φ (liftVector (B L i)) + h*((m L:ℝ)-L/2)

def probabilityH (α φ J h β : ℝ) (B : Ends.Bases m) (L : ℕ) :=
  boltzmann (fun i => -β * physicalEnergy α φ J h B L i)

theorem probabilityH_eq (α φ J h β : ℝ) (B : Ends.Bases m) :
    probabilityH α φ J h β B = prob α φ (-J*β/2) B := by
  funext L
  rw [probabilityH,prob,← boltzmann_shift _ (β*h*((m L:ℝ)-L/2))]
  congr 1
  funext i
  unfold physicalEnergy
  ring

theorem physical_action {B : Ends.Bases m} {τ : Ends.Values m}
    (hr : Realization α φ B τ) {J : ℝ} (hJ : J ≠ 0) (h : ℝ) :
    ∀ᶠ L in atTop, ∀ i,
      hamiltonian J h 0 0 (Real.cos α) φ true L *ᵥ (liftVector (B L i)).ofLp =
        (physicalEnergy α φ J h B L i : ℂ) • (liftVector (B L i)).ofLp := by
  filter_upwards [hr.2.1] with L hL i
  exact actual_action J h 0 0 (Real.cos α) φ true hJ (B L) i _ (by simpa using hL i)

def start (M : ℕ) (α : ℝ) (ζ : ℂ) := (ζ - (M+2:ℂ)*anisotropy α)/2

def domain (b : Bool) (δ : ℝ) := {ζ : ℂ | ζ.re ≠ 0 ∧ |ζ.im - phase b| < δ}

theorem start_continuous (M : ℕ) (α : ℝ) : Continuous (start M α) := by
  unfold start
  fun_prop

theorem in_strip (M : ℕ) (α : ℝ) {ζ : ℂ} :
    start M α ζ ∈ strip M b α δ ↔ ζ ∈ domain b δ := by
  have he : (start M α ζ).re = ζ.re / 2 := by simp [start,anisotropy]
  have hi : height M b α (start M α ζ) = ζ.im - phase b := by
    simp [height,start,anisotropy]
    ring
  simp [strip,domain,he,hi]

theorem pullback {ι : ℕ → Type} [∀ L, Fintype (ι L)]
    {p : ∀ L, ι L → ℝ} {f : ∀ L, ι L → ℂ → ℂ} {γ : ℝ}
    {g : ℂ → ℂ} (hg : Continuous g) (h : Control p f U γ) :
    Control p (fun L i z => f L i (g z)) (g ⁻¹' U) γ := by
  obtain ⟨hγ,⟨A,hA⟩,hK⟩ := h
  refine ⟨hγ,⟨A,hA.mono (fun L hL _ hz => hL _ hz)⟩,?_⟩
  intro K hku hk
  have ht := hK (g '' K) (Set.image_subset_iff.mpr hku) (hk.image hg)
  have he (L : ℕ) (t : ℝ) :
      bad (p L) (f L) (g '' K) t = bad (p L) (fun i z => f L i (g z)) K t := by
    classical
    unfold bad
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨_,⟨z,hz,rfl⟩,h⟩
      exact ⟨z,hz,h⟩
    rintro ⟨z,hz,h⟩
    exact ⟨g z,⟨z,hz,rfl⟩,h⟩
  simpa only [he] using ht

#print axioms probabilityH_eq
#print axioms physical_action
#print axioms in_strip
#print axioms pullback
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Twisted
end
