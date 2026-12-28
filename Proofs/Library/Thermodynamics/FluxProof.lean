import XXZ.PhaseFourFluxPass

/-! Relate an increasing extraction of true determinant windows to
the finite sum (15). None of the constants in the final bound depend
on the number of retained species or the fixed compact interval. -/
noncomputable section
open Filter Real Set MeasureTheory Metric
open scoped Topology BoundedContinuousFunction
namespace XXZ.Step70.Volume.Slice
open Angles
variable {l M : ℝ} {n : ℕ → ℕ} {S T : ℕ → Finset ℝ} {μ ν : Measure ℝ}

variable {α C : ℝ} {k : ℕ} {R : ℕ → DetRow} {τ : ℕ → Measure ℝ}
  {Y : ℕ → ℕ → Finset ℝ}
open scoped BigOperators

open Finset
variable {q b p a : ℕ → ℕ} {x : ∀ i, Fin (q i) → ℝ}
  {w : ∀ i, Window (n i) (q i) (b i) (p i) (a i)}
  {κ : Type*} [Fintype κ] {d A B M₁ : ℝ} {P : ℕ}

/-- The fixed-window part of (15) with actual coefficients and row samples.
A and C are independent of the chosen finite prefix. -/
theorem Rows.determinant (h : Rows l M C k n (ordinaryRow α) Y τ) (hk : 0 < k)
    (hα : α ∈ Ioo (0:ℝ) 1) (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hn : Tendsto n atTop atTop) (hd : 0 < d)
    (hf : ∀ j ε, 0 < ε → ∀ᶠ i in atTop, Fits k (ordinaryRow α) w Y x κ α d B M₁ P j ε i)
    (hA : 2 ≤ A) (hB : A ≤ B)
    (e f : ∀ i, Fin (2*q i) ≃ Fin (q i) × Bool)
    (J : ∀ i, Matrix (Fin (n i + n i)) (Fin (n i + n i)) ℂ)
    (hc : ∀ᶠ i in atTop, Conditions (n i) (b i) A B (both x e f i)
      (J i) (w i).sourceMatrix (w i).targetMatrix)
    (hg : ∀ᶠ i in atTop, (w i).Geometry A B)
    (hp : ∀ᶠ i in atTop, ∀ j, (w i).γ j ≠ 0) :
    let β := 1-retainedMass (ordinaryRow α) τ
    Tendsto (fun i => (b i:ℝ)/n i) atTop (𝓝 β) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      |log ‖(J i).det‖ / (n i:ℝ)^2 - windowIntegral α (ordinaryRow α) τ| ≤
        (24*A+heightCost A+24*A*(8+20*C)+5*omittedBound C)*detOmega β + δ := by
  intro β
  have hu : ∀ᶠ i in atTop, Indexed n k (ordinaryRow α) Y x i ∧
      q i = ∑ j ∈ range k, (ordinaryRow α j).len * (Y j i).card := by
    filter_upwards [hf 0 1 one_pos] with i hi
    obtain ⟨c,r,_,hr,_⟩ := hi
    exact ⟨⟨_,_,_,w i,c,r,hr⟩,r.size⟩
  have hI := h.centers hk (hu.mono fun _ => And.left)
  have hb := h.omitted hn (fun i => (w i).count) (hu.mono fun _ => And.right)
  have hβ : β ∈ Icc (0:ℝ) 1 := by
    refine isClosed_Icc.mem_of_tendsto hb ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    have hn' : 0 < (n i:ℝ) := by exact_mod_cast hi
    exact ⟨by positivity,(div_le_one hn').mpr (by exact_mod_cast
      (show b i ≤ n i by have := (w i).count;omega))⟩
  exact ⟨hb,fun δ hδ => hI.window hα hC hρ hβ hb hn hA hB e f w J hc hg hp
    (mul_nonneg (by norm_num) (omittedBound_nonneg hC))
    (h.priced hk hα hC hρ hn hd hf hb) hδ⟩

end XXZ.Step70.Volume.Slice
end
