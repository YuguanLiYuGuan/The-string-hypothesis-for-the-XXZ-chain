import XXZ.PhaseFourTrackCount
import XXZ.PhaseFourFluxBasis
import XXZ.PhaseFourGAngleWeakFinal
import XXZ.PhaseFourSiteJacWindow
import XXZ.PhaseFourSmoothPhysical

/-! The selected minor and the observation are made on the same
sequence of characters, with one fixed global exponential bound. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Contour Contour.Extension Step33 Volume Volume.Slice
variable {l M C α γ : ℝ} {k : ℕ} {β : ℕ → ℝ}
  {N q b : ℕ → ℕ} {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {s : ∀ n, Step65.Physical.Data n (β n)} {E : ∀ n, Finset (Word n)} {S : CentreSets}

variable {A B F c H L : ℝ} {Y : ℕ → ℕ → Finset ℝ} {τ : ℕ → Measure ℝ}
  {W : ∀ i, Word (N i)}

def discrepancy (A C : ℝ) := 24*A+heightCost A+24*A*(8+20*C)+5*omittedBound C

theorem Packed.evaluate
    (h : Rows l M C k N (ordinaryRow α) Y τ)
    (v : ∀ i, Packed hα hi (s (N i)) (W i) (fun j => Y j i) k l M c F H)
    (hn : Tendsto N atTop atTop) (hβ : Tendsto β atTop (𝓝 α))
    (hC : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C)
    (hk : 0 < k) (hl : 0 < l) (hm : l < M)
    (he : ∀ j < k, Tendsto (fun i => ((Y j i).card:ℝ)/N i) atTop (𝓝 (targetRow α l M j)))
    (hA : 2 ≤ A) (hB : A ≤ B) (hD : rankBound (ordinaryRow α) k ≤ B)
    (hu : ∀ᶠ n in atTop, Smooth.UniformRows hα hi k l M (β n) L n)
    (hz : ∀ᶠ n in atTop, Smooth.WindowConclusion (a := β n) hα hi n k
      (omittedBound C + 1) A B F c l M L) :
    retainedMass (ordinaryRow α) τ = targetMass α k l M ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      |(s (N i)).logRate (W i) - windowIntegral α (ordinaryRow α) τ| ≤
      discrepancy A C * detOmega (1-retainedMass (ordinaryRow α) τ) + δ := by
  have hm' := rowSum_limit (f:=fun i j => (Y j i).card) he
  have hr := tendsto_nhds_unique h.mass hm'
  refine ⟨hr,?_⟩
  have hq : Tendsto (fun i => ((v i).q:ℝ)/N i) atTop (𝓝 (targetMass α k l M)) := by
    refine hm'.congr (fun i => ?_)
    rw [(v i).layout.size]
    rfl
  have hd : 0 < 1/H := one_div_pos.mpr (v 0).positive
  have hcent := h.centers (X:=fun i => (v i).x) hk
    (Eventually.of_forall (fun i => ⟨_,_,_,(v i).w,_,(v i).layout,rfl⟩))
  have hden := denom_of_centers hcent hα hC hρ (Label (ordinaryRow α) k) hd hn
  have hL := sum_large hn hq (mass_range hα hi hC hρ hk hl hm).1 B
  let J i := Step65.Det.J (Complex.cosh (Step65.Ray.atAngle (β (N i)))) ((s (N i)).w (W i))
  have hcond := (hden.and ((hn.eventually hu).and ((hn.eventually hz).and hL))).mono
    (fun i hh => hh.2.2.1 (v i).actual (v i).witness (v i).upper
      (Smooth.difference hl (v i).actual (v i).witness hh.2.1 (v i).upper)
      (hh.1 _ (v i).label ((v i).layout.angle (β (N i)))
        (by have := (v i).w.count; omega) (v i).spaced (v i).regular.selected (v i).bare)
      hh.2.2.2)
  exact (h.determinant hk hα hC hρ hn hd (Packed.fits v hn hβ hD) hA hB
    (fun i => inputOrder (v i).q) (fun i => (v i).w.enum) J
    (hcond.mono fun _ t => t.1) (hcond.mono fun _ t => t.2.1)
    (hcond.mono fun _ t => t.2.2)).2

end XXZ.Step70.Angles.Potential
end
