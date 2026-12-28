import XXZ.PhaseThreeValuationPrefix
import XXZ.PhaseThreeWallMatchPhysical

/-! The cumulative bound at all fixed levels of the half-filled chain.
The increment is the actual difference of the two generic orders, not
the difference of two lower bounds. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Step42
open WallMatch Step37 Step33 Step22 Arithmetic Step61.Fixed

theorem depth_ge (h n : ℕ) : orderBound h (2*n) n ≤ depth n h := by
  apply depth_lower _ (half_factor h n)
  obtain ⟨p,hp,hp'⟩ := half_factor_nonzero h n
  exact ⟨p,hp,fun q hq => by simpa only [specialized,one_mul] using hp' q hq⟩

theorem prefix_half : Prefix increment := by
  refine prefix_of_lower (fun h n => orderBound h (2*n) n)
    (fun h _ n => depth_ge h n) (fun j hj => ?_)
  have ht : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => n) (fun n=> by omega) tendsto_id
  have hf : Tendsto (fun n : ℕ => (n:ℝ)/(↑(2*n:ℕ):ℝ)) atTop (𝓝 (1/2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have he : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
    push_cast
    field_simp
  exact orderBound_limit (occ:=id) _ hj ht (Eventually.of_forall fun n => by dsimp;omega) hf

theorem degree_of_loss (hl : Loss increment) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (M n:ℝ) ≤ (C_M+ε)*dimR n*n^2 :=
  hl.degree prefix_half ε he

theorem angle_of_loss (hl : Loss increment) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      0.00000000075 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) :=
  hl.angle prefix_half

end XXZ.Step42
