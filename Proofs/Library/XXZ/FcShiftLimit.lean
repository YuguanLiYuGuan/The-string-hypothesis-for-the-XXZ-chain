import XXZ.FcDifferential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix

/-! Step 37 review §6.2, homogeneous specialization. Compactness is
applied to the entire tuple of unit eigenvectors, so all limiting joint
values are obtained along one and the same subsequence. -/
noncomputable section
open Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Step37

-- Adapted from XXZ/FcSpecialize.lean with independent base parameters.
variable {σ : Type*}
variable {ι κ : Type*} [Fintype ι]

/- Along a convergent sequence of non-vanishing normalized vectors,
the joint values converge as well, by reading one nonzero coordinate. -/
set_option maxHeartbeats 600000 in
private theorem fc_shift_value_limit (B : (σ → ℂ) → κ → Matrix ι ι ℂ)
    (C : σ → ℂ) (c : ℕ → σ → ℂ) (r : ι → ℂ)
    (v : ℕ → ι → ℂ) (w : ℕ → κ → ℂ)
    (hb : ∀ j, ContinuousAt (fun x => B x j) C)
    (hc : Tendsto c atTop (𝓝 C)) (hr : r ≠ 0) (hv : Tendsto v atTop (𝓝 r))
    (he : ∀ m j, B (c m) j *ᵥ v m = w m j • v m) :
    ∃ b : κ → ℂ, Tendsto w atTop (𝓝 b) ∧ ∀ j, B C j *ᵥ r = b j • r := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  change r i ≠ 0 at hi
  let b := fun j => (B C j *ᵥ r) i / r i
  have hm (j : κ) : Tendsto (fun m => B (c m) j *ᵥ v m) atTop (𝓝 (B C j *ᵥ r)) := by
    refine tendsto_pi_nhds.mpr (fun l => ?_)
    simp only [Matrix.mulVec, dotProduct]
    apply tendsto_finsetSum
    intro k _
    have heval : Continuous (fun A : Matrix ι ι ℂ => A l k) := by fun_prop
    have hentry : Tendsto (fun m => B (c m) j l k) atTop (𝓝 (B C j l k)) :=
      (heval.tendsto (B C j)).comp ((hb j).tendsto.comp hc)
    exact hentry.mul (tendsto_pi_nhds.mp hv k)
  have hw : Tendsto w atTop (𝓝 b) := by
    refine tendsto_pi_nhds.mpr (fun j => ?_)
    have hv' := tendsto_pi_nhds.mp hv i
    apply ((tendsto_pi_nhds.mp (hm j) i).div hv' hi).congr'
    filter_upwards [hv'.eventually (eventually_ne_nhds hi)] with m h
    change (B (c m) j *ᵥ v m) i / v m i = w m j
    rw [he, Pi.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ h]
  refine ⟨b,hw,fun j => ?_⟩
  exact tendsto_nhds_unique (hm j) (((tendsto_pi_nhds.mp hw j).smul hv).congr'
    (Eventually.of_forall fun m => (he m j).symm))

/-- Separated joint values over a sequence of fibres stay separated at
the homogeneous point if F is locally injective at every joint value
that occurs there. -/
theorem fc_specialize_shifts
    (F : (κ → ℂ) → κ → ℂ) (B : (σ → ℂ) → κ → Matrix ι ι ℂ)
    (C : σ → ℂ) (c : ℕ → σ → ℂ) (v : ℕ → ι → ι → ℂ) (w : ℕ → ι → κ → ℂ)
    (hb : ∀ j, ContinuousAt (fun x => B x j) C)
    (hc : Tendsto c atTop (𝓝 C)) (hv : ∀ m i, ‖v m i‖ = 1)
    (he : ∀ m i j, B (c m) j *ᵥ v m i = w m i j • v m i)
    (hw : ∀ m, Function.Injective (w m)) (hf : ∀ m i j, F (w m i) = F (w m j))
    (hlocal : ∀ (r : ι → ℂ) (b : κ → ℂ), r ≠ 0 →
      (∀ j, B C j *ᵥ r = b j • r) → ∃ U ∈ 𝓝 b, Set.InjOn F U) :
    ∃ (r : ι → ι → ℂ) (b : ι → κ → ℂ), (∀ i, r i ≠ 0) ∧ Function.Injective b ∧
      ∀ i j, B C j *ᵥ r i = b i j • r i := by
  let S := Set.univ.pi (fun _ : ι => Metric.sphere (0 : ι → ℂ) 1)
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_sphere _ _
  have hvs : ∀ m, v m ∈ S := fun m i _ => by simpa [Metric.mem_sphere] using hv m i
  obtain ⟨r,hr,φ,hφ,ht⟩ := hS.tendsto_subseq hvs
  have hr0 : ∀ i, r i ≠ 0 := by
    intro i e
    have h := hr i (Set.mem_univ i)
    simp [e] at h
  choose b ht' he' using fun i =>
    fc_shift_value_limit B C (c ∘ φ) (r i) (fun m => v (φ m) i) (fun m => w (φ m) i) hb
      (hc.comp hφ.tendsto_atTop) (hr0 i) (tendsto_pi_nhds.mp ht i) (fun m => he (φ m) i)
  refine ⟨r,b,hr0,?_,he'⟩
  intro i j hij
  obtain ⟨U,hU,hu⟩ := hlocal (r i) (b i) (hr0 i) (he' i)
  obtain ⟨m,hi,hj⟩ := ((ht' i).eventually (eventually_mem_set.mpr hU) |>.and
    ((ht' j).eventually (eventually_mem_set.mpr (show U ∈ 𝓝 (b j) by rw [← hij]; exact hU)))).exists
  exact hw (φ m) (hu hi hj (hf (φ m) i j))

end XXZ.Step37

