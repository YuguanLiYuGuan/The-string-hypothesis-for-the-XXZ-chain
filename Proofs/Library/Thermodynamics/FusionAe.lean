import XXZ.PhaseFourFusionExceptional
import XXZ.PhaseFourFusionRelations

/-! Almost-everywhere relations (11) on a common subsequence for every
integer segment. Translation invariance is needed even for negative starts. -/
noncomputable section
open Filter Real MeasureTheory
open scoped Topology
namespace XXZ.Step70.Fusion
open Angles
attribute [local instance] period
variable {F : ℕ → CircleAngle → Data} {u : ℕ → ℝ} {x a : ℝ}

def blown (F : ℕ → CircleAngle → Data) (u : ℕ → ℝ) (n : ℕ) (i j : ℤ) :=
  {θ | Allowed (score (u n) θ) i j ∧ ¬(F n θ).Good (1/64) i j}

structure Invariant (F : ℕ → CircleAngle → Data) (u : ℕ → ℝ) : Prop where
  measurable : ∀ n i j, MeasurableSet (blown F u n i j)
  equal : ∀ n i j, volume (blown F u n i j) = volume (blown F u n 0 (j-i))

def Realizes (F : ℕ → CircleAngle → Data) (x a : ℝ) : Prop :=
  ∀ᵐ θ ∂(volume : Measure CircleAngle), Rates (fun n => F n θ) (score a θ) (field x a θ)

theorem Invariant.negligible_at (h : Invariant F u) (hi : Irrational a)
    (hu : ∀ n, Irrational (u n)) (hl : Tendsto u atTop (𝓝 a)) (hx : 1 < cosh x)
    (hr : Realizes F x a) (i j : ℤ) :
    Tendsto (fun n => volume.real (blown F u n i j)) atTop (𝓝 0) := by
  by_cases hij : i < j
  swap
  · simpa [blown,Allowed,hij] using
      (tendsto_const_nhds (x:=(0:ℝ)) : Tendsto (fun _ : ℕ => 0) atTop _)
  have hb (n b : ℕ) : failures F (score ∘ u) (fun _ => 1/64) (j-i) n b =
      blown F u n b (b+(j-i)) := rfl
  have ht (n b : ℕ) :
      volume (failures F (score ∘ u) (fun _ => 1/64) (j-i) n b) =
      volume (failures F (score ∘ u) (fun _ => 1/64) (j-i) n 0) := by
    rw [hb,hb,h.equal n b,add_sub_cancel_left,Nat.cast_zero,zero_add]
  apply Tendsto.congr' _ (negligible hi hu hl hx (sub_pos.mpr hij)
    (fun n b => by rw [hb]; exact h.measurable _ _ _) ht hr)
  filter_upwards with n
  rw [hb,Nat.cast_zero,zero_add,Measure.real,Measure.real,h.equal n i]

theorem shift_extract (h : Invariant F u) (hi : Irrational a)
    (hu : ∀ n, Irrational (u n)) (hl : Tendsto u atTop (𝓝 a)) (hx : 1 < cosh x)
    (hr : Realizes F x a)
    {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    ∃ φ : ℕ → ℕ, Tendsto φ atTop atTop ∧ ∀ᵐ θ ∂(volume : Measure CircleAngle),
      Relations (score a θ) (field x a θ)
        (L (fun n => F n θ) (ψ ∘ φ)) (R (fun n => F n θ) (ψ ∘ φ)) := by
  obtain ⟨φ,hφ,hb⟩ := extract (μ:=volume) (B:=fun n i j => blown F u (ψ n) i j)
    (fun i j => (h.negligible_at hi hu hl hx hr i j).comp hψ)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hb,hr] with θ hθ hR
  apply relations hR (hψ.comp hφ)
  intro i j ha
  have hl' (k : ℤ) : Tendsto (fun n => score (u (ψ (φ n))) θ k) atTop (𝓝 (score a θ k)) :=
    (score_continuous θ k).continuousAt.tendsto.comp (hl.comp (hψ.comp hφ))
  filter_upwards [hθ i j,allowed_stable hl' ha] with n hn he using
    of_not_not (fun h => hn ⟨he,h⟩)

end XXZ.Step70.Fusion
end
