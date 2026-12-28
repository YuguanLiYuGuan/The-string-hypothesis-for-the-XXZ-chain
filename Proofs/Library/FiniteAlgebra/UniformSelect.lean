import XXZ.PhaseThreeUniformOverlap
import XXZ.PhaseThreeLinkSelect

/-! Use PhaseThreeLinkSelect's central window with a single set of
integer inputs valid on the full real parameter range of §6. -/

noncomputable section
open Matrix Finset Filter Real
namespace XXZ.Step61.Fixed
open Step33 Step34 Step37

theorem eventually_uniform_select :
    ∀ᶠ n : ℕ in atTop,
      ∀ w : WindowWords n, (∀ b i, initial (w b i)) →
      ∃ (k : ℕ → ℕ) (e : ∀ b : ↥(centralWindow n),
          Fin (k b.val) → Fin b.val.centralBinom → ℤ),
        (∀ b ∈ centralWindow n, (1 - relativeLoss n) * b.centralBinom ≤ (k b : ℝ)) ∧
        (∀ b, LinearIndependent ℝ (fun i => realVector (e b i))) ∧
        (∀ b i, UniformInput (combination (w b) (e b i))) := by
  classical
  filter_upwards [Uniform.selection] with n ht
  intro w hw
  have hs (b : ↥(centralWindow n)) :
      ∃ k : ℕ, (1 - relativeLoss n) * b.val.centralBinom ≤ (k : ℝ) ∧
        ∃ e : Fin k → Fin b.val.centralBinom → ℤ,
          LinearIndependent ℝ (fun i => realVector (e i)) ∧
          (∀ i, UniformInput (combination (w b) (e i))) := by
    have hb := (mem_filter.mp b.property).2.2
    obtain ⟨k, e, hk, he, ho⟩ := ht (w b) (hw b) hb (Fintype.card_fin _)
    exact ⟨k, hk, e, he, ho⟩
  choose l hl he using hs
  let k (b : ℕ) := if hb : b ∈ centralWindow n then l ⟨b, hb⟩ else 0
  have hk (b : ↥(centralWindow n)) : k b.val = l b := by simp [k, b.property]
  have hu (b : ↥(centralWindow n)) :
      ∃ e : Fin (k b.val) → Fin b.val.centralBinom → ℤ,
        LinearIndependent ℝ (fun i => realVector (e i)) ∧
        (∀ i, UniformInput (combination (w b) (e i))) := by
    rw [hk b]
    exact he b
  choose e hli hgood using hu
  refine ⟨k, e, ?_, hli, hgood⟩
  intro b hb
  simpa only [k, dite_eq_left hb] using hl ⟨b, hb⟩

end XXZ.Step61.Fixed
