import StringsIX.BoundaryInterp
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! §5, derivative in the reference norm. The auxiliary seminorms
are allowed to vary with L and with the nodes. Neither an exchange
of limit and derivative nor control in complex parameter directions
is required. -/
noncomputable section
namespace XXZ.StringsIX.Boundary
open Filter Polynomial Finset
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J] {x : J → ℂ} {D : ℂ[X]} {a : ℂ}
  {ι : ℕ → Type}

theorem interpolate_limit (hx : Function.Injective x) (hn : D.eval a ≠ 0)
    (E : ∀ L, ℂ → Matrix (ι L) (ι L) ℂ)
    (S : ∀ L, Seminorm ℂ (Matrix (ι L) (ι L) ℂ))
    (hs : ∀ᶠ L in atTop, E L a = 0)
    (hp : ∀ᶠ L in atTop, ∀ u v, ∃ f : ℂ[X], f.natDegree < Fintype.card J ∧
      (∀ᶠ z in 𝓝 a, f.eval z = D.eval z * E L z u v) ∧
      ∀ i, f.eval (x i) = D.eval (x i) * E L (x i) u v)
    (he : ∀ i, Tendsto (fun L => S L (E L (x i))) atTop (𝓝 0)) :
    Tendsto (fun L => S L (fun u v => deriv (fun z => E L z u v) a)) atTop (𝓝 0) := by
  have ht : Tendsto (fun L => ∑ i, ‖coefficient x D a i‖ * S L (E L (x i)))
      atTop (𝓝 0) := by
    simpa only [mul_zero,sum_const_zero] using
      tendsto_finsetSum univ (fun i _ => (he i).const_mul ‖coefficient x D a i‖)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
  · exact Eventually.of_forall fun _ => apply_nonneg _ _
  filter_upwards [hs,hp] with L h0 hd
  rw [matrix_derivative hx hn h0 hd]
  simpa only [map_smul_eq_mul] using
    Finset.le_sum_of_subadditive (S L) (map_zero (S L)).le (map_add_le_add (S L))
      univ (fun i => coefficient x D a i • E L (x i))

theorem change_state
    (E : ∀ L, ℂ → Matrix (ι L) (ι L) ℂ)
    (S : ∀ L, Seminorm ℂ (Matrix (ι L) (ι L) ℂ))
    (T : ∀ i : J, ∀ L, Seminorm ℂ (Matrix (ι L) (ι L) ℂ))
    (hc : ∀ i, ∃ C : ℝ, ∀ᶠ L in atTop, ∀ X, S L X ≤ C*T i L X)
    (ht : ∀ i, Tendsto (fun L => T i L (E L (x i))) atTop (𝓝 0)) :
    ∀ i, Tendsto (fun L => S L (E L (x i))) atTop (𝓝 0) := by
  intro i
  obtain ⟨C,h⟩ := hc i
  have h' := (ht i).const_mul C
  rw [mul_zero] at h'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun L => apply_nonneg _ _) (h.mono fun L hL => hL _)

#print axioms interpolate_limit
#print axioms change_state
end XXZ.StringsIX.Boundary
end
