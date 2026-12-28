import AnnalsGibbs.TerminalNorm

/-! Proposition 3.2 at s=M+2. The angle is fixed by the root of unity
condition. Spectral parameters and the free-end state range independently
over compact spaces. Coefficients in the row expansion form a finite
family independent of the length.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Terminal
open Matrix Product
open scoped Real
open Step61.Site.Fusion Step61.Site.Fusion.Spin.Pass
open Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm
set_option maxHeartbeats 1100000

variable {X Z : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Z] [CompactSpace Z]
  {M q : ℕ} {b : Bool} {α C : ℝ} {x y : X → ℝ} {ρ : Z → Product.State}

theorem compact_row_decay (ha : (M+2:ℝ)*α = q*π)
    (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b α (y z)) (hne : ∀ z, x z ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ z t n r (i j : Fin (M+1)),
      let v := point (M+1) b α (x z) (y z)
      let A := ((Complex.sinh v)^n)⁻¹ • row M (anisotropy α) (v+anisotropy α) (order r n) i j
      freeNorm (ρ t) A + freeNorm (ρ t) Aᴴ ≤ B * Real.exp (-γ*n) := by
  by_cases hX : Nonempty X
  swap
  · exact ⟨1,1,one_pos,one_pos,fun z => False.elim (hX ⟨z⟩)⟩
  let z₀ : X := Classical.choice hX
  have hp : ScalarQuotient.Interior (M+1) (anisotropy α) := Recovery.interior_nonzero (h z₀).positive
  choose c hc using row_expansion ha hp
  let I := ScalarQuotient.Coord (M+1)
  obtain ⟨K,hK⟩ := (Set.finite_range (fun u : Fin (M+1) × I => ‖c u.1 u.2‖)).bddAbove
  let H := |K| + 1
  have hH : 0 < H := by unfold H; positivity
  have hcoeff (j : Fin (M+1)) (k : I) : ‖c j k‖ ≤ H :=
    (hK (Set.mem_range_self (j,k))).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))
  have hD : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨ScalarQuotient.offDiagonal M⟩
  obtain ⟨B,γ,hB,hγ,hd⟩ := ScalarQuotient.compact_free_decay
    (a:=fun _ => α) continuous_const hx hy h hne hρ
  refine ⟨2 * (Fintype.card I * (H * B)),γ,by positivity,hγ,?_⟩
  intro z t n r i j
  let v := point (M+1) b α (x z) (y z)
  have hv : v.re ≠ 0 := Admissible.real_ne _ _ _ _ (hne z)
  have hi : (anisotropy α).re = 0 := by simp [anisotropy]
  have hs : Spin.S (anisotropy α) v (M+1) ≠ 0 := sinh_off (by simp [hi,hv])
  have he := hc j v (sinh_off hv) hs n (order r n) i
  have hu := freeNorm_terms (S:=ρ t)
    (fun k => ScalarQuotient.entry (M+1) (anisotropy α) v (order r n) (output i) k)
    (c j) (B:=B * Real.exp (-γ*n)) (by positivity) hH.le (hcoeff j)
    (fun k => hd z t n r (output i) k)
  rw [← he,freeNorm_row,freeNorm_adjoint] at hu
  refine hu.trans_eq ?_
  ring

#print axioms compact_row_decay
end XXZ.AnnalsGibbs.Terminal
end
