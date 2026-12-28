import AnnalsGibbs.EndpointLocal
import AnnalsGibbs.CollapseMean
import AnnalsGibbs.ReorderPairCompact

/-! Combine the scalar quotient estimates with the compactness argument
of ReorderPairCompact. The compact parameter of the Gibbs state is
independent of that of the local matrices. The only state assumptions
are those in Inversion.Reorder.Free.
-/
noncomputable section
namespace XXZ.AnnalsGibbs.Product.ScalarQuotient
open Matrix Filter Real
open scoped Topology Matrix.Norms.L2Operator
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open PassNorm
set_option maxHeartbeats 1100000

variable {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
  {M : ℕ} {b : Bool} {a x y : X → ℝ} {ρ : Z → State} {C : ℝ}

theorem scalar_ne_point (m : ℕ) (b : Bool) (a y : ℝ) {x : ℝ} (hx : x ≠ 0) :
    Spin.scalar m (anisotropy a) (point m b a x y) ≠ 0 := by
  have hi : (anisotropy a).re = 0 := by simp [anisotropy]
  have hv := Admissible.real_ne m b a y hx
  exact mul_ne_zero (sinh_off (by simp [hi,hv])) (sinh_off hv)

/-- At each centre use the norm bound from Admissible.local_U and the
normalized mean square estimate in CollapseMean. -/
theorem joint_free_decay (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) (s : X × Z) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ᶠ u in 𝓝 s, ∀ n r (i j : Coord (M+1)),
      let A := entry (M+1) (anisotropy (a u.1)) (point (M+1) b (a u.1) (x u.1) (y u.1))
        (order r n) i j
      freeNorm (ρ u.2) A + freeNorm (ρ u.2) Aᴴ ≤ B * exp (-γ*n) := by
  have hη : Continuous fun z => anisotropy (a z) := by unfold anisotropy; fun_prop
  have hv : Continuous fun z => point (M+1) b (a z) (x z) (y z) := by
    unfold point anisotropy
    fun_prop
  obtain ⟨R,e,hm,hf,he,hn⟩ := hρ.refresh s.2
  obtain ⟨H,hH⟩ := Admissible.local_U ha hx hy h hne s.1
  obtain ⟨B,γ,_,hγ,hs⟩ := actual_meanSq (h s.1) (hne s.1)
  exact local_free_decay (s:=s) (ρ:=fun u => ρ u.2)
    (η:=fun u => anisotropy (a u.1)) (v:=fun u => point (M+1) b (a u.1) (x u.1) (y u.1))
    (hη.comp continuous_fst).continuousAt (hv.comp continuous_fst).continuousAt
    (scalar_ne_point _ _ _ _ (hne s.1))
    (fun n => ((hρ.continuous n).comp continuous_snd).continuousAt)
    hρ.pos (fun u => hρ.cut u.2) hm hf he hn (uniform_entry hH.self_of_nhds) hγ hs

/-- The same constants work for every spectral point, every Gibbs
parameter, both orders, and both the observable and its adjoint. -/
theorem compact_free_decay [CompactSpace X] [CompactSpace Z]
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y)
    (h : ∀ z, Admissible (M+1) b (a z) (y z)) (hne : ∀ z, x z ≠ 0)
    (hρ : Inversion.Reorder.Free ρ C) :
    ∃ B γ : ℝ, 0 < B ∧ 0 < γ ∧ ∀ z t n r (i j : Coord (M+1)),
      let A := entry (M+1) (anisotropy (a z)) (point (M+1) b (a z) (x z) (y z)) (order r n) i j
      freeNorm (ρ t) A + freeNorm (ρ t) Aᴴ ≤ B * exp (-γ*n) := by
  have hlocal := joint_free_decay ha hx hy h hne hρ
  obtain ⟨B,γ,hB,hγ,hP⟩ := Inversion.Reorder.compact_constants
    (P:=fun (u : X × Z) B γ => ∀ n r (i j : Coord (M+1)),
      let A := entry (M+1) (anisotropy (a u.1)) (point (M+1) b (a u.1) (x u.1) (y u.1))
        (order r n) i j
      freeNorm (ρ u.2) A + freeNorm (ρ u.2) Aᴴ ≤ B * exp (-γ*n))
    (fun _ _ _ _ _ hB hB' hγ h n r i j =>
      (h n r i j).trans (mul_le_mul hB' (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hγ) (Nat.cast_nonneg _)))
        (exp_pos _).le (hB.le.trans hB'))) hlocal
  exact ⟨B,γ,hB,hγ,fun z t => hP (z,t)⟩

#print axioms scalar_ne_point
#print axioms joint_free_decay
#print axioms compact_free_decay
end XXZ.AnnalsGibbs.Product.ScalarQuotient
end
