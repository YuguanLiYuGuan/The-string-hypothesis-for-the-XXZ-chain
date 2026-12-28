import AnnalsGibbs.NormEdgeFinal
import AnnalsGibbs.ReorderCycle

/-! Proposition 3.2. Uniformity for the equal dimensions of the last
level follows from the interior weights alone. The bound on r follows
from a continuous ratio with a non-vanishing denominator on the same
compact parameter set. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder
open Filter
open scoped Matrix.Norms.L2Operator Topology
open Step61.Site.Fusion Step61.Site.Fusion.Spin.MetricForm.Line
open Product.PassNorm
set_option maxHeartbeats 1000000
variable {M : ℕ} {b : Bool} {T : Type} [TopologicalSpace T] [CompactSpace T]
  {α w y : T → ℝ}
  {d : T → Data (M+1) (M+1)}
  {I : ℕ → Type} [∀ L, Fintype (I L)]
  {p : ∀ L, I L → ℝ} {x : ∀ L, I L → State L}
  {X P : ∀ L, I L → ℂ → ℂ} {ω : ∀ L, I L → ℂ}
  {U : Set ℂ} {u : U → T} {a c : T → ℂ} {γ : ℝ}

theorem cycle_interior (hd : Data.Family d)
    (hg : ∀ t, (d t).g = Spin.scalar (M+1) (d t).η (d t).v)
    (ha : Continuous α) (hw : Continuous w) (hy : Continuous y)
    (h : ∀ t, Admissible (M+1) b (α t) (y t)) (hne : ∀ t, w t ≠ 0)
    (hη : ∀ t, (d t).η = anisotropy (α t))
    (hv : ∀ t, (d t).v = point (M+1) b (α t) (w t) (y t))
    (ho : IsOpen U) (hu : Continuous u)
    (hn : Continuous a) (hm : Continuous c) (hz : ∀ t, c t ≠ 0)
    (hp : ∀ L i, 0 ≤ p L i) (hx : ∀ L i, ‖x L i‖ = 1)
    (hω : ∀ L i, ω L i ^ 2 = 1) (hX : Control p X U γ)
    (hc : ∀ᶠ L in atTop, ∀ i, ContinuousOn (X L i) U)
    (hf : ∀ᶠ L in atTop, ∀ i, DifferentiableOn ℂ (P L i) U)
    (he : ∀ᶠ L in atTop, ∀ i, Dense {z : U |
      (d (u z)).Cycle (x L i) (P L i z) (X L i z) (ω L i) (a (u z) / c (u z))}) :
    Control p (fun L i z => P L i z - 1) U γ := by
  have hi (t) : Product.ScalarQuotient.Interior (M+1) (d t).η := by
    rw [hη]
    exact Product.Recovery.interior_nonzero (h t).positive
  obtain ⟨C,hC,hr⟩ := Interior.ratio_bound hd hi
  obtain ⟨H,_,hb⟩ := uniform_U (M:=M) (η:=fun t => anisotropy (α t))
    (v:=fun t => point (M+1) b (α t) (w t) (y t)) (Admissible.local_U ha hw hy h hne)
  have Hpair (t) (L : ℕ) (σ : Equiv.Perm (Fin L)) :
      ∀ i j, ‖(d t).pair σ i j‖ ≤ C * H := by
    refine Interior.norm_pair_of_U (hi t) (hg t) σ ?_ hC (hr t)
    rw [hη,hv]
    exact hb t L σ
  have hratio : Continuous (fun t => a t / c t) := hn.div hm hz
  obtain ⟨R,hR⟩ := isCompact_univ.exists_bound_of_continuousOn hratio.continuousOn
  exact cycle_control hd (fun t L => Hpair t L Fin.revPerm) (fun t L => Hpair t L 1)
    ho hu (hratio.comp hu) (fun z => hR (u z) (Set.mem_univ _)) hp hx hω hX hc hf he

#print axioms cycle_interior
end XXZ.AnnalsGibbs.Inversion.Reorder
end
