import StringsIX.GridIXGibbs
import StringsIX.ProbIXPhysical
import StringsIX.SelectFibers

/-! The finite normalized count in a moving rectangle for each of the
four joint spectra. The index sum keeps both branches for open chains
and counts coincidences with their multiplicities. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open TopologicalSpace
open scoped Classical
open ProbIX
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Q.Generic

variable {m : ℕ → ℕ} {μ : Measures m} {hr : RootMass μ}
  {π : ℂ → Point} {ν : FiniteMeasure (OnePoint ℂ)} {w : Prob.Weights (Lines m)}
  {r : ℕ → ℝ}


def hits {Y : Type} [Fintype Y] (π : ℂ → Point) (u : Y → ℂ) (s : Set ℂ) :=
  ∑ j, if π (u j) ∈ π '' s then (1:ℝ) else 0

theorem plane_hits {Y : Type} [Fintype Y] (u : Y → ℂ) (s : Set ℂ) :
    hits planePoint u s = ∑ j, if u j ∈ s then (1:ℝ) else 0 := by
  have hi : Function.Injective planePoint := fun _ _ => Sum.inl.inj
  have he (v : ℂ) : planePoint v ∈ planePoint '' s ↔ v ∈ s := by
    change v ∈ planePoint ⁻¹' (planePoint '' s) ↔ _
    rw [Set.preimage_image_eq _ hi]
  simp_rw [hits,he]

theorem sine_hits {Y : Type} [Fintype Y] (u : Y → ℂ) (s : Set ℂ) :
    hits (project unwind) u s =
      ∑ j, if ∃ z ∈ s, ∃ k : ℤ, u j = z + k*(2*Real.pi) then (1:ℝ) else 0 := by
  have he (v : ℂ) : project unwind v ∈ project unwind '' s ↔
      ∃ z ∈ s, ∃ k : ℤ, v = z + k*(2*Real.pi) := by
    constructor
    · rintro ⟨z,hz,hp⟩
      exact ⟨z,hz,(circular_period _ _).mp hp.symm⟩
    rintro ⟨z,hz,hp⟩
    exact ⟨z,hz,((circular_period _ _).mpr hp).symm⟩
  simp_rw [hits,he]

theorem hits_both {k : ℕ} (u : Fin k → ℂ) (s : Set ℂ) :
    hits π (both u) s = hits π u s + hits π (-u) s := by
  simp only [hits,Fintype.sum_sum_type,both,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply]
  rfl

theorem count_positions {Y : Type} [Fintype Y] (u : Y → ℂ) {p q : Point}
    (hp : p ∉ range π) (hq : q ∉ range π) (a b d n : ℕ) (s : Set ℂ) :
    (rootMeasure d n (Selection.positions u π p q a b)).real (π '' s) =
      ((d:ℝ)*n)⁻¹ * hits π u s := by
  have hp' : p ∉ π '' s := fun h => hp (Set.image_subset_range _ _ h)
  have hq' : q ∉ π '' s := fun h => hq (Set.image_subset_range _ _ h)
  rw [atomic_count]
  congr 1
  have hh {X : Type} [Fintype X] (f : X → Point) :
      ((Finset.univ.filter (fun i => f i ∈ π '' s)).card:ℝ) =
        ∑ i, if f i ∈ π '' s then (1:ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [hh,Fintype.sum_sum_type,Fintype.sum_sum_type]
  refine Eq.trans ?_ (add_zero (hits π u s))
  refine congrArg₂ (· + ·) rfl ?_
  refine Eq.trans ?_ (add_zero (0:ℝ))
  refine congrArg₂ (· + ·) ?_ ?_
  · exact Finset.sum_eq_zero fun _ _ => ite_eq_right hp'
  exact Finset.sum_eq_zero fun _ _ => ite_eq_right hq'

theorem origin_not : origin ∉ range (project unwind) := by
  rintro ⟨u,hu⟩
  exact exp_ne_zero _ (Sum.inl.inj hu)

theorem cylinder_not : infinity ∉ range (project unwind) := by
  rintro ⟨u,hu⟩
  cases hu

theorem plane_not : infinity ∉ range planePoint := by
  rintro ⟨u,hu⟩
  cases hu

variable {τ : Ends.Values m} {q : ∀ n, Coeff n (m n)} {n : ℕ}
  {F : ℂ → ℂ} {D : Equations m} {α φ : ℝ}

theorem open_count {p t : Point} (h : OpenRoots F π p t D q μ)
    (hp : p ∉ range π) (ht : t ∉ range π) (hn : 0 < n) (i : Sector n (m n)) :
    ∃ u : Fin (ordinary (q n i)).natDegree → ℂ,
      (∀ z, (D n i).eval (q n i) z =
        (ordinary (q n i)).leadingCoeff * ∏ j, (F (z-u j)*F (z+u j))) ∧
      ∀ s, countAt μ π s ⟨n,i⟩ = ((2:ℝ)*n)⁻¹ * (hits π u s + hits π (-u) s) := by
  obtain ⟨u,_,_,hu,he⟩ := h n hn i
  refine ⟨u,hu,fun s => ?_⟩
  change (μ n i).real _ = _
  rw [he,count_positions _ hp ht,hits_both]
  norm_num

theorem twisted_count (h : TwistData φ τ q μ) (hn : 0 < n) (i : Sector n (m n)) :
    ∃ u : Fin (ordinary (q n i)).natDegree → ℂ,
      (∀ z, (twistEquation φ τ n i).eval (q n i) z =
        (ordinary (q n i)).leadingCoeff * ∏ j, ((z-u j)/2)) ∧
      ∀ s, countAt μ planePoint s ⟨n,i⟩ = (n:ℝ)⁻¹ * hits planePoint u s := by
  obtain ⟨u,_,hu,he⟩ := h.2.2.1 n hn i
  refine ⟨u,hu,fun s => ?_⟩
  change (μ n i).real _ = _
  rw [he,count_positions _ plane_not plane_not]
  norm_num

theorem cyclic_count (h : SineMeasures α φ τ q μ) (hn : 0 < n) (i : Sector n (m n)) :
    ∃ k j l : ℕ, ∃ u : Fin k → ℂ, j+k+l = m n ∧
      (∀ s, countAt μ (project unwind) s ⟨n,i⟩ = (n:ℝ)⁻¹ * hits (project unwind) u s) ∧
      μ n i = rootMeasure 1 n (Selection.positions u (project unwind) origin infinity j l) := by
  obtain ⟨k,j,l,u,he,hμ⟩ := (h n hn i).1
  refine ⟨k,j,l,u,he,fun s => ?_,hμ⟩
  change (μ n i).real _ = _
  rw [hμ,count_positions _ origin_not cylinder_not]
  norm_num

#print axioms XXZ.StringsIX.GridIX.plane_hits
#print axioms XXZ.StringsIX.GridIX.sine_hits
#print axioms XXZ.StringsIX.GridIX.hits_both
#print axioms XXZ.StringsIX.GridIX.count_positions
#print axioms XXZ.StringsIX.GridIX.origin_not
#print axioms XXZ.StringsIX.GridIX.cylinder_not
#print axioms XXZ.StringsIX.GridIX.plane_not
#print axioms XXZ.StringsIX.GridIX.open_count
#print axioms XXZ.StringsIX.GridIX.twisted_count
#print axioms XXZ.StringsIX.GridIX.cyclic_count
end XXZ.StringsIX.GridIX
end
