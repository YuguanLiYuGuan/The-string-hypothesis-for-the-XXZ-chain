import AFYEnd
import AFYGeometry
import AFYTailCentres
import Mathlib.Data.Set.Card.Arithmetic

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory XXZ.StringsIX.GridIX
open scoped Topology Real
set_option autoImplicit false
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {T : ℝ → ℝ}
    {ι : Type} [Fintype ι] {coord : ι → ℝ → ℝ}

def PositionEstimates (R : Regime) (P : ∀ n, Measure (Ω n)) (e : Bdry)
    (A : ∀ n, Ω n → Set ℝ) {κ : Type} (y : κ → ℝ → ℝ) : Prop :=
  ∀ j, EndEstimate (Raw.likely P) (fun p => e.r * (p.1+2))
    (fun p => A p.1 p.2 ∩ R.centres e) (y j)

theorem PositionEstimates.tight (h : PositionEstimates R P e A coord)
    (hc : CoversEnds R e coord) (hi : ∀ j, Function.Injective (coord j)) :
    EndpointTight R P e A := by
  classical
  let N : Sigma Ω → ℕ := fun p => e.r * (p.1+2)
  let S : Sigma Ω → Set ℝ := fun p => A p.1 p.2 ∩ R.centres e
  have hn : Tendsto (fun p => (N p : ℝ)) (Raw.likely P) atTop := by
    refine Pairs.tendsto_fst_likely P (N := fun n => ((e.r * (n+2) : ℕ) : ℝ)) ?_
    refine tendsto_natCast_atTop_atTop.comp (f := fun n => e.r * (n+2)) ?_
    apply tendsto_atTop_mono (f := id) _ tendsto_id
    exact fun n => (Nat.le_add_right n 2).trans (Nat.le_mul_of_pos_left _ e.r_pos)
  intro ε hε
  let η := ε / (Fintype.card ι + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hcη : (Fintype.card ι : ℝ) * η ≤ ε := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card ι + 1)]
    nlinarith
  obtain ⟨δ,hδ,hs⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (eventually_all.mpr fun j => (h j).small (hi j) hn hη)).exists
  obtain ⟨K,hK,hK',hm⟩ := hc δ hδ
  refine ⟨K,hK,hK',?_⟩
  filter_upwards [eventually_all.mpr hs] with p hp
  let U : ι → Set ℝ := fun j => {x ∈ S p | |coord j x| ≤ δ}
  have hfin : (⋃ j ∈ Finset.univ, U j).Finite :=
    Finset.univ.finite_toSet.biUnion fun j _ => (hp j).1
  have hsub : S p \ K ⊆ ⋃ j ∈ Finset.univ, U j := by
    rintro x ⟨hx,hx'⟩
    obtain ⟨j,hj⟩ := hm x hx.2 hx'
    exact mem_iUnion₂.mpr ⟨j,Finset.mem_univ _,hx,hj⟩
  refine ⟨hfin.subset hsub, ?_⟩
  have hcard := (ncard_le_ncard hsub hfin).trans (Finset.set_ncard_biUnion_le Finset.univ U)
  calc
    ((S p \ K).ncard : ℝ) / N p ≤ (∑ j, ((U j).ncard : ℝ)) / N p :=
      div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ∑ j, ((U j).ncard : ℝ) / N p := by rw [Finset.sum_div]
    _ ≤ ∑ _j : ι, η := Finset.sum_le_sum fun j _ => (hp j).2
    _ ≤ ε := by simpa [nsmul_eq_mul] using hcη

theorem HasDensity.available_of_estimates (h : HasDensity R P e A T)
    (hd : centreDomains R) (ho : IsOpen (R.inner e)) (hm : MeasurableSet (R.centres e))
    (hi : IntegrableOn T (R.centres e)) (hp : 0 ≤ᵐ[volume.restrict (R.centres e)] T)
    (hfin : PositionEstimates R P e A coord) (hc : CoversEnds R e coord)
    (hinj : ∀ j, Function.Injective (coord j)) :
    AvailableLimits R P e A T :=
  h.available_global hd ho hm hi hp (hfin.tight hc hinj)

#print axioms PositionEstimates.tight
#print axioms HasDensity.available_of_estimates
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
