import AFZCount
import AFYCombine
import Bridge.SixChainEvents
import Bridge.SixChainLarge

/-!
After the estimates on each chain, the cutoff in a given coordinate can still
depend on the chain. Apply on_nested to failure of the estimate on
|y| ≤ 1/(k+1) before taking the finite union of the coordinate windows.
-/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Lines LinesAxis
open Raw (likely)
set_option autoImplicit false

/-- The covering argument of PositionEstimates.tight with the probability
bounds already expressed in the centre variable. -/
theorem tight_of_small {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {R : Regime} {e : Bdry} {A : ∀ n, Ω n → Set ℝ} {ι : Type} [Fintype ι] {coord : ι → ℝ → ℝ}
    (hc : CoversEnds R e coord) (h : ∀ j, EndChart.Small P (fun n => e.r * (n+2))
      (fun n i => A n i ∩ R.centres e) (coord j)) :
    EndpointTight R P e A := by
  classical
  let N : Sigma Ω → ℕ := fun p => e.r * (p.1+2)
  let S : Sigma Ω → Set ℝ := fun p => A p.1 p.2 ∩ R.centres e
  intro ε hε
  let η := ε / (Fintype.card ι + 1 : ℝ)
  have hη : 0 < η := by unfold η; positivity
  have hcη : (Fintype.card ι : ℝ) * η ≤ ε := by
    unfold η
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card ι + 1)]
    nlinarith
  obtain ⟨δ,hδ,hs⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and
    (eventually_all.mpr fun j => h j η hη)).exists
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

section Run
variable {R : Regime} {K : Rules R} {J h' Δ b z ν : ℝ} {neg : Bool} {e : Boundary} (hJ : J ≠ 0)
  (B : ∀ n, JointBasis J h' (Main.turn neg Δ) e n) {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ R.E}
  (hw : ∀ n, K.Admits (B n) (w n)) (h0 : 0 ≤ ν) (h1 : ν ≤ 1/2)
  (hc : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (B n).gibbs (Main.turn neg b) z {i | ε ≤ |((B n).M i : ℝ) / (n+2 : ℕ) - ν|}) atTop (𝓝 0))
include hJ hw h0 h1 hc

theorem run_small {A : Lim.Ends → ℕ → RootList R → Set ℝ} {y : ℝ → ℝ}
    (hN : ∀ C : Chains K ν, C.e.r = e.r → EndChart.Small (C.law Δ b) (fun L => C.e.r * L)
      (fun L i => A C.e L (C.list L i)) y) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, EndChart.Small P (fun n => e.r * (n+2))
      (fun n i => A ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩) y := by
  intro P hP ε hε
  let good (δ : ℝ) (d : Lim.Ends) (L : ℕ) (r : RootList R) : Prop :=
    {x ∈ A d L r | |y x| ≤ δ}.Finite ∧ ({x ∈ A d L r | |y x| ≤ δ}.ncard : ℝ) / ((e.r * L : ℕ) : ℝ) ≤ ε
  have shrink {δ δ' : ℝ} (h : δ' ≤ δ) (d : Lim.Ends) (L : ℕ) (r : RootList R) (hg : good δ d L r) : good δ' d L r := by
    have hsub : {x ∈ A d L r | |y x| ≤ δ'} ⊆ {x ∈ A d L r | |y x| ≤ δ} := fun _ hx => ⟨hx.1, hx.2.trans h⟩
    exact ⟨hg.1.subset hsub, (div_le_div_of_nonneg_right (Nat.cast_le.2 (ncard_le_ncard hsub hg.1))
      (by positivity)).trans hg.2⟩
  obtain ⟨k, hk⟩ := on_nested hJ B hw h0 h1 hc (β := Unit)
    (G := fun k _ _ d L => {r | ¬ good (1 / ((k:ℝ)+1)) d L r})
    (fun _ _ _ hkk _ d L r hbad hg => hbad (shrink (Nat.one_div_le_one_div hkk) d L r hg))
    fun C hC => by
      obtain ⟨δ, hδ, hgood⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and (hN C hC ε hε)).exists
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
      rw [hC] at hgood
      refine ⟨k, fun _ => ⟨0, ?_⟩⟩
      exact show ∀ᶠ p : Σ L, Sector L (C.m L) in likely (C.law Δ b),
        good (1 / ((k:ℝ)+1)) C.e p.1 (C.list p.1 p.2) from hgood.mono fun p hp => shrink hk.le _ _ _ hp
  obtain ⟨_, hl⟩ := hk ()
  have hL : ∀ᶠ p : Σ n, Spins (n+2) in likely P,
      good (1 / ((k:ℝ)+1)) ((e.conv J neg fun _ => (B p.1).M p.2).toEnds (p.1+2)) (p.1+2) ⟨_, w p.1 p.2⟩ := hl P hP
  filter_upwards [nhdsWithin_le_nhds (Iic_mem_nhds (show (0:ℝ) < 1 / ((k:ℝ)+1) by positivity))] with δ hδ
  exact hL.mono fun p hp => shrink hδ _ _ _ hp

theorem run_tight {A : Lim.Ends → ℕ → RootList R → Set ℝ} {ι : Type} [Fintype ι] {coord : ι → ℝ → ℝ}
    (hcovers : CoversEnds R (e.conv J neg 0) coord)
    (hN : ∀ C : Chains K ν, C.e.r = e.r → ∀ j, EndChart.Small (C.law Δ b) (fun L => C.e.r * L)
      (fun L i => A C.e L (C.list L i) ∩ R.centres (e.conv J neg 0)) (coord j)) :
    ∀ P ∈ Laws B (Main.turn neg b) z ν, EndpointTight R P (e.conv J neg 0)
      (fun n i => A ((e.conv J neg fun _ => (B n).M i).toEnds (n+2)) (n+2) ⟨_, w n i⟩) := by
  intro P hP
  refine tight_of_small hcovers fun j => ?_
  rw [e.conv_r J neg 0]
  exact run_small hJ B hw h0 h1 hc (A := fun d L r => A d L r ∩ R.centres (e.conv J neg 0))
    (fun C hC => hN C hC j) P hP

end Run

/-- The inverse image of the tail is the image under the same involution.
It preserves the positive half-line for open ends. -/
theorem flip_endpoint {α β : ℝ} {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    {e : Bdry} {A A' : ∀ n, Ω n → Set ℝ}
    (hA : ∀ n ω x, x ∈ A' n ω ↔ (sgn e : ℝ) * x ∈ A n ω) (hS : EndpointTight (hyperbolic β) P e A) :
    EndpointTight (hyperbolic α) P e A' := by
  intro ε hε
  obtain ⟨K,hK,hK',ht⟩ := hS ε hε
  let f : ℝ → ℝ := fun x => (sgn e : ℝ) * x
  have hff : Function.Involutive f := sgn_mul e
  have hc : ∀ x ∈ (hyperbolic α).centres e, f x ∈ (hyperbolic β).centres e := by
    intro x hx
    rcases sgn_cases e with ⟨-, -, h⟩ | ⟨-, hs, h⟩
    · rw [h]; exact mem_univ _
    · rw [h] at hx ⊢; simpa only [f, hs, Int.cast_one, one_mul] using hx
  refine ⟨f '' K,hK.image (by unfold f; fun_prop), ?_, ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact inner_sgn (hK' hx)
  filter_upwards [ht] with p hp
  have hsub : (A' p.1 p.2 ∩ (hyperbolic α).centres e) \ (f '' K) ⊆
      f '' ((A p.1 p.2 ∩ (hyperbolic β).centres e) \ K) := by
    rintro x ⟨⟨ha,hx⟩,hx'⟩
    exact ⟨f x, ⟨⟨(hA _ _ x).1 ha, hc x hx⟩, fun h => hx' ⟨_, h, hff x⟩⟩, hff x⟩
  have hf := hp.1.image f
  have hcard := ncard_le_ncard hsub hf
  rw [ncard_image_of_injective _ hff.injective] at hcard
  exact ⟨hf.subset hsub, (div_le_div_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)).trans hp.2⟩

theorem tight_large {α J h' : ℝ} {e : Boundary} (B : ∀ n, JointBasis J h' (Real.cos (π * α)) e n)
    {w : ∀ n i, Fin (e.r * (B n).minority i) → ℂ ⊕ Bool} {P : ∀ n, Measure (Spins (n+2))} {j : ℕ}
    (h : EndpointTight (hyperbolic (1-α)) P (e.conv J true 0)
      (fun n i => posPlane (1-α) (e.conv J true fun _ => (B n).M i) (n+2)
        ((hyperbolic (1-α)).Q fun k => mirror (w n i k)) (e.r * (B n).minority i) j)) :
    EndpointTight (hyperbolic α) P (e.conv J true 0)
      (fun n i => posLarge α (e.conv J true fun _ => (B n).M i) (n+2)
        ((hyperbolic α).Q (w n i)) (e.r * (B n).minority i) j) := by
  refine flip_endpoint (fun n i x => ?_) h
  rw [posLarge_iff]
  exact Iff.of_eq (by unfold sgn; rw [e.conv_r, e.conv_r])

#print axioms run_small
#print axioms run_tight
#print axioms flip_endpoint
#print axioms tight_large
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
