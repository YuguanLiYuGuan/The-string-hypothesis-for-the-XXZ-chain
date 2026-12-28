import XXZ.PhaseFourSpecialGroups

/-! Step 61 §5.  This is the direct transfer rank before adjoining
any compressed derivative or supplementary symmetries. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open Fixed
variable {y : Limit.Point n}

theorem count_rank (hy : Counts m d y) (e : Word n ≃ Glue.Label m d 0 y)
    {R : Word n → ℂ[X]} (h : ∀ i j, project (e i) = project (e j) ↔ R i = R j) :
    Fintype.card (Set.range R) = ∑ k ∈ range (n/m+1), t m d y k := by
  classical
  let p : Word n → Set.range R := Set.rangeFactorization R
  have hp : Function.Surjective p := Set.rangeFactorization_surjective
  choose q hq using hp
  have hb : Function.Bijective (fun i => project (e (q i))) := by
    constructor
    · intro i j hij
      have he : p (q i) = p (q j) := Subtype.ext ((h _ _).mp hij)
      rwa [hq,hq] at he
    intro b
    obtain ⟨a,ha⟩ := projects hy b
    obtain ⟨i,rfl⟩ := e.surjective a
    refine ⟨p i,?_⟩
    exact ((h _ _).mpr (congrArg Subtype.val (hq (p i)))).trans ha
  exact Nat.card_eq_fintype_card.symm.trans
    ((Nat.card_congr (Equiv.ofBijective _ hb)).trans (classes hy))

theorem direct_count (g : Homogeneous n m d O H A B τ) (hn : 0 < n)
    (hm : 2 ≤ m) (hd : d.Coprime m) (hv : ∀ i, SiteVariation n m d (A i) (B i)) :
    ∃ y : Limit.Point n, Counts m d y ∧ ∃ e : Word n ≃ Glue.Label m d 0 y,
    (∀ i j, τ i (angle d m) = τ j (angle d m) ↔ project (e i) = project (e j)) ∧
    (∀ i, Nat.card {j // τ j (angle d m) = τ i (angle d m)} =
      (2*(e i).1.val).choose (e i).1.val) ∧
    finrank ℝ (directAt n (Site.center d m)) = ∑ k ∈ range (n/m+1), t m d y k ∧
    finrank ℂ (fcAlgebra n (2*cosh (angle d m))) = ∑ k ∈ range (n/m+1), t m d y k := by
  have hreg (i : Word n) := (g.solution i).regularAt hm hd (hv i)
  unfold RegularAt at hreg
  choose s w x a hx ha hr using hreg
  obtain ⟨y,hy,e,he,hidx⟩ := transport hm hd (fun i => (hx i).bound) hr
    (fun i => (ha i).solved.self_of_nhds) (separation g hm hd hv hx ha)
  let R := fun i => Chart.monic (x i).1
  have hR (i : Word n) : Residual m d (A i (angle d m)) (R i) :=
    ⟨(monic_degree _).1,(hx i).noOrbit,_,(Nearby.first_monic _).1,(hx i).first_eq⟩
  have hh (i j : Word n) : project (e i) = project (e j) ↔ R i = R j := by
    unfold R
    rw [←(ha i).initial,←(ha j).initial,project_iff]
    exact hidx i j
  have eq (i j : Word n) := (g.transfer_iff hn hm hd (hR i) (hR j)).trans (hh i j).symm
  have hc := count_rank hy e hh
  obtain ⟨hr',hc'⟩ := g.direct hn hm hd hR
  refine ⟨y,hy,e,eq,fun i => ?_,hr'.trans hc,hc'.trans hc⟩
  exact (Nat.card_congr (e.subtypeEquiv (fun j => eq j i))).trans (sizes hy (project (e i)))

end XXZ.Step61.Specialize

