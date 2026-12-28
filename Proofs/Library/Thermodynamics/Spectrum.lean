import XXZ.PhaseFourActual

/-! Count actual distinct simultaneous values of the transfer coefficients by
the dimension of their joint eigenspaces. The auxiliary occupation counts
do not enter the definitions of the finite observables. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Step61.Specialize
open Step37 FcWronskian Step60.Fusion Orbit Chart Auxiliary Nearby Site
variable {n m d k : ℕ}
open Step33 Step34 UnitCount Step64.Angles Finset
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}

open PhaseThreeCount MeasureTheory ProbabilityTheory Measure
open scoped ENNReal


open Fixed Step65.Det


namespace Spectrum

def size {ι Ω : Type} (V : ι → Ω) (p : Set.range V) :=
  Nat.card {i // V i = p.val}

def count (O : Mat n) (m d k : ℕ) :=
  let V := Site.values O (Site.center d m)
  Nat.card {p : Set.range V // size V p = Nat.centralBinom k}

variable {y : Limit.Point n}

theorem range_equiv (hy : Counts m d y)
    {Ω : Type} (V : Word n → Ω) (e : Word n ≃ Glue.Label m d 0 y)
    (he : ∀ i j, V i = V j ↔ project (e i) = project (e j)) :
    ∃ E : Set.range V ≃ ClassIndex m d y,
      ∀ p, size V p = Nat.centralBinom (E p).1.val := by
  let p : Word n → Set.range V := Set.rangeFactorization V
  have hp : Function.Surjective p := Set.rangeFactorization_surjective
  choose q hq using hp
  have hb : Function.Bijective (fun i => project (e (q i))) := by
    constructor
    · intro i j hij
      have h : p (q i) = p (q j) := Subtype.ext ((he _ _).mpr hij)
      rwa [hq,hq] at h
    intro b
    obtain ⟨a,ha⟩ := projects hy b
    obtain ⟨i,rfl⟩ := e.surjective a
    refine ⟨p i,?_⟩
    exact ((he _ _).mp (congrArg Subtype.val (hq (p i)))).trans ha
  refine ⟨Equiv.ofBijective _ hb,fun v => ?_⟩
  let E := e.subtypeEquiv (p:=fun j => V j = v.val)
    (q:=fun b => project b = project (e (q v))) (fun j => by
      have hv : V (q v) = v.val := congrArg Subtype.val (hq v)
      exact (iff_of_eq (congrArg (V j = ·) hv.symm)).trans (he j (q v)))
  exact (Nat.card_congr E).trans (sizes hy (project (e (q v))))

theorem subcard {l : ℕ} (hk : k ≤ l) (S : Fin (l+1) → Type) :
    Nat.card {p : (Σ i, S i) // p.1.val = k} =
      Nat.card (S ⟨k, Nat.lt_succ_of_le hk⟩) := by
  let v : Fin (l+1) := ⟨k,Nat.lt_succ_of_le hk⟩
  have e : {p : (Σ i, S i) // p.1 = v} ≃ S v :=
    { toFun := fun a => a.property ▸ a.val.2
      invFun := fun a => ⟨⟨v,a⟩,rfl⟩
      left_inv := by rintro ⟨⟨b,i⟩,hb⟩;change b=v at hb;subst b;rfl
      right_inv := fun _ => rfl }
  apply Nat.card_congr
  exact ((Equiv.refl _).subtypeEquiv (fun p => (show p.1.val = v.val ↔ p.1 = v from Fin.ext_iff.symm))).trans e

theorem count_eq (g : Homogeneous n m d O H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) (hy : Counts m d y) (hk : k ≤ n/m) :
    count O m d k = t m d y k := by
  obtain ⟨z,hz,e,he,_⟩ := direct_count g hn hm hd (g.variations hm hd)
  have hs : sinh (angle d m) ≠ 0 := by
    simpa using angle_regular (by omega : 0 < m) hd 1 (by omega) hm
  obtain ⟨E,hE⟩ := range_equiv hz (Site.values O (Site.center d m)) e
    (fun i j => (g.values_iff hs i j).trans (he i j))
  have he' := E.subtypeEquiv
    (p:=fun p => size (Site.values O (Site.center d m)) p = Nat.centralBinom k)
    (q:=fun b => b.1.val = k) (fun p => by rw [hE,Nat.centralBinom_strictMono.injective.eq_iff])
  refine (Nat.card_congr he').trans (Eq.trans ?_ (hz.unique hy k hk))
  exact subcard hk (fun i => Limit.Solutions (Glue.system n m d i.val) z)

end Spectrum
end XXZ.Step61.Specialize
end
