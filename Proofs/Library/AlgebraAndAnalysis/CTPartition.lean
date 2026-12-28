import XXZ.Paper93BCTEnumerate

/-! Use only the sizes of the residual classes, the compatibility of
the target with these classes and the injectivity of the full code.
In particular no bijectivity hypothesis on the actual centre pairs. -/

noncomputable section
open Polynomial XXZ.Step61 XXZ.Step61.Auxiliary
namespace XXZ.Paper93B.CT

abbrev Datum := Σ k, Values k 0

def centreAt (x : Datum) := centerPolynomial x.2
def firstAt (x : Datum) := first x.2

theorem output_degree (x : Datum) : (centreAt x).IsMonicOfDegree (2*x.1) := by
  obtain ⟨hm,hd⟩ := Orbit.coord_top (p:=x.1) (b:=x.1) le_rfl (x:=x.2)
  exact ⟨hd.trans (two_mul x.1).symm,hm⟩

theorem pick (x : Datum) {k : ℕ} (h : x.1 = k) :
    ∃ y : Values k 0, (⟨k,y⟩ : Datum) = x := by
  subst k
  exact ⟨_,rfl⟩

variable {n : ℕ} {Ω : Type} [Fintype Ω]

theorem extract (x : Datum) {k : ℕ} (h : x.1 = k) (F : ℂ[X]) (he : centreAt x = F) :
    ∃ y : Values k 0, (⟨k,y⟩ : Datum) = x ∧ centerPolynomial y = F ∧
      firstAt x = first y := by
  subst k
  exact ⟨_,rfl,he,rfl⟩

set_option maxHeartbeats 215000 in
theorem partition (R : Ω → ℂ[X]) (x : Ω → Datum)
    (hk : ∀ i, (x i).1 ≤ n)
    (hc : ∀ i, Nat.card {j // R j = R i} = (x i).1.centralBinom)
    (hi : ∀ i j, R i = R j → x i = x j → i = j)
    (ht : ∀ i j, R i = R j → centreAt (x i) = centreAt (x j)) :
    ∃ a : AuxiliaryGroups n (Set.range R) Ω (fun i => centreAt (x i)) (fun i => firstAt (x i)),
      ∀ g w, R (a.index ⟨g,w⟩) = g.val := by
  classical
  let π := Set.rangeFactorization R
  choose rep hr using fun g : Set.range R => g.property
  have hπ (i : Ω) (g : Set.range R) : π i = g ↔ R i = R (rep g) := by
    rw [hr]
    exact Subtype.ext_iff
  let K := fun g => (x (rep g)).1
  let F := fun g => centreAt (x (rep g))
  have hu (g : Set.range R) : Nat.card {i // π i = g} = (K g).centralBinom := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun i => hπ i g))]
    exact hc _
  have he (i j : Ω) (h : R i = R j) : (x i).1 = (x j).1 := by
    apply Nat.centralBinom_strictMono.injective
    rw [← hc, ← hc,h]
  choose y hy hz hx using fun (g : Set.range R) (i : {i // π i = g}) =>
    extract (x i.val) (k := K g) (he _ _ ((hπ i.val g).mp i.property)) (F g)
      (ht _ _ ((hπ i.val g).mp i.property))
  have hj (g) : Function.Injective (y g) := by
    intro i j hij
    apply Subtype.ext
    apply hi _ _ (((hπ i.val g).mp i.property).trans ((hπ j.val g).mp j.property).symm)
    rw [← hy g i, ← hy g j,hij]
  obtain ⟨a,_,_,eq⟩ := enumerate (P:=fun i => firstAt (x i))
    (f:=fun i => centreAt (x i)) π K (fun g => hk (rep g)) hu F (fun g => output_degree (x (rep g))) y hj hz hx
    (fun i => ht _ _ ((hπ i (π i)).mp rfl))
  exact ⟨a,fun g w => congrArg Subtype.val (eq g w)⟩

end XXZ.Paper93B.CT

