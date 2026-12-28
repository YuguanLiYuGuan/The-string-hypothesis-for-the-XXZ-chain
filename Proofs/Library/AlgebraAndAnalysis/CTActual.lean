import XXZ.Paper93BCTPartition
import XXZ.Paper93BCTLine
import XXZ.Paper93BHSSpinTrace

/-! Actual rational-angle transfer characters and the enumeration of all
polynomial pairs, with the target attached to the same group. -/
noncomputable section
open Polynomial Complex Filter Module
open scoped Topology
namespace XXZ.Paper93B.CT
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n m d k l : ℕ}
variable {O : Mat n} {H : ℂ → FcMat n}
    {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}


def Realized (A : Word n → ℂ → ℂ[X]) (τ : Word n → ℂ → ℂ → ℂ)
    (m d : ℕ) (R f P : Word n → ℂ[X]) : Prop :=
  (∀ i, (R i).Monic ∧ NoOrbit (orbitLambda m d) (R i) ∧ (P i).Monic ∧
    A i (angle d m) = R i * (P i).comp (orbitLambda m d)) ∧
  (∀ i j, τ i (angle d m) = τ j (angle d m) ↔ R i = R j) ∧
  ∃ a : AuxiliaryGroups n (Set.range R) (Word n) f P,
    ∀ g w, R (a.index ⟨g,w⟩) = g.val

/-- Keep the very same Baxter pair and centre map at every actual line.
An enumeration of a fibre by its first coordinates alone would not specify f. -/
def Attached (A B : Word n → ℂ → ℂ[X]) (m d : ℕ) (R f P : Word n → ℂ[X]) : Prop :=
  ∀ i, ∃ (k : ℕ) (w : Normal n m k 0) (x : Param n m k 0) (a : ℂ → Param n m k 0),
    Base d (A i (angle d m)) (B i (angle d m)) w x ∧
    Lift d (A i) (B i) w x a ∧ Directions d w (a (angle d m)) ∧
    R i = Chart.monic x.1 ∧ f i = centerPolynomial x.2.1 ∧ P i = Auxiliary.first x.2.1

set_option maxHeartbeats 480000 in
theorem homogeneous_attached (g : Homogeneous n m d O H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ R f P, Realized A τ m d R f P ∧ Attached A B m d R f P := by
  classical
  have hv := g.variations hm hd
  have hreg (i : Word n) := (g.solution i).regularAt hm hd (hv i)
  unfold RegularAt at hreg
  choose K w x a hx ha hr using hreg
  let R := fun i => Chart.monic (x i).1
  let z : Word n → Datum := fun i => ⟨K i,(x i).2.1⟩
  have hR (i : Word n) : Residual m d (A i (angle d m)) (R i) :=
    ⟨(monic_degree _).1, (hx i).noOrbit, _, (Nearby.first_monic _).1, (hx i).first_eq⟩
  refine ⟨R,fun i => centreAt (z i),fun i => firstAt (z i), ?_,
    fun i => ⟨K i,w i,x i,a i,hx i,ha i,hr i,rfl,rfl,rfl⟩⟩
  refine ⟨fun i => ⟨(monic_degree _).1,(hx i).noOrbit,(Nearby.first_monic _).1,(hx i).first_eq⟩,
    fun i j => g.transfer_iff hn hm hd (hR i) (hR j),?_⟩
  have bound (i : Word n) : K i ≤ n :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < m)).trans (hx i).bound
  have hl (i : Word n) : K i = level O m d i := by
    have ht := Fluct.degree_eq_level g hn hm hd i (monic_degree _).1
      (hx i).noOrbit (Nearby.first_monic _).1 (hx i).first_eq
    rwa [(Nearby.first_monic _).2, tsub_zero] at ht
  have hs (i : Word n) (j : Word n) (h : R i = R j) : K i = K j := by
    rw [hl,hl]
    unfold Specialize.level Specialize.multiplicity
    rw [(g.characters hn hm hd hR i j).mpr h]
  obtain ⟨_,_,hmult,_⟩ := frame_count g hn hm hd
  apply CT.partition R z bound
  · intro i
    change _ = (K i).centralBinom
    rw [hl,hmult]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun j => (g.characters hn hm hd hR j i).symm)
  · intro i j e u
    apply Specialize.separation g hm hd hv hx ha
    change Specialize.coeffs (scaleParam 0 (a i (angle d m))) = Specialize.coeffs (scaleParam 0 (a j (angle d m)))
    rw [(ha i).initial,(ha j).initial]
    exact data_separate (x:=x i) (y:=x j) e u
  · intro i j e
    have aux {k l : ℕ} {u : Normal n m k 0} {v : Normal n m l 0}
        {a : Param n m k 0} {b : Param n m l 0} (he : k=l) (hk : k*m ≤ n)
        (hu : Directions d u a) (ha : output u d (angle d m,a) = baseOffset n)
        (hb : output v d (angle d m,b) = baseOffset n)
        (h : Chart.monic a.1 = Chart.monic b.1) :
        centerPolynomial a.2.1 = centerPolynomial b.2.1 := by
      subst l
      exact same_target hm hd hk hu ha hb h
    have ij := hs i j e
    change Chart.monic (x i).1 = Chart.monic (x j).1 at e
    change centerPolynomial (x i).2.1 = centerPolynomial (x j).2.1
    rw [←(ha i).initial,←(ha j).initial] at e ⊢
    exact aux (u:=w i) (v:=w j) (a:=a i (angle d m)) (b:=a j (angle d m)) ij
      (hx i).bound (hr i) (ha i).solved.self_of_nhds (ha j).solved.self_of_nhds e

theorem homogeneous (g : Homogeneous n m d O H A B τ)
    (hn : 0 < n) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ R f P, Realized A τ m d R f P := by
  obtain ⟨R,f,P,h,_⟩ := homogeneous_attached g hn hm hd
  exact ⟨R,f,P,h⟩

end XXZ.Paper93B.CT

