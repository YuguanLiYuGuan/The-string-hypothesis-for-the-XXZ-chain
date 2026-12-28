import XXZ.Paper93BCTActual
import XXZ.Paper93BWronskian

/-! Proposition 3.7, Appendix A.  The indexing of a group specifies the
first polynomial and the common target.  By uniqueness of the second
polynomial of degree less than k, the full pair is the one in the chart
of the indexed line. -/

noncomputable section
open Polynomial
namespace XXZ.Paper93B.JC
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Chart
  Step61.Auxiliary Step61.Site

variable {n m d k : ℕ} {A B : Word n → ℂ → ℂ[X]} {τ : Word n → ℂ → ℂ → ℂ}
    {R f P : Word n → ℂ[X]}

theorem pair_unique (x y : Values k 0) (hf : centerPolynomial x = centerPolynomial y)
    (hp : first x = first y) : x = y := by
  let F := centerPolynomial y
  have hF : F.IsMonicOfDegree (2*k) := CT.output_degree ⟨k,y⟩
  let a : Centre.auxiliaryFibre k F :=
    ⟨x, Nat.zero_le _, Chart.member (Nat.zero_le k) x hf⟩
  let b : Centre.auxiliaryFibre k F :=
    ⟨y, Nat.zero_le _, Chart.member (Nat.zero_le k) y rfl⟩
  have h : Centre.fibreEquiv hF a = Centre.fibreEquiv hF b := Centre.first_injective hp
  exact congrArg Subtype.val ((Centre.fibreEquiv hF).injective h)

/-- Find a line with the same residual polynomial whose first polynomial
is the prescribed one.  No restriction on the roots of the target. -/
theorem realized_line (hr : CT.Realized A τ m d R f P) (i : Word n)
    (x : Values k 0) (hx : centerPolynomial x = f i) :
    ∃ j : Word n, R j = R i ∧ f j = f i ∧ P j = first x := by
  obtain ⟨a,ha⟩ := hr.2.2
  obtain ⟨⟨g,w⟩,rfl⟩ := a.index.surjective i
  rw [a.target g w] at hx
  have hk : k = a.k g := by
    have he : (centerPolynomial x).natDegree = 2*k :=
      (CT.output_degree ⟨k,x⟩).natDegree_eq
    rw [hx,(a.monic g).natDegree_eq] at he
    omega
  subst k
  let u : Centre.auxiliaryFibre (a.k g) (a.output g) :=
    ⟨x,Nat.zero_le _,Chart.member (Nat.zero_le _) x hx⟩
  obtain ⟨v,hv⟩ := (a.fibre g).surjective u
  refine ⟨a.index ⟨g,v⟩, (ha g v).trans (ha g w).symm,
    (a.target g v).trans (a.target g w).symm, ?_⟩
  rw [a.solution g v,hv]

theorem realized_base (hr : CT.Realized A τ m d R f P) (ha : CT.Attached A B m d R f P)
    (i : Word n) {k : ℕ} (x : Values k 0) (hx : centerPolynomial x = f i) :
    ∃ (j : Word n) (w : Normal n m k 0) (v : Param n m k 0),
      Base d (A j (angle d m)) (B j (angle d m)) w v ∧ v.2.1 = x := by
  obtain ⟨j,_,hf,hp⟩ := realized_line hr i x hx
  obtain ⟨l,w,v,_,hb,_,_,_,hf',hp'⟩ := ha j
  have he : l = k := by
    have h : (first v.2.1).natDegree = l := (Centre.auxiliary_first _).natDegree_eq
    rwa [← hp',hp,(Centre.auxiliary_first x).natDegree_eq,eq_comm] at h
  subst l
  exact ⟨j,w,v,hb,pair_unique _ _ (hf'.symm.trans (hf.trans hx.symm)) (hp'.symm.trans hp)⟩

end XXZ.Paper93B.JC
