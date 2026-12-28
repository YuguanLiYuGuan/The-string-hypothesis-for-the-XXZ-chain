import XXZ.Paper93BJAll

/-! Specialize the triangular counts to the actual zero fibre.
The proof first identifies the equality relations on the two fibres.
Surjectivity only on the generic fibre would not suffice here. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

open UnitCount

theorem equal_count (hm : 2 ≤ m) {y : Limit.Point n} {s : Word n → ℕ}
    {g : Word n → Limit.Point n → Limit.Point n}
    (hs : ∀ i, Specialize.Solution m d (R i) (s i) (g i))
    (ht : ∀ i, siteMap n m (s i) d (g i y) = y)
    (hc : ∀ i j, (s i,g i y)=(s j,g j y) ↔ R i=R j)
    (hcov : ∀ x, siteMap n m k d x=y → ∃ i, (k,x)=(s i,g i y))
    (hzero : ∀ x, siteMap n m k d x=0 → ∃ i, (k,x)=(s i,g i 0)) :
    UnitCount.t m d (0 : Limit.Point n) k = UnitCount.t m d y k := by
  classical
  have heq (i j) : (s i,g i 0)=(s j,g j 0) ↔ (s i,g i y)=(s j,g j y) :=
    ((hs i).stable (hs j) (by omega)).self_of_nhds.trans (hc i j).symm
  let X := Limit.Solutions (Glue.system n m d k) (0 : Limit.Point n)
  let Y := Limit.Solutions (Glue.system n m d k) y
  choose a ha using fun x : X => hzero x.val (funext x.property)
  have he (x : X) := (Prod.mk.inj (ha x)).1
  let F : X → Y := fun x => ⟨g (a x) y,congrFun (show siteMap n m k d (g (a x) y)=y by
    have h := ht (a x)
    rwa [← he x] at h)⟩
  have hf (x : X) : (k,(F x).val)=(s (a x),g (a x) y) :=
    Prod.ext (he x) rfl
  have hi : Function.Injective F := by
    intro x z h
    have he' := (heq (a x) (a z)).mpr ((hf x).symm.trans
      ((congrArg (fun u : Y => (k,u.val)) h).trans (hf z)))
    exact Subtype.ext (Prod.mk.inj ((ha x).trans (he'.trans (ha z).symm))).2
  have hu : Function.Surjective F := by
    intro z
    obtain ⟨i,hi⟩ := hcov z.val (funext z.property)
    have h' := (hs i).exactAt.self_of_nhds
    rw [← (Prod.mk.inj hi).1] at h'
    let x : X := ⟨g i 0,congrFun h'⟩
    have hx : (k,x.val)=(s i,g i 0) := Prod.ext (Prod.mk.inj hi).1 rfl
    have he' := (heq (a x) i).mp ((ha x).symm.trans hx)
    exact ⟨x,Subtype.ext (Prod.mk.inj ((hf x).trans (he'.trans hi.symm))).2⟩
  exact Nat.card_congr (Equiv.ofBijective F ⟨hi,hu⟩)

end XXZ.Paper93B.Centre
