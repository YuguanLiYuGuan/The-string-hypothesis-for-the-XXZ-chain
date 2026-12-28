import XXZ.Paper93BFlatMain
import XXZ.PhaseFourSiteJacobian
import XXZ.PhaseThreeFreeResolved

/-! Apply the rank in Lemma 2.1 to an arbitrary right hand side.
The finite free fibre bound here is the one proved in
PhaseThreeFreeResolved, also used at real positive rapidity in
PhaseFourSiteXXXPositive. Neither the target nor its discriminant is restricted. -/
noncomputable section
open Complex
namespace XXZ.Paper93B.Centre
open Step33 Step37 FcWronskian Step61 Step61.Auxiliary Step61.Site Step61.Chart

attribute [local instance] FractionRing.liftAlgebra

private theorem rank_is_finrank (S T : Type) [CommRing S] [IsDomain S] [CommRing T] [IsDomain T]
    [Algebra S T] [Module.IsTorsionFree S T] :
    WeightedMap.genericRank S T = Module.finrank S T :=
  IsFractionRing.finrank_eq S (FractionRing S) T (FractionRing T)

theorem site_exhaustion {n : ℕ} {η : ℂ}
    (hr : Flat.Regular n (2 * cosh η)) (c : Values n 0)
    (q : Word n → Values n 0) (hi : Function.Injective q)
    (he : ∀ i, original n η (q i) = c) (y : Values n 0)
    (hy : original n η y = c) : ∃! i, q i = y := by
  let f := coordinate (n:=n) (cosh η)
  have hfin := hr.freedom
  have hdeg := hr.rank
  rw [mul_div_cancel_left₀ _ two_ne_zero] at hfin hdeg
  obtain ⟨hf,hfree⟩ := hfin
  have hg : WeightedMap.General f ((2*n).choose n) := by
    have hgr : WeightedMap.genericRank (outputRing n (cosh η))
        (MvPolynomial (FcWronskian.Index n) ℂ) = (2*n).choose n :=
      (rank_is_finrank _ _).trans hdeg
    rw [← hgr]
    exact WeightedMap.general f
  have h (z : Values n 0) (hz : original n η z = c) (j : FcWronskian.Index n) :
      MvPolynomial.eval z (f j) = c j := by
    rw [original_eq _ hr.sinh_ne] at hz
    exact (coordinate_eval _ _ _).trans (congrFun hz j)
  let e : Fin ((2*n).choose n) ≃ Word n :=
    (Fintype.equivFinOfCardEq (sector_card (2*n) n)).symm
  obtain ⟨i,hei⟩ := WeightedMap.free_exhausts f hg c (q ∘ e) (hi.comp e.injective)
    (fun i => h _ (he (e i))) _ (h y hy)
  exact ⟨e i,hei,fun j hj => hi (hj.trans hei.symm)⟩

end XXZ.Paper93B.Centre
