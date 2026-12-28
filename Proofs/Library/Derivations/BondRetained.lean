import AFOBondWindow
import ProofTraceCuts

/-! Section 3.9. The short contribution after the two cuts is the transported
response supported on the first 1+l sites. Translate it by k sites and apply
ProofBondStable.periodic. The resulting open-chain derivative does not depend
on the length n of the remaining interval. -/
noncomputable section
namespace XXZ.StringsIX.FiniteDifference.Bonds
open Finset Matrix
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Gibbs.Bond XXZ.Step61.Site.Fusion.Spin.Pass
open scoped Matrix.Norms.L2Operator
set_option maxHeartbeats 1200000
variable {N R k d l : ℕ}
open Bethe XXZ.AnnalsGibbs.Distinct.ColumnTrace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid

theorem embed_away (h : d ≤ R) (X : Product.Physical d) (i : Fin R) (hi : d ≤ i.val) :
    Away (embed h X) i.val := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [embed_add]
  exact Grid.Impurity.left_away hi i.isLt

def centerResponse (k : ℕ) (X : Product.Physical (1+l)) : Product.Physical (l+2*k+1) :=
  translateSites (l+2*k+1) k (embed (by omega) X)

theorem centerResponse_supported (k : ℕ) (X : Product.Physical (1+l)) :
    supported (univ.filter fun i => k ≤ i.val ∧ i.val ≤ k+l) (centerResponse k X) := by
  intro i hi a b
  obtain ⟨j,rfl⟩ := (cyclic (l+2*k+1) k).surjective i
  have hj : 1+l ≤ j.val := by
    apply (cyclic_outside (by omega : k+(1+l) ≤ l+2*k+1) j).mpr
    simp only [mem_filter,mem_univ,true_and] at hi
    omega
  rw [centerResponse,← translate_E]
  exact (embed_away (by omega) X j hj a b).map (translateSites (l+2*k+1) k)

variable {W : Q.Weights} {Δ : ℝ}

theorem periodic_left (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (X : Product.Physical (1+l)) (hr : l+2*k+2 < R) :
    iteratedDeriv k (inserted W z (embed (show 1+l ≤ R by omega) X)) 0 =
      iteratedDeriv k (fun b : ℂ => mean z Δ (centerResponse k X) (core _ (l+2*k+1))
        (fun _ => b * (scale Δ : ℂ))) 0 := by
  refine Eq.trans ?_ (periodic hW hw hΔ z _ (centerResponse_supported k X) hr)
  rw [centerResponse,embed_translate _ (by omega),translate_inserted hW hw hΔ _ _ _ (by omega)]

open XXZ.AnnalsGibbs.TBA.Bridge.AxPass (respR)
open XXZ.AnnalsGibbs.TBA.Bridge.AxPass.Periodic (retained retained_response)
open XXZ.StringsIX.Resonance XXZ.StringsIX.Resonance.Model
open XXZ.StringsIX.Resonance.Opp (transport)
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Letter → ℂ → Matrix ι ι ℂ} {e f : ι → ℂ} {n m : ℕ}

theorem retained_periodic (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hn : l+2*k+2 < 1+l+n) :
    iteratedDeriv k (inserted W z (retained A e f l n)) 0 =
      iteratedDeriv k (fun b : ℂ => mean z Δ
        (centerResponse k (transport (Nat.add_comm l 1) (respR A e f l))) (core _ (l+2*k+1))
        (fun _ => b * (scale Δ : ℂ))) 0 := by
  rw [retained_response]
  have hh := periodic_left hW hw hΔ z (transport (Nat.add_comm l 1) (respR A e f l)) hn
  rw [embed_add] at hh
  exact hh

theorem retained_independent (hW : Physical W) (hw : W.s W.η ≠ 0) (hΔ : W.c W.η = Δ)
    (z : ℝ) (hn : l+2*k+2 < 1+l+n) (hm : l+2*k+2 < 1+l+m) :
    iteratedDeriv k (inserted W z (retained A e f l n)) 0 =
      iteratedDeriv k (inserted W z (retained A e f l m)) 0 :=
  (retained_periodic hW hw hΔ z hn).trans (retained_periodic hW hw hΔ z hm).symm

#print axioms periodic_left
#print axioms retained_periodic
#print axioms retained_independent
end XXZ.StringsIX.FiniteDifference.Bonds
end
