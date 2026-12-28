import StringsIX.SourceIXRLL

/-! Attach the extra site to an arbitrary finite monodromy matrix. The order of the factors follows AnnalsGibbs.ActionRTT. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Exchange
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1100000

variable (c : Resonance.Model) {n : ℕ}


open Q.Generic.ABA Matrix
open scoped Kronecker
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {η z : ℂ} {P Q : Bool → Bool → Matrix ι ι ℂ}
  {P' Q' : Bool → Bool → Matrix κ κ ℂ}

def join (f : Bool → Bool → Matrix ι ι ℂ) (g : Bool → Bool → Matrix κ κ ℂ)
    (x a : Bool) : Matrix (ι × κ) (ι × κ) ℂ :=
  ∑ i : Bool, f x i ⊗ₖ g i a

private theorem rearrange {N : Type} [AddCommMonoid N] (f : Bool → Bool → Bool → Bool → N) :
    (∑ i, ∑ j, ∑ k, ∑ l, f i j k l) = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  simp only [Fintype.sum_bool]
  abel

omit [Fintype ι] [Fintype κ] in
private theorem lsum (f : Bool → Matrix ι ι ℂ) (t : Matrix κ κ ℂ) :
    (∑ i, f i) ⊗ₖ t = ∑ i, f i ⊗ₖ t := by
  simp only [Fintype.sum_bool,add_kronecker]

omit [Fintype ι] [Fintype κ] in
private theorem rsum (t : Matrix ι ι ℂ) (f : Bool → Matrix κ κ ℂ) :
    t ⊗ₖ (∑ i, f i) = ∑ i, t ⊗ₖ f i := by
  simp only [Fintype.sum_bool,kronecker_add]

theorem together (h : relation η z P Q) (h' : relation η z P' Q') :
    relation η z (join P P') (join Q Q') := by
  intro a b d e
  simp only [join,Finset.sum_mul]
  simp only [Finset.mul_sum,Finset.smul_sum,← Matrix.mul_kronecker_mul]
  rw [rearrange,rearrange (fun i j k l =>
    R η z i j d e • ((Q b k * P a l) ⊗ₖ (Q' k j * P' l i)))]
  calc
    _ = ∑ k, ∑ l, (∑ i, ∑ j, R η z a b i j • (P i k * Q j l)) ⊗ₖ (P' k d * Q' l e) := by
      simp only [lsum,smul_kronecker]
    _ = ∑ i, ∑ j, (Q b j * P a i) ⊗ₖ (∑ k, ∑ l, R η z i j k l • (P' k d * Q' l e)) := by
      simp only [h a b,lsum,smul_kronecker,rsum,kronecker_smul]
      rw [rearrange]
    _ = _ := by
      simp only [h' _ _ d e,rsum,kronecker_smul]
      rw [Finset.sum_comm]

#print axioms together
end XXZ.StringsIX.Highest.Exchange
end
