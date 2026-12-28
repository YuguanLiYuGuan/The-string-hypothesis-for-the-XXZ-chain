import StringsIX.LowerIXIdentify

/-! Differentiate the two traces entrywise before compression.
The derivative for the open chain has one term for the boundary
coefficient and two for the passes. The periodic twist is constant
along the physical arc. The sum formulas hold at every length. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)
open XXZ.StringsIX.Returns
variable {n : ℕ}

private theorem lower_sum_deriv {ι : Type} [Fintype ι]
    (A : ι → ℂ → Product.Physical n)
    (h : ∀ i x y, AnalyticAt ℂ (fun z => A i z x y) 0) :
    derivM (fun z => ∑ i, A i z) = ∑ i, derivM (A i) := by
  ext x y
  simp only [derivM,Matrix.sum_apply]
  exact (HasDerivAt.fun_sum (u:=Finset.univ)
    (fun i _ => (h i x y).differentiableAt.hasDerivAt)).deriv

def lowerPerTerm (n : ℕ) (i : c.Core) (κ : ℂ) : Product.Physical n :=
  c.lowerTwist i • c.lowerPass 1 i i κ

def lowerOpenTerm (n : ℕ) (i j : c.Core) (κ : ℂ) : Product.Physical n :=
  c.lowerMobile i j κ •
    (c.lowerPass (Fin.revPerm (n:=n)) i j κ * c.lowerPass (1 : Equiv.Perm (Fin n)) j i κ)

theorem lowerPerTerm_deriv (n : ℕ) (i : c.Core) :
    derivM (c.lowerPerTerm n i) =
      c.lowerTwist i • derivM (c.lowerPass (1 : Equiv.Perm (Fin n)) i i) := by
  ext x y
  exact ((c.diff_lower 1 i i x y).hasDerivAt.const_mul (c.lowerTwist i)).deriv

theorem lowerOpenTerm_deriv (n : ℕ) (i j : c.Core) :
    derivM (c.lowerOpenTerm n i j) =
      deriv (c.lowerMobile i j) 0 •
        (c.lowerPass (Fin.revPerm (n:=n)) i j 0 * c.lowerPass (1 : Equiv.Perm (Fin n)) j i 0) +
      c.lowerMobile i j 0 •
        (derivM (c.lowerPass (Fin.revPerm (n:=n)) i j) * c.lowerPass (1 : Equiv.Perm (Fin n)) j i 0 +
         c.lowerPass (Fin.revPerm (n:=n)) i j 0 * derivM (c.lowerPass (1 : Equiv.Perm (Fin n)) j i)) := by
  ext x y
  exact ((c.diff_lowerMobile i j).hasDerivAt.mul
    (Returns.mul_deriv (A:=c.lowerPass (Fin.revPerm (n:=n)) i j) (B:=c.lowerPass (1 : Equiv.Perm (Fin n)) j i)
      (c.diff_lower Fin.revPerm i j) (c.diff_lower 1 j i) x y)).deriv

theorem lowerOpenTerm_sum (n : ℕ) (i : c.Core) :
    derivM (fun κ => ∑ j, c.lowerOpenTerm n i j κ) =
      ∑ j, derivM (c.lowerOpenTerm n i j) :=
  lower_sum_deriv (c.lowerOpenTerm n i) (fun j x y => c.a_lowerOpen i j x y)

theorem lower_open_sum_analytic (i : c.Core) (x y : Bits n) :
    AnalyticAt ℂ (fun κ => (∑ j, c.lowerOpenTerm n i j κ) x y) 0 := by
  simp only [Matrix.sum_apply]
  exact Finset.analyticAt_fun_sum _ fun j _ => c.a_lowerOpen i j x y

theorem lowerTrace_deriv_periodic (hp : c.per) (n : ℕ) :
    derivM (c.lowerTrace n) =
      ∑ i, c.lowerTwist i • derivM (c.lowerPass (1 : Equiv.Perm (Fin n)) i i) := by
  have he : c.lowerTrace n = fun κ => ∑ i, c.lowerPerTerm n i κ := by
    funext κ
    simp only [lowerTrace,lowerPerTerm,ite_eq_left hp]
  rw [he,lower_sum_deriv (c.lowerPerTerm n) (fun i x y => c.a_lowerPeriodic i x y)]
  exact Finset.sum_congr rfl fun i _ => c.lowerPerTerm_deriv n i

theorem lowerTrace_deriv_open (hp : c.per = false) (n : ℕ) :
    derivM (c.lowerTrace n) =
      ∑ i, ∑ j, (deriv (c.lowerMobile i j) 0 •
        (c.lowerPass (Fin.revPerm (n:=n)) i j 0 * c.lowerPass (1 : Equiv.Perm (Fin n)) j i 0) +
        c.lowerMobile i j 0 •
          (derivM (c.lowerPass (Fin.revPerm (n:=n)) i j) * c.lowerPass (1 : Equiv.Perm (Fin n)) j i 0 +
           c.lowerPass (Fin.revPerm (n:=n)) i j 0 * derivM (c.lowerPass (1 : Equiv.Perm (Fin n)) j i))) := by
  have he : c.lowerTrace n = fun κ => ∑ i, ∑ j, c.lowerOpenTerm n i j κ := by
    funext κ
    simp only [lowerTrace,lowerOpenTerm,hp,Bool.false_eq_true,ite_false]
  rw [he,lower_sum_deriv (fun i κ => ∑ j, c.lowerOpenTerm n i j κ)
      (fun i x y => c.lower_open_sum_analytic i x y)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [c.lowerOpenTerm_sum]
  exact Finset.sum_congr rfl fun j _ => c.lowerOpenTerm_deriv n i j

theorem lowerTrace_zero_periodic (hp : c.per) (hc : c.p.Coprime c.s) (n : ℕ) :
    c.lowerTrace n 0 =
      ∑ i, c.lowerTwist i • c.coreRow (1 : Equiv.Perm (Fin n)) i i := by
  simp only [lowerTrace,ite_eq_left hp,c.lower_diagonal hc]

theorem lowerTrace_zero_open (hp : c.per = false) (hc : c.p.Coprime c.s) (n : ℕ) :
    c.lowerTrace n 0 =
      ∑ i, ∑ j, (c.ends₀.weight c.v₀ 1 (c.s-2) i j / c.ends₀.coeff c.v₀ 0) •
        (c.coreRow (Fin.revPerm (n:=n)) i j * c.coreRow (1 : Equiv.Perm (Fin n)) j i) := by
  simp only [lowerTrace,hp,Bool.false_eq_true,ite_false,c.lowerMobile_zero hp,c.lower_product hc]

theorem lowerTrace_deriv_length (L N n : ℕ) :
    derivM (({c with L := L,N := N} : Model).lowerTrace n) = derivM (c.lowerTrace n) := by
  rw [c.lowerTrace_length]

#print axioms XXZ.StringsIX.Resonance.Model.lowerPerTerm_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lowerOpenTerm_deriv
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_deriv_periodic
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_deriv_open
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_zero_periodic
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_zero_open
#print axioms XXZ.StringsIX.Resonance.Model.lowerTrace_deriv_length
end XXZ.StringsIX.Resonance.Model
end
