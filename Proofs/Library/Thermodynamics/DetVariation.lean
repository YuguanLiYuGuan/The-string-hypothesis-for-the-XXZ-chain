import XXZ.PhaseFourDetWronskian
import XXZ.FcEtale
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Differentiate (1) coefficient by coefficient. The free direction is
arbitrary in both inputs, with no differentiability assumption on the
Baxter equation or the transfer eigenbasis. -/
noncomputable section
open PowerSeries
namespace XXZ.Step65.Det
open Step37.FcWronskian
open Polynomial (aeval aeval_X aeval_C)

def Differentiates (f : ℂ → S) (a : S) : Prop :=
  ∀ i, HasDerivAt (fun t => coeff i (f t)) (coeff i a) 0

namespace Differentiates
variable {f g : ℂ → S} {a b : S}

theorem const (a : S) : Differentiates (fun _ => a) 0 := by
  intro i
  rw [map_zero]
  exact hasDerivAt_const _ _

theorem add (hf : Differentiates f a) (hg : Differentiates g b) :
    Differentiates (fun t => f t + g t) (a+b) := by
  intro i
  simp only [map_add]
  exact (hf i).add (hg i)

theorem sub (hf : Differentiates f a) (hg : Differentiates g b) :
    Differentiates (fun t => f t - g t) (a-b) := by
  intro i
  simp only [map_sub]
  exact (hf i).sub (hg i)

theorem mul (hf : Differentiates f a) (hg : Differentiates g b) :
    Differentiates (fun t => f t * g t) (a * g 0 + f 0 * b) := by
  intro i
  simp only [map_add,coeff_mul,← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum (fun j _ => (hf j.1).mul (hg j.2))

theorem left (hf : Differentiates f a) (c : S) :
    Differentiates (fun t => c * f t) (c * a) := by
  simpa only [zero_mul,zero_add] using (const c).mul hf

theorem flip (hf : Differentiates f a) :
    Differentiates (fun t => Odd.flip (f t)) (Odd.flip a) := by
  intro i
  simp only [Odd.flip,coeff_rescale]
  exact (hf i).const_mul _

theorem ofC {g : ℂ → ℂ} {r : ℂ} (hg : HasDerivAt g r 0) :
    Differentiates (fun t => C (g t)) (C r) := by
  intro i
  by_cases h : i = 0
  · simpa only [coeff_C,h,ite_true] using hg
  · simp only [coeff_C,ite_eq_right h]
    exact hasDerivAt_const _ _

theorem horner {k : ℕ} {x : ℂ → Fin k → ℂ} {v : Fin k → ℂ}
    (h : ∀ j, HasDerivAt (fun t => x t j) (v j) 0) (a : S) (c : ℂ) :
    Differentiates (fun t => aeval a (input k c (x t))) (aeval a (input k 0 v)) := by
  induction k with
  | zero =>
    simp only [input,aeval_C,map_zero]
    exact const _
  | succ k ih =>
    simp only [input,map_add,map_mul,aeval_X,aeval_C]
    exact ((ih (x:=fun t j => x t j.succ) (v:=fun j => v j.succ)
      (fun j => h j.succ)).left a).add (ofC (h 0))

theorem unique (hf : Differentiates f a) (hg : Differentiates f b) : a = b := by
  ext i
  exact (hf i).unique (hg i)
end Differentiates

variable {n : ℕ} (z : ℂ) (x v : Index n → ℂ)
def dQ := input n 0 (v ∘ Sum.inl)
def dT := input n 0 (v ∘ Sum.inr)
def dSite := input (n+n) 0 (fderiv ℂ (mapCoeff n z) x v ∘ finSumFinEquiv.symm)
def dP := aeval (plus z) (dQ v)
def dR := aeval (plus z) (dT v) + m z * dP z v

theorem along : HasDerivAt (fun t : ℂ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x

theorem site_deriv : Differentiates (fun t => aeval (y z) (site n z (x+t • v)))
    (aeval (y z) (dSite z x v)) := by
  have hd : HasDerivAt (fun t : ℂ => mapCoeff n z (x+t • v))
      (fderiv ℂ (mapCoeff n z) x v) 0 := by
    simpa only [zero_smul,add_zero] using!
      (differentiable_mapCoeff n z (x+(0:ℂ) • v)).hasFDerivAt.comp_hasDerivAt
        (f:=fun t : ℂ => x+t • v) 0 (along x v)
  simp_rw [site_reconstruct]
  exact Differentiates.horner (x:=fun t => mapCoeff n z (x+t • v) ∘ finSumFinEquiv.symm)
    (fun j => hasDerivAt_pi.mp hd (finSumFinEquiv.symm j)) (y z) 1

theorem column_deriv : 2 * m z * aeval (y z) (dSite z x v) =
    Odd.bracket (Odd.flip (P z x)) (Odd.flip (R z x)) (dP z v) (dR z v) +
    Odd.bracket (Odd.flip (dP z v)) (Odd.flip (dR z v)) (P z x) (R z x) := by
  have hp : Differentiates (fun t => P z (x+t • v)) (dP z v) :=
    Differentiates.horner (x:=fun t => (x+t • v) ∘ Sum.inl)
      (fun j => hasDerivAt_pi.mp (along x v) (Sum.inl j)) (plus z) 1
  have ht : Differentiates (fun t => aeval (plus z) (T n (x+t • v))) (aeval (plus z) (dT v)) :=
    Differentiates.horner (x:=fun t => (x+t • v) ∘ Sum.inr)
      (fun j => hasDerivAt_pi.mp (along x v) (Sum.inr j)) (plus z) 0
  have hr : Differentiates (fun t => R z (x+t • v)) (dR z v) := ht.add (hp.left (m z))
  have h := (hp.flip.mul hr).sub (hr.flip.mul hp)
  have k := (site_deriv z x v).left (2 * m z)
  simp_rw [← column,Odd.bracket] at k
  have e := k.unique h
  simp only [zero_smul,add_zero] at e
  rw [e,Odd.bracket,Odd.bracket]
  ring

end XXZ.Step65.Det
