import StringsIX.QtmCloseResult

/-! Specialize the general block lengths to n temperature pairs
and one extra pair of dimension m+1. A nonzero real part of its
center suffices for all pair normalizations. The closure then has
one spectral input, at zero displacement only. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
namespace Extra

def size (n m : ℕ) (i : Fin (n+1)) := if i = Fin.last n then m else 1

def center (n : ℕ) (u : ℂ) (i : Fin (n+1)) := if i = Fin.last n then u else 0

def displacement (η : ℂ) (n : ℕ) (i : Fin (n+1)) : Variables (n+1) :=
  if i = Fin.last n then direction i else (2*sinh η) • direction i

theorem extra_direction (η : ℂ) (n : ℕ) :
    displacement η n (Fin.last n) = direction (Fin.last n) := by simp [displacement]

theorem thermal_direction (η : ℂ) {n : ℕ} (i : Fin n) :
    displacement η n i.castSucc = (2*sinh η) • direction i.castSucc := by
  simp [displacement,Fin.castSucc_ne_last]

theorem mass_eq (n m : ℕ) : mass (size n m) = n+m := by
  rw [mass,Fin.sum_univ_castSucc]
  simp [size,Fin.castSucc_ne_last]

theorem off_axis {x : ℂ} (hx : x.re ≠ 0) : sinh x ≠ 0 := by
  intro he
  rw [Complex.sinh] at he
  have hp := sub_eq_zero.mp ((div_eq_zero_iff.mp he).resolve_right two_ne_zero)
  have hh := congrArg (fun w : ℂ => ‖w‖) hp
  simp only [Complex.norm_exp,neg_re] at hh
  have hi : x.re = -x.re := Real.exp_injective hh
  exact hx (by linarith)

theorem good_center (α : Angle) (m : ℕ) {u : ℂ} (hu : u.re ≠ 0) :
    Good (Q.hyperbolic α.t) (m+1) (-u) := by
  rw [Good,neg_neg,phi,phi]
  change sinh ((u+((m+1:ℕ):ℂ)*α.η)/2) ≠ 0 ∧ sinh ((u-((m+1:ℕ):ℂ)*α.η)/2) ≠ 0
  have ht : α.η.re = 0 := by simp [Angle.η]
  constructor <;> apply off_axis <;>
    simpa [Complex.div_ofNat_re,Complex.mul_re,ht] using (div_ne_zero hu (two_ne_zero (α:=ℝ)))

theorem good_thermal (α : Angle) :
    Good (Q.hyperbolic α.t) (1+1) (-0) := by
  rw [Good,neg_neg,phi,phi]
  change sinh ((0+((1+1:ℕ):ℂ)*α.η)/2) ≠ 0 ∧ sinh ((0-((1+1:ℕ):ℂ)*α.η)/2) ≠ 0
  rw [show (0+((1+1:ℕ):ℂ)*α.η)/2 = α.η by push_cast;ring,
    show (0-((1+1:ℕ):ℂ)*α.η)/2 = -α.η by push_cast;ring,Complex.sinh_neg]
  exact ⟨α.nonzero,neg_ne_zero.mpr α.nonzero⟩

variable {n m : ℕ} {α : Angle} {u : ℂ} {z : ℝ}

theorem good (α : Angle) (n m : ℕ) (hu : u.re ≠ 0) (i : Fin (n+1)) :
    Good (Q.hyperbolic α.t) (size n m i+1) (-center n u i) := by
  unfold size center
  split_ifs
  · exact good_center α m hu
  exact good_thermal α

theorem positive (n : ℕ) (hm : 0 < m) (i : Fin (n+1)) : 0 < size n m i := by
  unfold size
  split_ifs <;> omega

theorem bounded (n : ℕ) (hm : m < α.s) (i : Fin (n+1)) : size n m i < α.s := by
  unfold size
  split_ifs
  · exact hm
  exact α.denom

abbrev Line (n m : ℕ) (α : Angle) (z : ℝ) (u : ℂ) :=
  Eigenline (size n m) α z (center n u)

theorem closure (hm : 0 < m) (hms : m < α.s) (hu : u.re ≠ 0)
    (hs : SimpleAtZero (W (size n m) α.η z (center n u))
      (distinguished (size n m)) (tensor (size n m) α.η)) :
    ∃ A : Line n m α z u, A.value 0 = 2*cosh ((z:ℂ)/2) ∧
      ∀ᶠ b in 𝓝 0, (∀ x, numberDown x ≠ n+m → (A.siteFrame b).w x = 0) ∧
      ∀ v, 1 ≤ v → v < α.s → ∀ y,
      A.q (α.s+v) y b = A.q (α.s-v) y b +
        2*(-1:ℂ)^(α.p*(n+m))*cosh ((α.s:ℂ)*z/2) * A.q v (y+α.s*α.η) b := by
  have he := closure_at_zero (positive n hm) (bounded n hms) (good α n m hu) hs
  rw [mass_eq] at he
  exact he

theorem mixed (A : Line n m α z u) (hm : 0 < m)
    {v : ℕ} (hv : 1 ≤ v) (hvs : v < α.s) (y : ℂ) (S : Finset (Fin (n+1))) :
    A.coeff (displacement α.η n) (α.s+v) y S =
      A.coeff (displacement α.η n) (α.s-v) y S +
        2*(-1:ℂ)^(α.p*(n+m))*cosh ((α.s:ℂ)*z/2) *
          A.coeff (displacement α.η n) v (y+α.s*α.η) S := by
  have he := A.mixed_closure (displacement α.η n) (positive n hm) hv hvs y S
  rw [mass_eq] at he
  exact he

end Extra

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.mass_eq
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.good
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.closure
#print axioms XXZ.StringsIX.QtmClose.Expansion.Extra.mixed
end XXZ.StringsIX.QtmClose
end
