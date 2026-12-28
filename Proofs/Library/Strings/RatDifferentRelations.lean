import StringsIX.RatDifferentSource
import StringsIX.RatDifferentWindow

/-! The two uses of Plücker and the extra site of dimension one.
The dimensions 1 and 0 are included by allowing equal middle
or last indices. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {i j : ℤ} {z : ℂ}

namespace Source

structure Identities (P : Source W t) : Prop where
  one : ∀ y, Good W 1 y → ∀ᶠ u in 𝓝 t, P.Z u 1 y =
    exp (u * site (phi W) W.η (W.s W.η) y)
  plucker : ∀ i j k l : ℤ, i ≤ j → j ≤ k → k ≤ l → ∀ z,
    clean W i z → clean W j z → clean W k z → clean W l z → ∀ᶠ u in 𝓝 t,
    minor (P.Z u) W.η i k z * minor (P.Z u) W.η j l z =
      minor (P.Z u) W.η i l z * minor (P.Z u) W.η j k z +
      minor (P.Z u) W.η k l z * minor (P.Z u) W.η i j z

variable {P : Source W t}

theorem Identities.plus (h : P.Identities) (h₀ : clean W 0 z) (h₁ : clean W 1 z) :
    ∀ᶠ u in 𝓝 t, minor (P.Z u) W.η 0 1 z = exp (u * Distinct.plus W z) := by
  have he := h.one _ (show Good W 1 (z+W.η) by
    simpa using good_pair (show (0:ℤ) ≤ 1 by decide) h₀ h₁)
  simpa [minor,Distinct.plus] using he

theorem Identities.minus (h : P.Identities) (hm : clean W (-1) z) (h₀ : clean W 0 z) :
    ∀ᶠ u in 𝓝 t, minor (P.Z u) W.η (-1) 0 z = exp (u * Distinct.minus W z) := by
  have he := h.one _ (show Good W 1 (z-W.η) by
    simpa [sub_eq_add_neg] using good_pair (show (-1:ℤ) ≤ 0 by decide) hm h₀)
  simpa [minor,Distinct.minus,sub_eq_add_neg] using he

theorem pair_deriv (P : Source W t) (hij : i ≤ j) (hi : clean W i z) (hj : clean W j z) :
    HasDerivAt (fun u => minor (P.Z u) W.η i j z) (minor P.Zb W.η i j z) t :=
  P.deriv _ _ (good_pair hij hi hj)

def Identities.family (h : P.Identities) (hw : Separated W 0) :
    (P.impurity hw).Family t (Distinct.plus W) (Distinct.minus W) where
  Z := P.Z
  at_t := rfl
  deriv := by
    intro i j hij
    filter_upwards [clean_eventually hw.nonzero i,clean_eventually hw.nonzero j] with z hi hj
    exact P.pair_deriv hij hi hj
  relation := by
    intro d hd
    filter_upwards [clean_eventually hw.nonzero (-1),clean_eventually hw.nonzero 0,
      clean_eventually hw.nonzero 1,clean_eventually hw.nonzero d] with z hm h₀ h₁ hd'
    filter_upwards [h.plucker (-1) 0 1 d (by decide) (by decide) (by omega) z hm h₀ h₁ hd',
      h.plus h₀ h₁,h.minus hm h₀] with u hu hp hn
    rwa [hp,hn] at hu

theorem Identities.determinant (h : P.Identities) (hw : Separated W 0) (s : Shape) :
    s.Determinant (P.impurity hw) := by
  have hv := s.hv
  have hd := s.v_lt.trans s.D_lt
  filter_upwards [clean_eventually hw.nonzero (-1),clean_eventually hw.nonzero 1,
    clean_eventually hw.nonzero s.v,clean_eventually hw.nonzero s.d] with z hm h₁ hv' hd'
  have he := (h.plucker (-1) 1 s.v s.d (by decide) (by omega) (by omega) z hm h₁ hv' hd').self_of_nhds
  change minor (P.Z t) W.η (-1) s.d z * minor (P.Z t) W.η 1 s.v z -
    minor (P.Z t) W.η (-1) s.v z * minor (P.Z t) W.η 1 s.d z =
      -minor (P.Z t) W.η s.v s.d z * minor (P.Z t) W.η (-1) 1 z
  rw [he]
  ring

end Source

#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.plus
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.minus
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.family
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.determinant
end XXZ.AnnalsGibbs.Distinct
end
