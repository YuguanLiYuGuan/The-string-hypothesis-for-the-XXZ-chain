import StringsIX.RatDifferentResidue
import StringsIX.RatDifferentCharacters
import StringsIX.RatDifferentContinuation

/-! Zero coupling. After differentiating the Plücker identity the terms
from the three regular factors contribute a continuous remainder. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
variable {t : ℝ} {v d : ℕ} {X Y Z : ℂ → ℂ}

def FirstVariation (t : ℝ) (d : ℕ) (f g X : ℂ → ℂ) :=
  ∃ R, ContinuousAt R 0 ∧ ∀ᶠ z in 𝓝[≠] (0:ℂ),
    (chi t 2:ℂ) * chi t d * X z =
      (chi t (d+1):ℂ) * f z + (chi t (d-1):ℂ) * g z + R z

theorem first_variation_one (t : ℝ) (f g : ℂ → ℂ) : FirstVariation t 1 f g f := by
  have ho : chi t 0 = 0 := by simp [chi]
  have hi : chi t 1 = 1 := by
    by_cases h : t = 0
    · simp [chi,h]
    have hh : Real.sinh t ≠ 0 := by simpa using h
    simp [chi,h,hh]
  refine ⟨fun _ => 0,continuousAt_const,Eventually.of_forall fun z => ?_⟩
  simp [ho,hi]

theorem FirstVariation.limit (ht : 0 ≤ t) (hd : 0 < d)
    (hf : Res f c) (hg : Res g (-c)) (h : FirstVariation t d f g X) :
    Res X (c * coefficient t d) := by
  obtain ⟨R,hR,he⟩ := h
  have h₂ := ofReal_ne_zero.mpr (chi_pos ht (show 0 < 2 by decide)).ne'
  have h₁ := ofReal_ne_zero.mpr (chi_pos ht hd).ne'
  have hc := mul_ne_zero h₂ h₁
  have hr := (((hf.const_mul (chi t (d+1))).add
    (hg.const_mul (chi t (d-1)))).add (Res.of_continuous hR)).div_const
      ((chi t 2:ℂ)*chi t d)
  rw [show ((chi t (d+1):ℂ)*c + (chi t (d-1):ℂ)*(-c) + 0) / ((chi t 2:ℂ)*chi t d) =
    c * coefficient t d by unfold coefficient;push_cast;ring] at hr
  apply hr.congr
  filter_upwards [he] with z hz
  rw [← hz,mul_div_cancel_left₀ _ hc]

theorem residue_difference (ht : 0 ≤ t) (hv : 0 < v) (hd : v < d)
    (hf : Res f c) (hg : Res g (-c))
    (hx : FirstVariation t d f g X) (hy : FirstVariation t v f g Y) (hz : ContinuousAt Z 0) :
    Res (fun z => X z - Y z + Z z) (c * ((coefficient t d:ℂ) - coefficient t v)) := by
  rw [mul_sub]
  have h := ((hx.limit ht (hv.trans hd) hf hg).sub (hy.limit ht hv hf hg)).add
    (Res.of_continuous hz)
  rwa [add_zero] at h

theorem residue_ne (ht : 0 ≤ t) (hv : 0 < v) (hd : v < d) (hc : c ≠ 0) :
    c * ((coefficient t d:ℂ) - coefficient t v) ≠ 0 :=
  mul_ne_zero hc (sub_ne_zero.mpr fun he => (coefficient_lt ht hv hd).ne (ofReal_injective he))

variable {U : Set ℂ} {p : ℂ} {l r : ℝ} {T S : ℝ → ℝ}

theorem distinct_zero (hu : l < r) (hc : IsPreconnected U) (h₀ : U ∈ 𝓝[≠] (0:ℂ))
    (hU : ∀ x ∈ Set.Ioo l r, (x:ℂ)+p ∈ U)
    (R : Row T p l r U) (Q : Row S p l r U)
    (hn : AnalyticAt ℂ Q.N 0) (hq : AnalyticAt ℂ Q.D 0) (hnz : Q.D 0 ≠ 0)
    (hdn : ∀ᶠ z in 𝓝[≠] (0:ℂ), R.D z ≠ 0)
    (ht : 0 ≤ t) (hv : 0 < v) (hd : v < d) (hres : c ≠ 0)
    (hf : Res f c) (hg : Res g (-c))
    (hx : FirstVariation t d f g X) (hy : FirstVariation t v f g Y) (hz : ContinuousAt Z 0)
    (eq : ∀ᶠ z in 𝓝[≠] (0:ℂ), a * R.N z = (X z - Y z + Z z) * R.D z)
    (k : ℝ) : ¬ ∀ x ∈ Set.Ioo l r, T x = k * S x := by
  intro he
  have hh := proportional hu hc h₀ hU R Q k
    ((hq.continuousAt.eventually_ne hnz).filter_mono nhdsWithin_le_nhds) he
  apply (residue_difference ht hv hd hf hg hx hy hz).not_analytic (residue_ne ht hv hd hres)
    (g:=fun z => a*((k:ℂ)*Q.N z/Q.D z))
    (analyticAt_const.mul ((analyticAt_const.mul hn).div hq hnz))
  filter_upwards [hh,eq,hdn] with z h₁ h₂ hD
  apply mul_right_cancel₀ hD
  rw [← h₂,h₁,mul_assoc]

#print axioms XXZ.AnnalsGibbs.Distinct.first_variation_one
#print axioms XXZ.AnnalsGibbs.Distinct.FirstVariation.limit
#print axioms XXZ.AnnalsGibbs.Distinct.residue_difference
#print axioms XXZ.AnnalsGibbs.Distinct.residue_ne
#print axioms XXZ.AnnalsGibbs.Distinct.distinct_zero
end XXZ.AnnalsGibbs.Distinct
end
