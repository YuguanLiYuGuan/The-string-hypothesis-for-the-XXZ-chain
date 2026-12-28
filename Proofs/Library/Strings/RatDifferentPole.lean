import StringsIX.RatDifferentThermal
import Mathlib.Analysis.Meromorphic.Order

/-! Direct order and residue of the continued density at b=0.
The order is computed for the quotient of the original four factors. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {J : Impurity W.η} {t : ℝ}

theorem Res.order (h : Res f c) (hc : c ≠ 0) (hm : MeromorphicAt f 0) :
    meromorphicOrderAt f 0 = -1 := by
  have hid : MeromorphicAt (id : ℂ → ℂ) 0 := analyticAt_id.meromorphicAt
  have he := (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (hid.mul hm)).mp ⟨c,hc,h⟩
  rw [meromorphicOrderAt_mul hid hm,meromorphicOrderAt_id] at he
  have h₁ : (-1 : WithTop ℤ) + 1 = 0 := by norm_cast
  have hh := congrArg (fun n : WithTop ℤ => (-1:WithTop ℤ) + n) he
  simpa only [←add_assoc,h₁,zero_add,add_zero] using hh

theorem Impurity.Plucker.rate_meromorphic
    (h : J.Plucker (plus W) (minus W) 0) (hc : J.Constant t) (ht : 0 ≤ t)
    {d : ℕ} (hd : 0 < d) : MeromorphicAt (J.rate t d) 0 := by
  have hA := (J.analytic_b (-1) d (by omega) (by decide) (by omega)).meromorphicAt
  have hB := (J.analytic_b 1 d (by omega) (by decide) (by omega)).meromorphicAt
  have hC := (J.analytic_b (-1) 1 (by decide) (by decide) (by decide)).meromorphicAt
  have m := ((((hA.add ((plus_meromorphic W).mul (MeromorphicAt.const (chi t (d+1):ℂ) 0))).add
    (hB.add ((minus_meromorphic W).mul (MeromorphicAt.const (chi t (d-1):ℂ) 0)))).sub
      (hC.mul (MeromorphicAt.const (chi t d:ℂ) 0))).div (MeromorphicAt.const (chi t 2:ℂ) 0)).div
        (MeromorphicAt.const (chi t d:ℂ) 0)
  apply m.congr
  have hn := ofReal_ne_zero.mpr (chi_pos ht (show 0 < 2 by decide)).ne'
  filter_upwards [h.derivative d hd] with z hz
  have h₁ : J.F (-1) 1 z = (chi t 2:ℂ) := by rw [F,minor,hc _ _];norm_num
  have h₂ : J.F (-1) d z = (chi t (d+1):ℂ) := by rw [F,minor,hc _ _];congr 2
  have h₃ : J.F 1 d z = (chi t (d-1):ℂ) := by rw [F,minor,hc _ _];congr 2;omega
  rw [hc.at_zero,h₁,h₂,h₃,zero_mul,zero_mul,exp_zero,mul_one,mul_one] at hz
  simp only [Pi.div_apply,Pi.add_apply,Pi.sub_apply,Pi.mul_apply,rate]
  congr 1
  rw [div_eq_iff hn]
  linear_combination -hz

namespace Shape
variable (s : Shape)

def density (J : Impurity W.η) (z : ℂ) := s.N J z / s.R J z

def residue (W : Q.Weights) (t : ℝ) :=
  -W.s W.η * ((coefficient t s.d:ℂ) - coefficient t s.v) / s.scale

theorem pole (hw : W.s W.η ≠ 0) (h : J.Plucker (plus W) (minus W) 0)
    (hc : J.Constant t) (ht : 0 ≤ t) :
    MeromorphicAt (s.density J) 0 ∧ meromorphicOrderAt (s.density J) 0 = -1 ∧
      Res (s.density J) (s.residue W t) ∧ s.residue W t ≠ 0 := by
  have hd := s.v_lt.trans s.D_lt
  have hd₀ := s.hv.trans hd
  have hn : s.residue W t ≠ 0 :=
    div_ne_zero (residue_ne ht s.hv hd (neg_ne_zero.mpr hw)) s.hscale
  obtain ⟨hnz,he⟩ := (s.formula J).constant s.hv s.v_lt s.D_lt hc ht
  have eq : (fun z => (J.rate t s.d z - J.rate t s.v z + J.offset s.v s.D s.d z) / s.scale)
      =ᶠ[𝓝[≠] (0:ℂ)] s.density J := by
    filter_upwards [hnz,he] with z hd' he'
    rw [density,div_eq_div_iff s.hscale hd']
    exact he'.symm.trans (mul_comm _ _)
  have hm : MeromorphicAt (s.density J) 0 :=
    ((((h.rate_meromorphic hc ht hd₀).sub (h.rate_meromorphic hc ht s.hv)).add
      (J.offset_meromorphic s.hv s.v_lt s.D_lt)).div (MeromorphicAt.const s.scale 0)).congr eq
  obtain ⟨hp,hq⟩ := opposite_residues W hw
  have hr : Res (s.density J) (s.residue W t) :=
    ((residue_difference ht s.hv hd hp (by rw [neg_neg];exact hq)
      (h.first_variation hc ht hd₀) (h.first_variation hc ht s.hv)
      (hc.offset_continuous ht s.hv s.v_lt s.D_lt)).div_const s.scale).congr eq
  exact ⟨hm,hr.order hn hm,hr,hn⟩
end Shape

#print axioms XXZ.AnnalsGibbs.Distinct.Res.order
#print axioms XXZ.AnnalsGibbs.Distinct.Impurity.Plucker.rate_meromorphic
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.pole
end XXZ.AnnalsGibbs.Distinct
end
