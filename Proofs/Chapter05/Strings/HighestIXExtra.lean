import StringsIX.HighestIXPass
import StringsIX.CenterRatio
import StringsIX.ReturnIXSimilarity
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! Extra auxiliary site at zero spectral and weight variation.
Strict dominance holds on the real midline for arbitrary real source.
This is the extra site before inserting the temperature pairs. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 620000
variable (c : Model)
open XXZ.StringsIX.Returns

def extraSite (z : ℝ) : Sq (Fin c.s) :=
  (Real.exp (-z/2) : ℂ) • c.highest (false,false) 0 +
    (Real.exp (z/2) : ℂ) • c.highest (true,true) 0

def extraEntry (z : ℝ) (i : Fin c.s) : ℂ :=
  (Real.exp (-z/2) : ℂ) * (sinh (c.w/2-i.val*c.eta 0) / sinh (c.w/2)) +
  (Real.exp (z/2) : ℂ) * (sinh (c.w/2+i.val*c.eta 0) / sinh (c.w/2))

theorem extraSite_diagonal (z : ℝ) :
    c.extraSite z = Matrix.diagonal (c.extraEntry z) := by
  ext i j
  by_cases he : i = j
  · subst j
    simp [extraSite,highest,highestFull,highestRaw,Spin.opposite,c.scale_zero,
      extraEntry,div_eq_mul_inv]
    ring
  simp [extraSite,highest,highestFull,highestRaw,Spin.opposite,he]

theorem extraEntry_top (z : ℝ) : c.extraEntry z c.topHeight = ↑(2 * Real.cosh (z/2)) := by
  simp [extraEntry,topHeight,div_self c.bulk_ne,Real.cosh_eq,neg_div]
  ring

theorem extra_entry_nonzero (hp : c.p.Coprime c.s) (i : Fin c.s) (hi : i ≠ c.topHeight) :
    sinh (i.val * c.eta 0) ≠ 0 := by
  have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
  let j : c.Core := ⟨i.val-1,by omega⟩
  have he := c.midWeight_ne hp j
  rw [midWeight,Spin.p,show j.val+1=i.val by dsimp [j];omega] at he
  exact he

theorem extra_modulus {v d : ℂ} (hv : 2*v.im = Real.pi)
    (hd : d.re = 0) (hn : sinh d ≠ 0) : ‖sinh (v+d)‖ < ‖sinh v‖ := by
  have h := twice_norm_sq (v+d)
  have h₁ := twice_norm_sq v
  have h₂ := twice_norm_sq d
  rw [add_re,hd,add_zero,add_im,mul_add,hv,add_comm Real.pi,Real.cos_add_pi] at h
  rw [hv,Real.cos_pi] at h₁
  rw [hd,mul_zero,Real.cosh_zero] at h₂
  nlinarith [norm_nonneg (sinh v),norm_nonneg (sinh (v+d)),
    sq_pos_of_pos (norm_pos_iff.mpr hn)]

theorem extra_strict (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) (z : ℝ)
    (i : Fin c.s) (hi : i ≠ c.topHeight) :
    ‖c.extraEntry z i‖ < ‖c.extraEntry z c.topHeight‖ := by
  have hd : ((i.val:ℂ)*c.eta 0).re = 0 := by simp [eta]
  have hv : 2*(c.w/2).im = Real.pi := by simp [hw];ring
  have hn := c.extra_entry_nonzero hp i hi
  have H (r : ℝ) (d : ℂ) (ha : d.re=0) (hb : sinh d ≠ 0) :
      ‖(Real.exp r : ℂ)*(sinh (c.w/2+d)/sinh (c.w/2))‖ < Real.exp r := by
    rw [norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),norm_div]
    exact mul_lt_of_lt_one_right (Real.exp_pos _)
      ((div_lt_one (norm_pos_iff.mpr c.bulk_ne)).mpr (extra_modulus hv ha hb))
  have hm := H (-z/2) (-(i.val*c.eta 0)) (by simp [hd]) (by rw [sinh_neg];exact neg_ne_zero.mpr hn)
  rw [extraEntry_top,extraEntry,sub_eq_add_neg]
  refine lt_of_le_of_lt (norm_add_le _ _) ((add_lt_add hm (H (z/2) _ hd hn)).trans_le ?_)
  rw [norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), Real.cosh_eq, neg_div]
  exact le_of_eq (by ring)

#print axioms extraSite_diagonal
#print axioms extraEntry_top
#print axioms extra_strict
open Polynomial in
theorem extra_simple (hp : c.p.Coprime c.s) (hw : c.w.im = Real.pi) (z : ℝ) :
    rootMultiplicity (↑(2 * Real.cosh (z/2)) : ℂ) (c.extraSite z).charpoly = 1 := by
  classical
  let f := c.extraEntry z
  let i := c.topHeight
  let g := fun j => (Polynomial.X - Polynomial.C (f j))
  have hm : i ∈ Finset.univ := Finset.mem_univ _
  have ha : ¬ IsRoot (∏ j ∈ Finset.univ.erase i, g j) (f i) := by
    rw [IsRoot,Polynomial.eval_prod]
    refine Finset.prod_ne_zero_iff.mpr (fun j hj => ?_)
    rw [show g j = Polynomial.X - Polynomial.C (f j) by rfl,eval_sub,eval_X,eval_C]
    intro h
    exact (c.extra_strict hp hw z j (Finset.mem_erase.mp hj).1).ne
      (congrArg norm (sub_eq_zero.mp h).symm)
  have hn : ∏ j ∈ Finset.univ, g j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => X_sub_C_ne_zero (f j))
  rw [← c.extraEntry_top,c.extraSite_diagonal,Matrix.charpoly_diagonal]
  change rootMultiplicity (f i) (∏ j ∈ Finset.univ, g j) = 1
  rw [← Finset.mul_prod_erase _ _ hm] at hn ⊢
  rw [rootMultiplicity_mul hn,rootMultiplicity_eq_zero ha,Nat.add_zero]
  exact rootMultiplicity_X_sub_C_self

#print axioms extra_simple
end XXZ.StringsIX.Resonance.Model
end
