import XXZ.PhaseFourDetUnit
import XXZ.PhaseThreePrimitiveSimple

/-! Step 60 norm §1 and Step 65 §2. The divided differences in the
proof of Stacks Project tag 0BWD can be computed exactly for (F).
Since every coordinate is quadratic, the average of its two Jacobian
rows is a row of divided differences. We prove the diagonal and
off-diagonal evaluations on the actual positive-real spectrum. -/
noncomputable section
open Polynomial Complex Matrix
namespace XXZ.Step65.Det
open Step33 Step37 Step37.FcWronskian Step61.Fixed.Comparison
variable {n : ℕ}

def difference (z : ℂ) (x y : Index n → ℂ) : Matrix (Index n) (Index n) ℂ :=
  (1/2:ℂ) • (WeightedMap.jacobianAt (coordinate z) x + WeightedMap.jacobianAt (coordinate z) y)

theorem difference_mul (z : ℂ) (x y : Index n → ℂ) :
    difference z x y *ᵥ (y-x) = mapCoeff n z y - mapCoeff n z x := by
  rw [difference,smul_mulVec,add_mulVec,←fderiv_mapCoeff,←fderiv_mapCoeff]
  funext i
  let v := y-x
  obtain ⟨a,b,c,h⟩ := quadratic_site z x v
  let k := (finSumFinEquiv i).val
  have e (t : ℂ) : mapCoeff n z (x+t • v) i =
      a.coeff k + t * b.coeff k + t^2 * c.coeff k := by
    rw [mapCoeff,h,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul]
  have e₀ := e 0
  have e₁ := e 1
  have e₂ := e 2
  have e₃ := e (-1)
  rw [zero_smul,add_zero] at e₀
  rw [one_smul,show x+v=y by unfold v;abel] at e₁
  rw [two_smul,show x+(v+v)=y+(y-x) by unfold v;abel] at e₂
  rw [neg_one_smul,←sub_eq_add_neg] at e₃
  rw [Pi.smul_apply,smul_eq_mul,Pi.add_apply,centered_map,centered_map,
    show x+(y-x)=y by abel,show y-(y-x)=x by abel,Pi.sub_apply,e₀,e₁,e₂,e₃]
  ring

theorem difference_diagonal (z : ℂ) (x : Index n → ℂ) :
    (difference z x x).det = (J z x).det := by
  rw [difference,←two_smul ℂ,smul_smul,one_div,inv_mul_cancel₀ two_ne_zero,one_smul,det_J]

theorem difference_off {z : ℂ} {x y : Index n → ℂ} (he : site n z y = site n z x)
    (hn : y ≠ x) : (difference z x y).det = 0 := by
  have hc : mapCoeff n z y = mapCoeff n z x := by funext i;rw [mapCoeff,mapCoeff,he]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨y-x,sub_ne_zero.mpr hn,
    by rw [difference_mul,hc,sub_self]⟩

def delta (p q : Line n) :=
  (difference (cosh p.η) p.w q.w).det

theorem delta_frame (p : Frame n) (i j : Word n) :
    delta (p.line i) (p.line j) = diagonal (fun k => jdet (p.line k)) i j := by
  by_cases hij : i = j
  · subst j; rw [diagonal_apply_eq,delta,difference_diagonal];rfl
  rw [delta,diagonal_apply_ne _ hij]
  apply difference_off
  · rw [Line.site_eq,show (p.line i).η = (p.line j).η by rw [p.eta_eq,p.eta_eq],Line.site_eq]
  intro h
  exact hij (p.baxter_injective (congrArg (FcWronskian.A n) h.symm))

end XXZ.Step65.Det
