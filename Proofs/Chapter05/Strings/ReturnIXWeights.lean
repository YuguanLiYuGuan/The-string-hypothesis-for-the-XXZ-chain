import StringsIX.ReturnIXPass
import StringsIX.ReturnIXOpen
import StringsIX.ReturnIXRestriction

/-! The endpoint signs are constant in the magnetization sector.
After division by the periodic Baxter sign they give the weights
m and 1. In the open chain the two signs cancel. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)

def endSign (a : Bool) := if a then c.phase^c.N else c.phase^c.L * c.phase^c.N
def endWeight (a : Bool) := if a then (1:ℂ) else c.m

theorem pow_phase (n : ℕ) : c.phase^n*c.phase^n = 1 := by
  rw [← mul_pow,c.phase_sq,one_pow]

theorem endSign_sq (a : Bool) : c.endSign a*c.endSign a = 1 := by
  cases a
  · change (c.phase^c.L*c.phase^c.N)*(c.phase^c.L*c.phase^c.N) = _
    rw [mul_mul_mul_comm,c.pow_phase,c.pow_phase,one_mul]
  exact c.pow_phase _

theorem sign_zero (hN : c.N ≤ c.L) :
    c.endSign false = (-1:ℂ)^(c.p*(c.L-c.N)) := by
  change c.phase^c.L*c.phase^c.N = _
  have h : c.phase^c.L = c.phase^(c.L-c.N)*c.phase^c.N := by
    rw [← pow_add,Nat.sub_add_cancel hN]
  rw [h,mul_assoc,c.pow_phase,mul_one,pow_mul]
  rfl

theorem sign_last : c.endSign true = (-1:ℂ)^(c.p*c.N) := by rw [pow_mul]; rfl

theorem signs_both {n : ℕ} (x : Bits n) :
    c.bitSign false x * c.bitSign true x = c.phase^n := by
  rw [bitSign,bitSign,← Finset.prod_mul_distrib]
  have h (i : Fin n) : c.spinSign false (x i) * c.spinSign true (x i) = c.phase := by
    cases x i <;> simp [spinSign]
  simp only [h,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem signs_down {n : ℕ} (x : Bits n) :
    c.bitSign true x = c.phase^(Bethe.numberDown x) := by
  rw [bitSign,Bethe.numberDown,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  cases x i <;> simp [spinSign]

theorem sign_sector (a : Bool) (i : c.Site) : c.bitSign a (c.wordAt i) = c.endSign a := by
  have h := c.signs_down (c.wordAt i)
  rw [word_down] at h
  cases a
  · change _ = c.phase^c.L*c.phase^c.N
    rw [← c.signs_both (c.wordAt i),h,mul_assoc,c.pow_phase,mul_one]
  exact h

theorem D_right (a : Bool) (T : c.Full) :
    c.sectorPart (T*c.diagonalD a c.L) = c.endSign a • c.sectorPart T := by
  ext i j
  rw [sectorPart_apply,diagonalD,Matrix.mul_diagonal,sign_sector,Matrix.smul_apply,smul_eq_mul,
    sectorPart_apply,mul_comm]

theorem D_left (a : Bool) (T : c.Full) :
    c.sectorPart (c.diagonalD a c.L*T) = c.endSign a • c.sectorPart T := by
  ext i j
  rw [sectorPart_apply,diagonalD,Matrix.diagonal_mul,sign_sector,Matrix.smul_apply,smul_eq_mul,
    sectorPart_apply]

def twistCoeff (i : c.Height) :=
  ((Q.twist c.b)^c.s)⁻¹ * Twisted.weight c.b c.s i / c.omega

def openCoeff (i j : c.Height) :=
  c.ends₀.weight c.v₀ 0 c.s i j / c.ends₀.coeff c.v₀ 0

theorem twist_weight (hp : c.per) (a : Bool) :
    c.twistCoeff (c.terminal a)*c.endSign a = c.endWeight a := by
  have ho : c.omega = c.phase^c.N := by simp [omega,hp,pow_mul,phase]
  have hm : c.m = c.phase^c.L / (Q.twist c.b)^c.s := by simp [m,hp,pow_mul,phase]
  have hn : c.phase^c.N ≠ 0 := by rw [← ho]; exact c.omega_ne
  have ht := pow_ne_zero c.s (Twisted.twist_ne c.b)
  cases a
  · simp only [twistCoeff,ho,terminal,Twisted.weight,Bool.false_eq_true,ite_false,
      Fin.val_zero,pow_zero,mul_one,endWeight,endSign,hm]
    field_simp
  simp only [twistCoeff,ho,terminal,Twisted.weight,ite_true,Fin.val_last,endWeight,endSign]
  field_simp

theorem open_weight (hp : c.per = false) (a : Bool) :
    c.openCoeff (c.terminal a) (c.terminal a) = c.endWeight a := by
  rw [openCoeff,c.open_weights,endWeight,m,hp]
  rfl

theorem endpoint_weights (a : Bool) :
    (if c.per then c.twistCoeff (c.terminal a)*c.endSign a
      else c.openCoeff (c.terminal a) (c.terminal a)*(c.endSign a*c.endSign a)) =
      c.endWeight a := by
  cases h : c.per
  · simp only [Bool.false_eq_true,ite_false,c.endSign_sq,mul_one]
    exact c.open_weight h a
  exact c.twist_weight h a

#print axioms XXZ.StringsIX.Resonance.Model.sign_zero
#print axioms XXZ.StringsIX.Resonance.Model.sign_sector
#print axioms XXZ.StringsIX.Resonance.Model.D_right
#print axioms XXZ.StringsIX.Resonance.Model.D_left
#print axioms XXZ.StringsIX.Resonance.Model.endpoint_weights
end XXZ.StringsIX.Resonance.Model
end
