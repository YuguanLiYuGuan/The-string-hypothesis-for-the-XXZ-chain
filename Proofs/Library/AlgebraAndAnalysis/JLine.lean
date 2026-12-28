import XXZ.Paper93BIRegular
import XXZ.Paper93BHRProjection

/-! The affine direction that changes only the coefficients of f.
The site polynomial changes by P_R δf(ℓ), including its exact coefficient order. -/
noncomputable section
open Polynomial Filter
open scoped Topology
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Nearby Step61.Site Step61.Specialize
variable {n k m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {R f P : Word n → ℂ[X]}
set_option maxHeartbeats 1600000

open Step65.Orbits Step65.Orbits.Nodes Step65.Orbits.Rational

def embedLow (n : ℕ) (y : Values k 0) : Limit.Point n :=
  fun i => (basePoly k y).coeff i.val

theorem low_at (hk : k ≤ n) (y : Values k 0) (i : Var k 0) :
    embedLow n y (Limit.order hk (Nat.zero_le k) i) = y i := by
  exact congrFun (trim_base y) i

theorem upper_fixed (z : Limit.Point n) (y : Values k 0) (t : ℂ)
    (b : ℕ) (hb : 2*k ≤ b) :
    MvPolynomial.eval (z + t • embedLow n y) (Limit.variableAt n b) =
    MvPolynomial.eval z (Limit.variableAt n b) := by
  unfold Limit.variableAt
  split
  · simp [embedLow,base_coeff,hb.not_gt]
  simp

theorem move_f (hk : k ≤ n) (z : Limit.Point n) (y : Values k 0) (t : ℂ) :
    Limit.monicValue 0 (2*k) (z+t • embedLow n y) =
      Limit.monicValue 0 (2*k) z + Polynomial.C t * basePoly k y := by
  ext i
  rw [Limit.monic_coeff,coeff_add,Limit.monic_coeff,coeff_C_mul]
  by_cases hi : i < 2*k
  · have hj : i < 2*n := by omega
    simp [Limit.monicVar,Limit.variableAt,hi,hj,embedLow]
  simp [Limit.monicVar,hi,base_coeff]

theorem move_R (m : ℕ) (z : Limit.Point n) (y : Values k 0) (t : ℂ) :
    Limit.monicValue (2*k) (n-k*m) (z+t • embedLow n y) =
    Limit.monicValue (2*k) (n-k*m) z := by
  ext i
  rw [Limit.monic_coeff,Limit.monic_coeff,Limit.monicVar]
  split
  · exact upper_fixed z y t _ (by omega)
  split <;> simp

theorem move_H (m : ℕ) (z : Limit.Point n) (y : Values k 0) (t : ℂ) :
    Limit.hValue m k (z+t • embedLow n y) = Limit.hValue m k z := by
  ext i
  rw [Limit.h_coeff,Limit.h_coeff,Limit.hVar]
  split
  · exact upper_fixed z y t _ (by omega)
  simp

def sitePart (m k d : ℕ) (z : Limit.Point n) : Values n 0 :=
  fun i => siteMap n m k d z (baseIndex n i)

def perturbation (m k d : ℕ) (z : Limit.Point n) (y : Values k 0) :=
  Limit.prodForm (Complex.cosh (angle d m)) (n-k*m) (Limit.monicValue (2*k) (n-k*m) z) *
    (basePoly k y).comp (orbitEll m d)

theorem full_low (z : Limit.Point n) (i : Var n 0) :
    (Limit.monicValue 0 (2*n) z).coeff (baseIndex n i).val = z (baseIndex n i) := by
  simp [Limit.monic_coeff,Limit.monicVar,Limit.variableAt,(baseIndex n i).isLt]

theorem site_line (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    (z : Limit.Point n) (y : Values k 0) (t : ℂ) :
    sitePart m k d (z+t • embedLow n y) =
    sitePart m k d z + t • trim n (perturbation m k d z y) := by
  have hn := (Nat.le_mul_of_pos_right k (show 0 < m by omega)).trans hk
  have h : Limit.monicValue 0 (2*n) (siteMap n m k d (z+t • embedLow n y)) =
      Limit.monicValue 0 (2*n) (siteMap n m k d z) + Polynomial.C t * perturbation m k d z y := by
    rw [←eqn_site hm hd hk,←eqn_site hm hd hk,site_eq_W hm hd,site_eq_W hm hd,
      move_R,move_H,move_f hn,add_comp,mul_comp,C_comp,perturbation]
    ring
  funext i
  have h' := congrArg (fun P : ℂ[X] => P.coeff (baseIndex n i).val) h
  change (Limit.monicValue _ _ _).coeff (baseIndex n i).val = (_ + _ : ℂ[X]).coeff (baseIndex n i).val at h'
  rw [full_low,coeff_add,full_low,coeff_C_mul] at h'
  exact h'

theorem chart_site_part (hm : 2 ≤ m) (hd : d.Coprime m) (hk : k*m ≤ n)
    {U : ℂ[X]} (hu : U.degree < m) (he : Corrects m d U)
    (w : Normal n m k 0) (x : Param n m k 0) :
    atChart w d (angle d m,x) = sitePart m k d (encodeInput w d U x) := by
  have h : baseCoeffs (sitePart m k d (encodeInput w d U x)) =
      siteMap n m k d (encodeInput w d U x) := by
    funext i
    simp [baseCoeffs,sitePart]
  apply (baseEquiv n).injective
  rw [atChart,LinearEquiv.apply_symm_apply,output_site hm hd hk (Nat.zero_le k) hu he,←h,
    ←basePoly_eval,add_sub_cancel_right]
  rfl

end XXZ.Paper93B.Centre
