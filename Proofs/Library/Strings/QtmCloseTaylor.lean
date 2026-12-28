import StringsIX.QtmCloseFrame

/-! Closure of the actual finite Taylor arrays. Each factor
g_{s+v} and g_{s-v} picks up one copy of (-1)^p per pair.
The sign in the endpoint coefficient therefore cancels in the
normalized Taylor relation. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
variable (c : Resonance.Model) {n v : ℕ}

private theorem mixed_scale (t : ℂ) (f : Variables n → ℂ) (S : Finset (Fin n)) :
    Jets.mixed direction S (t • f) = t • Jets.mixed direction S f := by
  induction S using Finset.induction_on_min with
  | empty => rw [Jets.empty,Jets.empty]
  | insert i S hi ih =>
    rw [Jets.insert_min direction hi,Jets.insert_min direction hi,ih]
    funext u
    rw [Jets.partialAt,fderiv_const_smul_field]
    rfl

theorem QTM_coeff (hp : c.p.Coprime c.s) (z : ℝ) (hv : 1 ≤ v) (hvs : v < c.s)
    (y : ℂ) (S : Finset (Fin n)) :
    (QTM c z n).coeff (c.s+v) y S = (QTM c z n).coeff (c.s-v) y S +
      multiplier c.p c.s n z * (QTM c z n).coeff v (y+c.s*c.eta 0) S := by
  let A := QTM c z n
  let r := multiplier c.p c.s n z
  let u := y+c.s*c.eta 0
  have he : A.q (c.s+v) y =ᶠ[𝓝 0] A.q (c.s-v) y + r • A.q v u :=
    (QTM_closure c hp z n).mono fun _ h => h v hv hvs y
  have ha : AnalyticAt ℂ (r • A.q v u) 0 :=
    (analyticAt_const (v:=r)).mul (A.regular v u)
  have h := (Jets.congr direction he S).self_of_nhds
  rw [Jets.add direction (A.regular _ _) ha,mixed_scale] at h
  exact h

theorem matrix_closure (hp : c.p.Coprime c.s) (z : ℝ) (hv : 1 ≤ v) (hvs : v < c.s)
    (y : ℂ) (S : Finset (Fin n)) :
    let A := matrixCoefficients (shift_physical c) (shift_nonzero c) z n
    A.q (c.s+v) y S = A.q (c.s-v) y S + multiplier c.p c.s n z * A.q v (y+c.s*c.eta 0) S :=
  QTM_coeff c hp z hv hvs y S

theorem phi_period (y : ℂ) :
    phi (weights c) (y+2*c.s*c.eta 0) = c.phase * phi (weights c) y := by
  change sinh ((y+2*c.s*c.eta 0)/2) = c.phase * sinh (y/2)
  rw [show (y+2*c.s*c.eta 0)/2 = y/2+c.s*c.eta 0 by ring,
    c.orbit,Inversion.Reorder.Fusion.Ends.sinh_period]
  rfl

theorem upper_factor (v : ℕ) (y : ℂ) :
    gFactor (weights c) (c.s+v) y = c.phase * gFactor (weights c) v (y+c.s*c.eta 0) := by
  rw [gFactor,gFactor,shift_eta,Nat.cast_add,
    show -y+((c.s:ℂ)+v)*c.eta 0 = -(y+c.s*c.eta 0)+v*c.eta 0+2*c.s*c.eta 0 by ring,
    show -y-((c.s:ℂ)+v)*c.eta 0 = -(y+c.s*c.eta 0)-v*c.eta 0 by ring,
    phi_period,mul_assoc]

theorem lower_factor (hvs : v ≤ c.s) (y : ℂ) :
    gFactor (weights c) (c.s-v) y = c.phase * gFactor (weights c) v (y+c.s*c.eta 0) := by
  rw [gFactor,gFactor,shift_eta,Nat.cast_sub hvs,
    show -y+((c.s:ℂ)-v)*c.eta 0 = -(y+c.s*c.eta 0)-v*c.eta 0+2*c.s*c.eta 0 by ring,
    show -y-((c.s:ℂ)-v)*c.eta 0 = -(y+c.s*c.eta 0)+v*c.eta 0 by ring,
    phi_period,mul_assoc,mul_comm (phi _ _)]

private theorem scale_eq (a b t d g : ℂ) (n : ℕ) (hd : d ≠ 0) (hg : g ≠ 0) :
    (a+t*d^n*b)/(d*g)^n = a/(d*g)^n + t*(b/g^n) := by
  rw [add_div,mul_pow]
  have hd' := pow_ne_zero n hd
  have hg' := pow_ne_zero n hg
  field_simp

theorem QTM_normalized (hp : c.p.Coprime c.s) (z : ℝ) (hv : 1 ≤ v) (hvs : v < c.s)
    (y : ℂ) (hy : Good (weights c) v (y+c.s*c.eta 0)) (S : Finset (Fin n)) :
    (QTM c z n).coeff (c.s+v) y S / (gFactor (weights c) (c.s+v) y)^n =
      (QTM c z n).coeff (c.s-v) y S / (gFactor (weights c) (c.s-v) y)^n +
      2*cosh ((c.s:ℂ)*z/2)*((QTM c z n).coeff v (y+c.s*c.eta 0) S /
        (gFactor (weights c) v (y+c.s*c.eta 0))^n) := by
  have hm : multiplier c.p c.s n z = 2*cosh ((c.s:ℂ)*z/2)*c.phase^n := by
    rw [multiplier,pow_mul,Resonance.Model.phase]
    ring
  have hd : c.phase ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [QTM_coeff c hp z hv hvs,hm,upper_factor,lower_factor c hvs.le]
  exact scale_eq _ _ _ _ _ _ hd (mul_ne_zero hy.1 hy.2)

#print axioms XXZ.StringsIX.QtmClose.QTM_coeff
#print axioms XXZ.StringsIX.QtmClose.matrix_closure
#print axioms XXZ.StringsIX.QtmClose.upper_factor
#print axioms XXZ.StringsIX.QtmClose.lower_factor
#print axioms XXZ.StringsIX.QtmClose.QTM_normalized
end XXZ.StringsIX.QtmClose
end
