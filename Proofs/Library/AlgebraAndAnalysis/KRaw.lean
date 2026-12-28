import XXZ.Paper93BKComplete

/-! The input C is an arbitrary array of 2n low coefficients, ordered by
Chart.baseIndex. Thus y = 0 corresponds to the monomial of degree 2n. -/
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


abbrev SiteVariables (n : ℕ) := ℂ × Values n 0

def rawPair (d : ℕ) (w : Normal n m k 0) (z : ℂ × Param n m k 0) :=
  baseRaw w d (z.1,scaleParam (δ m z.1) z.2)

theorem raw_joint (hm : 2 ≤ m) (hd : d.Coprime m) (w : Normal n m k 0)
    (x : Param n m k 0) : AnalyticAt ℂ (rawPair d w) (angle d m,x) := by
  have hf : AnalyticAt ℂ (δ m) (angle d m) :=
    Family.delta (η:=id) analyticAt_id (Nodes.xi_sinh hm hd) m
  have ha : AnalyticAt ℂ (fun z : ℂ × Param n m k 0 =>
      (z.1,scaleParam (δ m z.1) z.2)) (angle d m,x) := by
    have h₁ : AnalyticAt ℂ (Prod.snd : ℂ × Param n m k 0 → _) (angle d m,x) :=
      analyticAt_snd
    have h₂ := analyticAt_snd.comp h₁
    exact analyticAt_fst.prod ((analyticAt_fst.comp h₁).prod
      ((analyticAt_fst.comp h₂).prod ((hf.comp (f:=Prod.fst) analyticAt_fst).smul
        (analyticAt_snd.comp h₂))))
  exact (baseRaw_at w (by omega) d (scaleParam (δ m (angle d m)) x)).comp
    (f:=fun z : ℂ × Param n m k 0 => (z.1,scaleParam (δ m z.1) z.2)) (x:=(angle d m,x)) ha

def moveTarget (n : ℕ) (z : SiteVariables n) : ℂ × Limit.Point n :=
  (z.1,baseEquiv n z.2 + baseOffset n)

theorem move_zero (n : ℕ) (z : ℂ) : moveTarget n (z,0) = (z,baseOffset n) := by
  simp [moveTarget]

theorem move_analytic (n : ℕ) (z : SiteVariables n) : AnalyticAt ℂ (moveTarget n) z := by
  exact analyticAt_fst.prod
    ((((baseEquiv n).toLinearMap.toContinuousLinearMap.analyticAt _).comp
      (x:=z) (f:=Prod.snd) analyticAt_snd).add analyticAt_const)

theorem raw_original {w : Normal n m k 0} {p : Param n m k 0}
    (hm : 2 ≤ m) (hk : k*m ≤ n) {z : SiteVariables n}
    (hs : Complex.sinh z.1 ≠ 0) (hδ : δ m z.1 ≠ 0)
    (ho : output w d (z.1,p)=(moveTarget n z).2) :
    original n z.1 (unscaled n (δ m z.1)⁻¹ (rawPair d w (z.1,p))) = z.2 := by
  rw [output_regular (by omega) hs hδ hk] at ho
  exact (baseEquiv n).injective (add_right_cancel ho)

end XXZ.Paper93B.Centre
