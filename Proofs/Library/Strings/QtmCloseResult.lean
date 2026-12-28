import StringsIX.QtmCloseBranch
import StringsIX.QtmCloseSector

/-! Closure for arbitrary displacements in a neighborhood of the
scalar state, also for mixed derivatives in any fixed directions.
For the thermal pairs the direction is 2 sinh(η) times the unit
vector. For the extra pair it is the unit vector. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
variable {n : ℕ} {d : Fin n → ℕ} {α : Angle} {z : ℝ} {ζ : Variables n}

namespace Eigenline
variable (A : Eigenline d α z ζ)

theorem sector (hd : ∀ i, 0 < d i) :
    ∀ᶠ b in 𝓝 0, ∀ y, numberDown y ≠ mass d → (A.siteFrame b).w y = 0 :=
  A.simple.mono fun _ h => expanded_support d α hd (W_simple d h)

theorem monodromy_trace (hd : ∀ i, 0 < d i) :
    ∀ᶠ b in 𝓝 0, ∀ᶠ u in codiscrete ℂ,
      (monodromy (minor α.model z (A.siteFrame b) u) α.s).det = 1 ∧
      (monodromy (minor α.model z (A.siteFrame b) u) α.s).trace =
        2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2) := by
  filter_upwards [A.joint hd] with b hb
  exact frame_trace α.model α.coprime (B:=A.siteFrame b) (z:=z) hb
    ((blocks_length _ _).trans (total_pairs d))
    ((count_unpacked _ _ _).trans (number_pairs d))

theorem joint_analytic (D : ℕ) (y : ℂ) :
    AnalyticAt ℂ (fun p : Variables n × ℂ => A.q D p.2 p.1) (0,y) := by
  cases D with
  | zero =>
    change AnalyticAt ℂ (fun _ : Variables n × ℂ => (0:ℂ)) (0,y)
    exact analyticAt_const
  | succ k =>
    let m := multiplicity d
    have hx (i : Points m) : AnalyticAt ℂ
        (fun p : Variables n × ℂ => expand m α.η (centers α.η ζ p.1) i) (0,y) := by
      exact ((centers_analytic α.η ζ 0 i.1).comp (f:=Prod.fst)
        (x:=((0:Variables n),y)) analyticAt_fst).add analyticAt_const
    have hw (x : Points m → Bool) :
        AnalyticAt ℂ (fun p : Variables n × ℂ => lift m (A.w p.1) x) (0,y) :=
      ((analyticAt_pi_iff.mp A.analytic) (coords m x)).comp (f:=Prod.fst)
        (x:=((0:Variables n),y)) analyticAt_fst
    exact column_analytic (Q.hyperbolic α.t) z (blocks m (pairs n)) k
      (ξ:=fun p : Variables n × ℂ => expand m α.η (centers α.η ζ p.1))
      (y:=Prod.snd) (w:=fun p => lift m (A.w p.1)) hx analyticAt_snd hw
      (unpack m (distinguished d))

theorem regular (D : ℕ) (y : ℂ) : AnalyticAt ℂ (A.q D y) 0 :=
  (A.joint_analytic D y).comp (f:=fun b => (b,y)) (analyticAt_id.prod analyticAt_const)

variable {I : Type} [LinearOrder I] (e : I → Variables n)

def coeff (D : ℕ) (y : ℂ) (S : Finset I) := Jets.mixed e S (A.q D y) 0

theorem continuous (D : ℕ) (S : Finset I) :
    Continuous fun y => A.coeff e D y S :=
  Jets.continuous e (fun p : Variables n × ℂ => A.q D p.2 p.1) (A.joint_analytic D) S

private theorem scalar_mul (c : ℂ) (f : Variables n → ℂ) (S : Finset I) :
    Jets.mixed e S (c • f) = c • Jets.mixed e S f := by
  induction S using Finset.induction_on_min with
  | empty => rw [Jets.empty,Jets.empty]
  | insert i S hi ih =>
    rw [Jets.insert_min e hi,Jets.insert_min e hi,ih]
    funext u
    rw [Jets.partialAt,fderiv_const_smul_field]
    rfl

theorem mixed_closure (hd : ∀ i, 0 < d i) {v : ℕ} (hv : 1 ≤ v) (hvs : v < α.s)
    (y : ℂ) (S : Finset I) :
    A.coeff e (α.s+v) y S = A.coeff e (α.s-v) y S +
      2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2) * A.coeff e v (y+α.s*α.η) S := by
  let r := 2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2)
  let u := y+α.s*α.η
  have he : A.q (α.s+v) y =ᶠ[𝓝 0] A.q (α.s-v) y + r • A.q v u :=
    (A.closure hd).mono fun _ h => h v hv hvs y
  have ha : AnalyticAt ℂ (r • A.q v u) 0 :=
    (analyticAt_const (v:=r)).mul (A.regular v u)
  have h := (Jets.congr e he S).self_of_nhds
  rw [Jets.add e (A.regular _ _) ha,scalar_mul] at h
  exact h

end Eigenline

theorem closure_at_zero (hd : ∀ i, 0 < d i) (hm : ∀ i, d i < α.s)
    (hg : ∀ i, Good (Q.hyperbolic α.t) (d i+1) (-ζ i))
    (hs : SimpleAtZero (W d α.η z ζ) (distinguished d) (tensor d α.η)) :
    ∃ A : Eigenline d α z ζ, A.value 0 = character z ∧
      ∀ᶠ b in 𝓝 0, (∀ x, numberDown x ≠ mass d → (A.siteFrame b).w x = 0) ∧
      ∀ v, 1 ≤ v → v < α.s → ∀ y,
      A.q (α.s+v) y b = A.q (α.s-v) y b +
        2*(-1:ℂ)^(α.p*mass d)*cosh ((α.s:ℂ)*z/2) * A.q v (y+α.s*α.η) b := by
  obtain ⟨A⟩ := exists_line d α z hm hg hs
  refine ⟨A,?_,(A.sector hd).and (A.closure hd)⟩
  rw [Eigenline.value,A.init]
  exact zero_eigen d (fun i _ h => Pair.weights_ne α (hm i) h) z (denominator_ne d α hg)

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.sector
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.monodromy_trace
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.joint_analytic
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.continuous
#print axioms XXZ.StringsIX.QtmClose.Expansion.Eigenline.mixed_closure
#print axioms XXZ.StringsIX.QtmClose.Expansion.closure_at_zero
end XXZ.StringsIX.QtmClose
end
