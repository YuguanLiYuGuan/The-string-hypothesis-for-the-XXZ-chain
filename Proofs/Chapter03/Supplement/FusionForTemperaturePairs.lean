import AFJoint
import Bridge.StepsColLine

/- annals_final 3.10(ii). Thermal analytic expansion adapted from Bridge.Column.chainData. -/
set_option linter.ambiguousOpen false
set_option maxHeartbeats 1900000
noncomputable section
open Filter
open scoped Topology
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open StringsIX StringsIX.QtmClose
open Distinct (phi)
open Distinct.ColumnTrace
open XXZ.Bethe
open Step61.Site.Fusion (Aux)
open Step61.Site.Fusion.Spin (slot inc Space)
open StringsIX.QtmClose.Expansion
open AxisPair ExtraAxis
open Column (Qs Qs_add Qs_zero)
local notation "mult" => StringsIX.QtmClose.Expansion.multiplicity

open ExtraPair (lastFirst)
variable {W : Q.Weights} {z : ℝ} {n m : ℕ} {u : ℂ}


open Distinct.ColumnTrace.Charge.Grid.Cumulant (leading)

theorem fusion_thermal_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (z : ℝ) (n : ℕ) :
    ∃ V, ColFusion W z (fun _ : Fin n => 1) (fun _ => 0) V
      (fun lam => (thermal hW hw z n).frame (toBeta W lam)) (colT hW hw z n)
      (redT n (colT hW hw z n)) (thermalTr hW hw z n)
      (fun lam => leading hW hw z n (toBeta W lam)) ∧
      JointReduced V (redT n (colT hW hw z n)) := by
  obtain ⟨U,hf⟩ := fusion_thermal hW hw z n
  obtain ⟨ρ, hρ, M, -, h⟩ := good_ball hW hw z n
  set A := thermal hW hw z n
  have an : ∀ D (y : ℂ), ∀ lam ∈ Metric.ball (0 : Fin n → ℂ) ρ,
      AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n D p.1 p.2) (lam, y) := fun D y lam hl => by
    match D with
    | 0 =>
      have : (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n 0 p.1 p.2) = fun _ => 0 := funext fun p => congrFun (A.zero p.2) _
      rw [this]; exact analyticAt_const
    | m+1 =>
      have : (fun p : (Fin n → ℂ) × ℂ => colT hW hw z n (m+1) p.1 p.2) =
          fun p => column W z (shift W (toBeta W p.1)) (pairs n) m p.2 (A.w (toBeta W p.1)) A.x :=
        funext fun p => Frame.succ _ W z m p.2
      rw [this]
      have h1 : AnalyticAt ℂ (fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (lam, y) :=
        (toBeta_analytic n lam).comp (f := Prod.fst) (x := (lam, y)) analyticAt_fst
      exact column_analytic W z (pairs n) m (ξ := fun p : (Fin n → ℂ) × ℂ => shift W (toBeta W p.1)) (y := Prod.snd)
        (w := fun p => A.w (toBeta W p.1)) (fun i => AnalyticAt.comp (g := fun b => shift W b i)
          (f := fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (x := (lam, y))
          (shift_analytic W (toBeta W lam) i) h1) analyticAt_snd
        (fun u => AnalyticAt.comp (g := fun b => A.w b u) (f := fun p : (Fin n → ℂ) × ℂ => toBeta W p.1) (x := (lam, y))
          ((h lam hl).2.1 u) h1) A.x

  refine ⟨U ∩ Metric.ball 0 ρ, hf.mono (inter_mem hf.nhds (Metric.ball_mem_nhds 0 hρ))
    Set.inter_subset_left, fun D _ p hp => ?_⟩
  by_cases hD : D = 1
  · simp only [redT, hD, ite_true]
    exact analyticAt_const
  · simp only [redT, hD, ite_false]
    exact an D p.2 p.1 hp.1.2

theorem fusion_test_joint (hW : Physical W) (hw : W.s W.η ≠ 0) (hm : 1 ≤ m)
    (A : PairLine W n m z u)
    (hf : ∃ U, ColFusion W z (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A)
      (extraTr A) (fun lam => A.value (lastFirst n lam))) :
    ∃ V, ColFusion W z (extraK n m) (extraC n u) V (extraB A) (extraT A) (extraR A)
      (extraTr A) (fun lam => A.value (lastFirst n lam)) ∧ JointReduced V (extraR A) := by
  obtain ⟨U,hU⟩ := hf
  obtain ⟨V,hV,hs,h⟩ := extra_joint hW hw hm A hU
  exact ⟨V, hU.mono hV hs, h⟩

theorem fusion_extra_line_joint (hm : 1 ≤ m) (hu : u.re ≠ 0) (A : PairLine Q.rational n m z u) : ∃ U, ColFusion Q.rational z
    (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A) (fun lam => A.value (lastFirst n lam)) ∧ JointReduced U (extraR A) :=
  fusion_test_joint Physical.linear Complex.I_ne_zero hm A (fusion_extra_line hm hu A)

#print axioms fusion_extra_line_joint

theorem fusion_extra_circle_joint {t : ℝ} (ht : 0 < t) (hm : 1 ≤ m) (hu : Real.sin (u.re/2) ≠ 0) (A : PairLine (Q.trigonometric t) n m z u) :
    ∃ U, ColFusion (Q.trigonometric t) z (extraK n m) (extraC n u) U (extraB A) (extraT A) (extraR A) (extraTr A)
      (fun lam => A.value (lastFirst n lam)) ∧ JointReduced U (extraR A) :=
  fusion_test_joint (Physical.sin t) (trig_ne ht) hm A (fusion_extra_circle ht hm hu A)

#print axioms fusion_extra_circle_joint

theorem fusion_extra_angle_joint {t : ℝ} (hm : 1 ≤ m) (ht : ∀ j : ℕ, 1 ≤ j → j ≤ m → Real.sin (j*t) ≠ 0) (hu : u.re ≠ 0)
    (A : PairLine (Q.hyperbolic t) n m z u) : ∃ U, ColFusion (Q.hyperbolic t) z (extraK n m) (extraC n u) U
      (extraB A) (extraT A) (extraR A) (extraTr A) (fun lam => A.value (lastFirst n lam)) ∧ JointReduced U (extraR A) :=
  fusion_test_joint (Physical.sinh t) (by change Complex.sinh (Complex.I * t) ≠ 0; rw [mul_comm, Complex.sinh_mul_I, ← Complex.ofReal_sin]; exact mul_ne_zero (Complex.ofReal_ne_zero.2 (by simpa using ht 1 le_rfl hm)) Complex.I_ne_zero) hm A (fusion_extra_angle hm ht hu A)

#print axioms fusion_extra_angle_joint


#print axioms fusion_thermal_joint
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
