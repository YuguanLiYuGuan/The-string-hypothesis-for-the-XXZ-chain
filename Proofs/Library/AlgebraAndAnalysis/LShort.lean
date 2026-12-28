import XXZ.Paper93BLPhysical
import XXZ.Paper93BGALocal

/-! The s>n case of joint analyticity. The possible pole is absent.
Use the finite-span argument of Paper93BHSJoint with the actual regular
entries, and impose no restriction on the angle other than Pivots. -/
noncomputable section
open Polynomial Filter Matrix
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.Centre
open Step33 Step34 Step37 Step37.FcWronskian Step60.Fusion Step61 Step61.Orbit Step61.Chart
open Step61.Auxiliary Step61.Site Step65.Det Step65.Station
variable {n m d : ℕ} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ} {U : Mat n} {W : ℂ → FcMat n}
    {P : Formula n} {e : ℂ → ℂ} {v : Word n → SiteVariables n → Values n 0}
set_option maxHeartbeats 1500000
open Complex HS

theorem short_pivots (hn : n < m) (hm : 2 ≤ m) (hd : d.Coprime m) :
    Pivots n (angle d m) :=
  ⟨by simpa using angle_regular (show 0 < m by omega) hd 1 (by omega) hm,
    fun k hk hk' => angle_regular (by omega) hd k hk (by omega)⟩

theorem extended_at_pivots (hel : H.Defined P) {α : ℂ} (hp : Pivots n α)
    (m : ℕ) (j : FcWronskian.Index n) (θ : FcSite n) :
    AnalyticAt ℂ (fun p : ℂ × FcSite n => H.extended P m p.2 j p.1) (α,θ) := by
  let M := fun p : ℂ × FcSite n => H.extended P m p.2 j p.1
  have ha (s t) : AnalyticAt ℂ (fun p => M p s t) (α,θ) := by
    let F (z : ℂ) (x : FcSite n) := H.scaled P m x j z s t
    let c (z : ℂ) : ℂ := Sum.elim (fun _ => 1) (fun _ => δ m z) j
    have hF : HasFiniteSpan F := by
      have hc : HasFiniteSpan (fun z (_ : FcSite n) => c z) := by
        simpa only [mul_one] using HasFiniteSpan.separated c (fun _ : FcSite n => 1)
      exact hc.mul (applied_span (P j) s t)
    have hA (z : ℂ) : AnalyticOnNhd ℂ (F z) Set.univ := by
      intro x _
      have hx : AnalyticAt ℂ (fun y => applied (P j) z y s t) x :=
        ((Matrix.entryLinearMap ℂ ℂ s t).toContinuousLinearMap.analyticAt _).comp
          (applied_sites (P j) z x trivial)
      exact (analyticAt_const (v:=c z)).mul hx
    refine joint_fill hF hA (Filter.univ_mem) ?_ θ
    exact fun x _ => ⟨_,H.scaled_regular (hel α hp x) m j s t,EventuallyEq.rfl⟩
  have hf : M = ∑ i, ∑ k, fun p => M p i k • Matrix.single i k (1 : ℂ) := by
    funext p
    simp only [Finset.sum_apply,Matrix.smul_single,smul_eq_mul,mul_one]
    exact Matrix.matrix_eq_sum_single _
  change AnalyticAt ℂ M _
  rw [hf]
  exact Finset.univ.analyticAt_sum fun i _ => Finset.univ.analyticAt_sum fun k _ =>
    (ha i k).smul analyticAt_const

end XXZ.Paper93B.Centre
