import XXZ.Paper93BHOuter
import XXZ.Paper93BHSFill
import XXZ.Paper93BGBPhysical
import XXZ.Paper93BGBReal

/-! Appendix A.2 of the frozen 93B manuscript. Ordered complex sites.
The proof adapts the homogeneous calculation of PhaseFourSiteNodeRapid
and PhaseFourSiteNodeBounds in this project. -/
noncomputable section
open Complex Matrix Filter Finset
open scoped Topology Matrix.Norms.Operator
namespace XXZ.Paper93B.H
open Bethe Step33 Step37 Step37.FcWronskian Step60.Fusion Step61.Site Step61.Site.Node
open Step61.Site.Fusion Step61.Orbit Step61.Chart
set_option maxHeartbeats 1300000
variable {I : Type} [DecidableEq I] {n : ℕ} {z u r : ℂ} {P : Formula n}

open Step65.Det Step61.Site.Node Step65.Station
variable {m d : ℕ} {θ : FcSite n}

def scaled (P : Formula n) (m : ℕ) (θ : FcSite n) (j : Index n) (z : ℂ) : FcMat n :=
  scaleMatrix n (δ m z) (recovered P (z,θ)) j

/-- Matrix at the removable points, in the original spin basis. -/
def extended (P : Formula n) (m : ℕ) (θ : FcSite n) (j : Index n) (z : ℂ) : FcMat n :=
  fun i l => HS.fill (fun y => scaled P m θ j y i l) z

def Defined (P : Formula n) : Prop :=
  ∀ z, Pivots n z → ∀ θ, Eligible P z θ

lemma scaled_meromorphic (m : ℕ) (θ : FcSite n) (j : Index n) (i l : Word n) :
    Meromorphic (fun y => scaled P m θ j y i l) := by
  have hδ : Meromorphic (δ m) := fun y =>
    (show AnalyticAt ℂ (fun t => sinh (m*t)) y by fun_prop).meromorphicAt.div
      (analyticAt_sinh.meromorphicAt)
  rcases j with j|j
  · simp only [scaled,scaleMatrix,Sum.elim_inl,one_smul]
    exact applied_entries (P (.inl j)) θ i l
  simp only [scaled,scaleMatrix,Sum.elim_inr,Matrix.smul_apply,smul_eq_mul]
  exact hδ.mul (applied_entries (P (.inr j)) θ i l)

lemma scaled_regular (he : Eligible P z θ) (m : ℕ) (j : Index n) (i l : Word n) :
    AnalyticAt ℂ (fun y => scaled P m θ j y i l) z := by
  refine Step65.Station.analytic_entry (A:=scaled P m θ j) ?_ i l
  rcases j with j|j
  · change AnalyticAt ℂ (fun y => (1:ℂ) • recovered P (y,θ) (.inl j)) z
    simp only [one_smul]
    exact he.2 _
  change AnalyticAt ℂ (fun y => δ m y • recovered P (y,θ) (.inr j)) z
  exact (Family.delta (η:=id) analyticAt_id he.1 m).smul (he.2 _)

theorem on_regular (he : Eligible P z θ) (m : ℕ) (j : Index n) :
    extended P m θ j z = scaled P m θ j z := by
  ext i l
  exact HS.fill_eq (scaled_regular he m j i l).continuousAt

theorem at_node (hr : UnscaledRead P) (hel : Defined P) (hm : 2 ≤ m) (hn : m ≤ n)
    (hd : d.Coprime m) (h0 : 0 < d) (h1 : d < m)
    (ht : ∀ i, ‖θ i‖ ≤ 1/8) (j : Index n) (s t : Word n) :
    AnalyticAt ℂ (fun z => extended P m θ j z s t) (angle d m) ∧
    ‖extended P m θ j (angle d m) s t‖ ≤ Real.exp (320*n) ∧
    ‖deriv (fun z => extended P m θ j z s t) (angle d m)‖ ≤ Real.exp (320*n) := by
  let α := angle d m
  have hn' : 0 < n := by omega
  have hp := radius_pos hn'
  have hv (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hne : z ≠ α) : ∀ θ, Eligible P z θ :=
    hel z (Node.pivots hm hn hd hz hne)
  let f (z : ℂ) := extended P m θ j z s t
  have hA (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hi : z.re=0) (hne : z ≠ α) :
      ‖scaled P m θ j z s t‖ ≤ Real.exp (210*n) :=
    ordered hm hn hd h0 h1 hz hne hr (hv z hz hne) hi θ ht j s t
  have hh : ∀ᶠ z in 𝓝[≠] α, z.re=0 →
      ‖scaled P m θ j z s t‖ ≤ Real.exp (210*n) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds α hp),self_mem_nhdsWithin]
      with z hz hz' hi
    rw [Metric.mem_ball,dist_eq_norm] at hz
    exact hA z hz.le hi hz'
  obtain ⟨ha,_,h₀⟩ := HS.fill_axis (scaled_meromorphic (P:=P) m θ j s t α) (angle_re d m) hh
  have hD (z : ℂ) (hz : ‖z-α‖ ≤ radius n) : DifferentiableAt ℂ f z := by
    by_cases hne : z=α
    · subst z;exact ha.differentiableAt
    exact (HS.fill_regular (scaled_regular (hv z hz hne θ) m j s t)).differentiableAt
  have hI (z : ℂ) (hz : ‖z-α‖ ≤ radius n) (hi : z.re=0) : ‖f z‖ ≤ Real.exp (210*n) := by
    by_cases he : z=α
    · rw [he]; exact h₀
    unfold f
    rw [on_regular (hv z hz he θ)]
    exact hA z hz hi he
  have hC (z : ℂ) (hz : ‖z-α‖=radius n) :
      ‖f z‖ ≤ Real.exp (210*n+Real.exp (100*n)*radius n^2) := by
    have hne := sub_ne_zero.mp (norm_pos_iff.mp (hz.symm ▸ hp : 0 < ‖z-α‖))
    unfold f
    rw [on_regular (hv z hz.le hne θ)]
    exact outer_sites ht hm hn hd h0 h1 hz hr (hv z hz.le hne θ) j s t
  have hdv := Node.derivative (angle_re d m) hp (by linarith [radius_small hn'])
    (loss hn').1 hD hI hC
  have hg : 4 ≤ Real.exp 2 := by
    have h := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_two.le 2
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    exact h
  refine ⟨ha,h₀.trans (Real.exp_le_exp.mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])),hdv.trans ?_⟩
  calc
    _ ≤ Real.exp 2 * Real.exp (100*n) * Real.exp (210*n+1) := by gcongr
    _ ≤ _ := by
      rw [←Real.exp_add,←Real.exp_add,Real.exp_le_exp]
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn']

end XXZ.Paper93B.H
end

