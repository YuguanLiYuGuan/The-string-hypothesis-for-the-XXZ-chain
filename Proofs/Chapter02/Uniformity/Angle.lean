import AFQRatio
import AFQPoly
import AFQFrame
import AFQNonres

/-! At every nonresonant approximation, reverse the angle in the whole
analytic family and reselect a common nonvanishing chart for each column.
This argument never requires simplicity of the transfer eigenvalues. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open scoped Topology ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {per : Bool} {L M k s : ℕ} {t b d : ℝ}
  {V : Frame L M} {f : Values L M} {q : Coeff L M}
open scoped Real
open XXZ.AnnalsGibbs.TBA.Bridge.Lines

def reflectedValues (per : Bool) (f : Values L M) : Values L M :=
  fun i u => (if per then (-1:ℂ)^M else -1) * f i (-u)

def reflectedCoeffs (per : Bool) (j : Sector L M → Fin (M+1)) (q : Coeff L M) :
    Coeff L M := fun i => chartAt (j i) (flipQ per (q i))

theorem flipBranches (a : ℂ) (ha : a * a = 1)
    {B : ℝ → Frame L M} {τ : ℝ → Values L M} (h : Branches per L M t b d B τ) :
    Branches per L M (π-t) (flipField per L b) (-d)
      (fun r => flipFrame a ha (B (π-r))) (fun r => reflectedValues per (τ (π-r))) := by
  have hr : Tendsto (fun r : ℝ => π-r) (𝓝 (π-t)) (𝓝 t) := by
    have hπ : Continuous (fun r : ℝ => π-r) := continuous_const.sub continuous_id
    simpa only [sub_sub_cancel] using hπ.tendsto (π-t)
  filter_upwards [hr.eventually h] with r h0 i
  obtain ⟨he,ht,hB⟩ := h0 i
  have har : AnalyticAt ℝ (fun x : ℝ => π-x) r := analyticAt_const.sub analyticAt_id
  refine ⟨?_,fun u => analyticAt_const.mul ((ht (-u)).comp har),fun j => ?_⟩
  · intro u
    have h1 := flipFrame_eigen a ha he u
    rw [sub_sub_cancel] at h1
    exact h1
  · exact (flipFrame_analytic a ha (hB j)).comp har

theorem flipAtAngle (a : ℂ) (ha : a * a = 1) (h : AtAngle per L M t b d V f q)
    {j : Sector L M → Fin (M+1)} (hj : ∀ i, flipQ per (q i) (j i) ≠ 0) :
    AtAngle per L M (π-t) (flipField per L b) (-d) (flipFrame a ha V)
      (reflectedValues per f) (reflectedCoeffs per j q) := by
  obtain ⟨B,τ,c,_,rfl,rfl,rfl,hb,hc⟩ := h
  have hr : Tendsto (fun r : ℝ => π-r) (𝓝 (π-t)) (𝓝 t) := by
    have hπ : Continuous (fun r : ℝ => π-r) := continuous_const.sub continuous_id
    simpa only [sub_sub_cancel] using hπ.tendsto (π-t)
  have hbr := flipBranches a ha hb
  refine ⟨_,_,fun r => reflectedCoeffs per j (c (π-r)),j,by simp only [sub_sub_cancel],
    by simp only [sub_sub_cancel],by simp only [sub_sub_cancel],hbr,?_⟩
  let Q := fun i r => flipQ per (c (π-r) i)
  let E := fun i r => equation per L M r (flipField per L b) (-d) (reflectedValues per (τ (π-r)) i)
  have hu (i : Sector L M) : ∀ᶠ r in 𝓝 (π-t),
      AnalyticAt ℝ (fun x => chartAt (j i) (Q i x)) r ∧
      chartAt (j i) (Q i r) (j i) = 1 ∧
      (E i r).RealSolution (chartAt (j i) (Q i r)) := by
    refine flipQ_chart (per:=per) (L:=L) (t:=fun r => r) (b:=fun _ => flipField per L b)
      (d:=fun _ => -d) (f:=fun r => reflectedValues per (τ (π-r)) i)
      (q:=Q i) (j:=j i) (by simpa [Q] using hj i) ?_
    filter_upwards [hr.eventually hc] with r hx
    have har : AnalyticAt ℝ (fun x : ℝ => π-x) r := analyticAt_const.sub analyticAt_id
    have h1 := flipQ_solution (hx.1 i).2
    rw [sub_sub_cancel] at h1
    exact ⟨(flipQ_analytic per _).comp (((hx.2 i).1).comp har),h1⟩
  filter_upwards [hbr,eventually_all.mpr hu] with r he hv
  exact ⟨fun i => ⟨(he i).1,(hv i).2.2⟩,fun i => ⟨(hv i).1,(hv i).2.1⟩⟩

#print axioms flipAtAngle
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
