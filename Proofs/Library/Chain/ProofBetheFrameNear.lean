import ProofBetheFrameModel
import ProofCutFullPhysical

/-! Simultaneous approximation of all real physical parameters and the
zero shifts. With the scale fixed and nonzero, the boundary perturbations
can be required small in fields as well as ratios. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open scoped ComplexConjugate
set_option maxHeartbeats 650000

variable {L M : ℕ} {l : List (Fin L)} {z : ℂ} {t ε : ℝ}

theorem field_near (hz : z ≠ 0) (he : Limit.s z (I*t) ≠ 0) (b : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a x : ℝ, |a-t| < δ → |x| < δ →
      |field z a (Limit.ratio z t b + I*x) - b| < ε := by
  let F := fun y : ℝ × ℝ => field z y.1 (Limit.ratio z t b + I*y.2)
  have hc : ContinuousAt F (t,0) := by
    simp only [F,field,Limit.s_ne hz]
    fun_prop
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ,hδ,fun a x ha hx => ?_⟩
  have hd : dist (a,x) (t,(0 : ℝ)) < δ := by
    simpa only [Prod.dist_eq,Real.dist_eq,max_lt_iff,sub_zero] using And.intro ha hx
  simpa only [F,Real.dist_eq,ofReal_zero,mul_zero,add_zero,field_ratio he] using h hd

private theorem norm_lt {θ : Fin L → ℝ} (hε : 0 < ε) (h : ∀ i, |θ i - 0| < ε) :
    ‖fun i => (θ i : ℂ)‖ < ε := by
  rw [pi_norm_lt_iff hε]
  intro i
  simpa only [Complex.norm_real,Real.norm_eq_abs,sub_zero] using h i

theorem near (per : Bool) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (t b d : ℝ)
    (he : Limit.s z (I*t) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t' b' d' : ℝ) (θ : Fin L → ℂ) (B : Frame L M) (τ : Values L M) (c : Coeff L M),
      |t'-t| < ε ∧ |b'-b| < ε ∧ |d'-d| < ε ∧ ‖θ‖ < ε ∧ Actual per hl hall z θ t' b' d' B τ c := by
  cases per
  · obtain ⟨δ,hδ,hb⟩ := field_near hz he b hε
    obtain ⟨ρ,hρ,hd⟩ := field_near hz he d hε
    have he' := lt_min hε (lt_min hδ hρ)
    obtain ⟨a,x,y,θ,w,ha,hx,hy,hθ,hw⟩ := Coordinate.open_physical M hl hall z hz t
      (Limit.ratio z t b) (Limit.ratio z t d) 0 he'
    have hp (b x : ℝ) : conj (Limit.ratio z t b + I*x) = -(Limit.ratio z t b + I*x) := by
      rw [map_add,Limit.ratio_conj hz',map_mul,conj_I,conj_ofReal,neg_mul,neg_add]
    obtain ⟨B,τ,c,h⟩ := open_chain hM hl hall hz hz' (SiteAdjoint.of_real θ) a _ _
      (hp b x) (hp d y) w hw
    obtain ⟨ha₁,ha₂,ha₃⟩ := (show |a-t| < ε ∧ |a-t| < δ ∧ |a-t| < ρ by
      simpa only [lt_min_iff] using ha)
    exact ⟨a,_,_,_,B,τ,c,ha₁,hb a x ha₂ (lt_min_iff.mp (lt_min_iff.mp hx).2).1,
      hd a y ha₃ (lt_min_iff.mp (lt_min_iff.mp hy).2).2,
      norm_lt (θ:=θ) hε (fun i => (lt_min_iff.mp (hθ i)).1),h⟩
  obtain ⟨a,x,θ,w,ha,hx,hθ,hw⟩ := Coordinate.periodic_physical M hl hall z hz t b 0 hε
  obtain ⟨B,τ,c,h⟩ := periodic hM hl hall hz hz' (SiteAdjoint.of_real θ) a x d w hw
  exact ⟨a,x,d,_,B,τ,c,ha,hx,by simpa using hε,norm_lt (θ:=θ) hε hθ,h⟩

#print axioms field_near
#print axioms near
end XXZ.Annals55.BetheFrame
