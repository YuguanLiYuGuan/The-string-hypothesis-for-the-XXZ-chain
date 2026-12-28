import ProofSample

/-! Annals 2ceadfc, 02_spectrum.tex:28–88.
Adapt ProofBetheFrameNear and ProofSample by perturbing around the
specified real shifts in Coordinate.open_physical and periodic_physical.
No separation hypothesis is imposed on the target shifts. -/

noncomputable section
namespace XXZ.Annals55.BetheFrame.Inhomogeneous
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {z : ℂ} {t ε : ℝ}

/-- Physical site displacements regarded as complex spectral shifts. -/
def shifts (ξ : Fin L → ℝ) : Fin L → ℂ := fun i => ξ i

private theorem dist_lt {θ ξ : Fin L → ℝ} (hε : 0 < ε) (h : ∀ i, |θ i - ξ i| < ε) :
    dist (shifts θ) (shifts ξ) < ε := by
  rw [dist_eq_norm, pi_norm_lt_iff hε]
  intro i
  simpa only [shifts, Pi.sub_apply, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs] using h i

theorem near (per : Bool) (ξ : Fin L → ℝ) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : z ≠ 0) (hz' : conj z = z ∨ conj z = -z) (t b d : ℝ)
    (he : Limit.s z (I*t) ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (t' b' d' : ℝ) (θ : Fin L → ℂ) (B : Frame L M) (τ : Values L M) (c : Coeff L M),
      |t'-t| < ε ∧ |b'-b| < ε ∧ |d'-d| < ε ∧ dist θ (shifts ξ) < ε ∧ Actual per hl hall z θ t' b' d' B τ c := by
  cases per
  · obtain ⟨δ,hδ,hb⟩ := field_near hz he b hε
    obtain ⟨ρ,hρ,hd⟩ := field_near hz he d hε
    have he' := lt_min hε (lt_min hδ hρ)
    obtain ⟨a,x,y,θ,w,ha,hx,hy,hθ,hw⟩ := Coordinate.open_physical M hl hall z hz t
      (Limit.ratio z t b) (Limit.ratio z t d) ξ he'
    have hp (b x : ℝ) : conj (Limit.ratio z t b + I*x) = -(Limit.ratio z t b + I*x) := by
      rw [map_add,Limit.ratio_conj hz',map_mul,conj_I,conj_ofReal,neg_mul,neg_add]
    obtain ⟨B,τ,c,h⟩ := open_chain hM hl hall hz hz' (SiteAdjoint.of_real θ) a _ _
      (hp b x) (hp d y) w hw
    obtain ⟨ha₁,ha₂,ha₃⟩ := (show |a-t| < ε ∧ |a-t| < δ ∧ |a-t| < ρ by
      simpa only [lt_min_iff] using ha)
    exact ⟨a,_,_,_,B,τ,c,ha₁,hb a x ha₂ (lt_min_iff.mp (lt_min_iff.mp hx).2).1,
      hd a y ha₃ (lt_min_iff.mp (lt_min_iff.mp hy).2).2,
      dist_lt (θ:=θ) (ξ:=ξ) hε (fun i => (lt_min_iff.mp (hθ i)).1),h⟩
  obtain ⟨a,x,θ,w,ha,hx,hθ,hw⟩ := Coordinate.periodic_physical M hl hall z hz t b ξ hε
  obtain ⟨B,τ,c,h⟩ := periodic hM hl hall hz hz' (SiteAdjoint.of_real θ) a x d w hw
  exact ⟨a,x,d,_,B,τ,c,ha,hx,by simpa using hε,dist_lt (θ:=θ) (ξ:=ξ) hε hθ,h⟩


theorem samples (per : Bool) (ξ : Fin L → ℝ) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0) (b d : ℝ) :
    ∃ S : ℕ → Sample per M hl hall,
      Tendsto (fun n => (S n).z) atTop (𝓝 z) ∧ Tendsto (fun n => (S n).θ) atTop (𝓝 (shifts ξ)) ∧
      Tendsto (fun n => (S n).t) atTop (𝓝 t) ∧ Tendsto (fun n => (S n).b) atTop (𝓝 b) ∧
      Tendsto (fun n => (S n).d) atTop (𝓝 d) ∧ (∀ n, OnScale z (S n).z) := by
  obtain ⟨ε,_,hε,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hx (n) : ∃ s : Sample per M hl hall, dist s.z z < ε n ∧ dist s.θ (shifts ξ) < ε n ∧
      dist s.t t < ε n ∧ dist s.b b < ε n ∧ dist s.d d < ε n ∧ OnScale z s.z := by
    obtain ⟨v,hv,hv',hv'',hr,hscale⟩ := near_scale hz he (hε n)
    obtain ⟨T,B,D,Θ,U,w,c,h1,h2,h3,h4,h5⟩ := near per ξ hM hl hall hv hv' t b d hv'' (hε n)
    exact ⟨⟨v,Θ,T,B,D,U,w,c,h5⟩,hr,h4,
      by simpa only [Real.dist_eq] using h1, by simpa only [Real.dist_eq] using h2,
      by simpa only [Real.dist_eq] using h3,hscale⟩
  choose S hs using hx
  have aux {X : Type} [MetricSpace X] {x : ℕ → X} {a : X} (h : ∀ n, dist (x n) a < ε n) :
      Tendsto x atTop (𝓝 a) :=
    Metric.tendsto_nhds.mpr fun _ hδ => (h0.eventually (gt_mem_nhds hδ)).mono
      fun n hn => (h n).trans hn
  exact ⟨S,aux fun n => (hs n).1,aux fun n => (hs n).2.1,aux fun n => (hs n).2.2.1,
    aux fun n => (hs n).2.2.2.1,aux fun n => (hs n).2.2.2.2.1,fun n => (hs n).2.2.2.2.2⟩


#print axioms near
#print axioms samples
end XXZ.Annals55.BetheFrame.Inhomogeneous
end
