import ProofAttain

/-! Simultaneous perturbation of the entire sector. At z=0 approach
by positive imaginary z before taking the rational limit. -/
noncomputable section
namespace XXZ.Annals55.BetheFrame
open Matrix Complex Filter
open AnnalsGibbs AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection (Frame Values Coeff normalize)
open scoped Topology ComplexConjugate
set_option maxHeartbeats 950000

variable {L M : ℕ} {l : List (Fin L)} {hl : l.Nodup} {hall : ∀ i, i ∈ l}
  {per : Bool} {z : ℂ} {t b d : ℝ} {V : Frame L M} {q : Coeff L M}

structure Sample (per : Bool) (M : ℕ) (hl : l.Nodup) (hall : ∀ i, i ∈ l) where
  z : ℂ
  θ : Fin L → ℂ
  t : ℝ
  b : ℝ
  d : ℝ
  B : Frame L M
  w : Values L M
  c : Coeff L M
  reg : Actual per hl hall z θ t b d B w c

theorem near_scale (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ, v ≠ 0 ∧ (conj v = v ∨ conj v = -v) ∧
      Limit.s v (I*t) ≠ 0 ∧ dist v z < ε ∧ OnScale z v := by
  by_cases h : z = 0
  · subst z
    have hc := (Limit.s_analytic 0 (I*t)).continuousAt.eventually_ne he
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp hc
    let r := min ε δ / 2
    have hr : 0 < r := by unfold r; positivity
    have h1 : r < min ε δ := half_lt_self (by positivity)
    have h2 : dist (I*r) 0 = r := by
      rw [dist_zero_right,norm_mul,norm_I,one_mul,norm_real,Real.norm_of_nonneg hr.le]
    exact ⟨I*r,mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hr.ne'),Or.inr (by simp),
      hd (Metric.mem_ball.mpr (h2.trans_lt (lt_min_iff.mp h1).2)),
      h2.trans_lt (lt_min_iff.mp h1).1,Or.inr ⟨rfl,r,hr,rfl⟩⟩
  exact ⟨z,h,hz,he,by simpa using hε,Or.inl ⟨h,rfl⟩⟩

theorem samples (per : Bool) (hM : M ≤ L) (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hz : conj z = z ∨ conj z = -z) (he : Limit.s z (I*t) ≠ 0) (b d : ℝ) :
    ∃ S : ℕ → Sample per M hl hall,
      Tendsto (fun n => (S n).z) atTop (𝓝 z) ∧ Tendsto (fun n => (S n).θ) atTop (𝓝 0) ∧
      Tendsto (fun n => (S n).t) atTop (𝓝 t) ∧ Tendsto (fun n => (S n).b) atTop (𝓝 b) ∧
      Tendsto (fun n => (S n).d) atTop (𝓝 d) ∧ (∀ n, OnScale z (S n).z) := by
  obtain ⟨ε,_,hε,h0⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  have hx (n) : ∃ s : Sample per M hl hall, dist s.z z < ε n ∧ dist s.θ 0 < ε n ∧
      dist s.t t < ε n ∧ dist s.b b < ε n ∧ dist s.d d < ε n ∧ OnScale z s.z := by
    obtain ⟨v,hv,hv',hv'',hr,hscale⟩ := near_scale hz he (hε n)
    obtain ⟨T,B,D,Θ,U,w,c,h1,h2,h3,h4,h5⟩ := near per hM hl hall hv hv' t b d hv'' (hε n)
    exact ⟨⟨v,Θ,T,B,D,U,w,c,h5⟩,hr,by simpa only [dist_zero_right] using h4,
      by simpa only [Real.dist_eq] using h1, by simpa only [Real.dist_eq] using h2,
      by simpa only [Real.dist_eq] using h3,hscale⟩
  choose S hs using hx
  have aux {X : Type} [MetricSpace X] {x : ℕ → X} {a : X} (h : ∀ n, dist (x n) a < ε n) :
      Tendsto x atTop (𝓝 a) :=
    Metric.tendsto_nhds.mpr fun _ hδ => (h0.eventually (gt_mem_nhds hδ)).mono
      fun n hn => (h n).trans hn
  exact ⟨S,aux fun n => (hs n).1,aux fun n => (hs n).2.1,aux fun n => (hs n).2.2.1,
    aux fun n => (hs n).2.2.2.1,aux fun n => (hs n).2.2.2.2.1,fun n => (hs n).2.2.2.2.2⟩

#print axioms near_scale
#print axioms samples
end XXZ.Annals55.BetheFrame
end
