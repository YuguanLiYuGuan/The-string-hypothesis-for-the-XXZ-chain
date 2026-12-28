import XXZ.Paper93BHQActual
import XXZ.Paper93BHRLines

/-! Proposition 3.6, final sentence. The regular Wronskian solutions
need no assumed physical realization. For a limit only the n lower
coefficients of Q have to converge, with no condition on T. -/
noncomputable section
open Complex Filter Polynomial Matrix
open scoped Topology
namespace XXZ.Paper93B.HQ
open Step33 Step34 Step37 Step37.FcWronskian Step61.Fixed.Comparison
  Step61.Site Step61.Site.Fusion Step65.Det
variable {n : ℕ} {α : ℂ} {x : ℝ} {w : Index n → ℂ}

theorem solution_circle (hn : 1 ≤ n) (hx : x ∈ Set.Ioo (-2:ℝ) 2)
    (he : x ∉ GB.exceptions n)
    (hw : site n ((x:ℂ)/2) w = X^(2*n))
    {z : ℂ} (hz : ‖z‖=(4*(n:ℝ))^2) :
    ‖(Q n w).eval (Step65.Orbits.Annulus.x z)‖ ≤ bound n := by
  have hx' := Step65.Station.param_eq hx
  have h := HR.regular_parameter hx he
  rw [hx'] at h
  rw [hx',mul_div_cancel_left₀ _ two_ne_zero] at hw
  obtain ⟨v,hv,hv'⟩ := HR.physical_line h hx' hw
  have hp := GA.pivots h
  obtain ⟨P,hP,hel⟩ := regular_read n
  have ht := hel _ hp.sinh_ne (pivot_all hp) 0
  exact regular_circle hn hP ht (Step65.Ray.pure _) hv (Step65.Station.action hP ht hv') hz

theorem solution_root (hn : 1 ≤ n) (hx : x ∈ Set.Ioo (-2:ℝ) 2)
    (he : x ∉ GB.exceptions n)
    (hw : site n ((x:ℂ)/2) w = X^(2*n)) {r : ℂ} (hr : (Q n w).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 :=
  GB.quadratic_root (Q_leading n w).1 hn (Q_leading n w).2 (by positivity)
    (fun _ hz => solution_circle hn hx he hw hz) hr

theorem limit_root {ι : Type} {l : Filter ι} [l.NeBot]
    {t : ι → ℝ} {u : ι → Index n → ℂ} {a : Fin n → ℂ}
    (hn : 1 ≤ n)
    (hu : ∀ᶠ i in l, t i ∈ Set.Ioo (-2:ℝ) 2 ∧ t i ∉ GB.exceptions n ∧
      site n ((t i:ℂ)/2) (u i) = X^(2*n))
    (ha : ∀ j : Fin n, Tendsto (fun i => u i (.inl j)) l (𝓝 (a j)))
    {r : ℂ} (hr : (input n 1 a).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  have hm : (input n 1 a).Monic ∧ (input n 1 a).natDegree = n :=
    Q_leading n (Sum.elim a (fun _ => 0))
  refine GB.quadratic_root hm.1 hn hm.2 (by positivity) ?_ hr
  intro z hz
  have ht : Tendsto (fun i => u i ∘ Sum.inl) l (𝓝 a) := tendsto_pi_nhds.mpr ha
  have hc : AnalyticAt ℂ (fun b => (input n 1 b).eval (Step65.Orbits.Annulus.x z)) a :=
    Step60.Free.Lifting.analytic_input n 1 (d:=id) (v:=fun _ => Step65.Orbits.Annulus.x z)
      (Step60.Free.Lifting.analytic_coord analyticAt_id) analyticAt_const
  apply le_of_tendsto (hc.continuousAt.norm.tendsto.comp ht)
  exact hu.mono fun _ h => solution_circle hn h.1 h.2.1 h.2.2 hz

theorem physical_root (hn : 1 ≤ n) (hi : α.re = 0)
    {v : Word n → ℂ} (hv : v ≠ 0)
    (hw : ∀ j : Fin n, EvalAt α v (fun p => p.w (.inl j)) (w (.inl j)))
    {r : ℂ} (hr : (Q n w).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  obtain ⟨P,hP⟩ := unscaled_read n
  refine actual_scalar_root hn hP hi hv (a:=w ∘ Sum.inl) ?_ hr
  intro j
  obtain ⟨M,hM,he⟩ := hw j
  rw [(first_center hn hP α j).eq hM]
  exact he

theorem data_root (hn : 1 ≤ n) {a : ℝ} (D : Step65.Physical.Data n a)
    (i : Word n) {r : ℂ} (hr : (Q n (D.w i)).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 :=
  physical_root hn (Step65.Ray.pure a)
    ((real_frame D.frame (Step65.Ray.parameter a).symm).2 i).ne
    (fun j => D.coordinates i (.inl j)) hr

variable {m d : ℕ} {O : Mat n} {H : ℂ → FcMat n} {A B : Word n → ℂ → ℂ[X]}
    {τ : Word n → ℂ → ℂ → ℂ}

theorem homogeneous_root (hn : 1 ≤ n) (h : Homogeneous n m d O H A B τ)
    (i : Word n) {r : ℂ} (hr : (A i (Step60.Fusion.angle d m)).IsRoot r) :
    ‖r‖ ≤ (16*(4*Real.exp 4))*(n:ℝ)^2 := by
  let β := Step60.Fusion.angle d m
  let a (j : Fin n) := (A i β).coeff j.val
  have ha : input n 1 a = A i β :=
    Isotropic.Q_pack (h.solution i).monic.self_of_nhds 0
  obtain ⟨P,hP⟩ := unscaled_read n
  refine actual_scalar_root hn hP (Step60.Fusion.angle_re d m)
    (h.frame.line i).ne (a:=a) ?_ (by rw [ha]; exact hr)
  intro j
  obtain ⟨N,hN,hg⟩ := (h.first j).continuation
  have hc := first_center hn hP β j
  let G := localMatrix H (fun k z => (A k z).coeff j.val)
  have he : HS.first P 0 j β = G β := by
    apply Matrix.ext
    intro s t
    have hh : (fun z => HS.first P 0 j z s t) =ᶠ[𝓝[≠] β] (fun z => G z s t) :=
      ((hc.1.unique hN β).trans hg).mono fun _ e => congrArg (fun M : FcMat n => M s t) e
    exact tendsto_nhds_unique ((hc.2 s t).continuousAt.continuousWithinAt.congr' hh)
      ((h.first j).regular s t).continuousAt.continuousWithinAt
  change HS.first P 0 j β *ᵥ Step61.Site.column H i β = a j • Step61.Site.column H i β
  rw [he]
  funext k
  have hx := congrArg (fun M : FcMat n => M k i) (h.first j).action.self_of_nhds
  rw [Matrix.mul_diagonal] at hx
  exact hx.trans (mul_comm _ _)

end XXZ.Paper93B.HQ
