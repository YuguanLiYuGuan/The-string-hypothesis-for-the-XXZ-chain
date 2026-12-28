import AFZScale
import AFZOpBoundary

/-! The part of the edge depending on the length is the N-th power of
one scaled site weight. The remaining factor is nonzero on any fixed
regular test interval and its minimum there may depend on the interval. -/
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {R : Regime} {E : Set ℝ}

private theorem scaled_edge (Y : EndChart R.s R.c E) (e : Lim.Ends) (i n d : ℕ)
    (a : ℂ) {x : ℝ} (hx : x ∉ E) :
    (Y.y x:ℂ)^d * (Y.scale (Y.y x))^(e.r*n) * e.h R.s R.c (R.t*Complex.I) n i (x+a) =
      ((Y.y x:ℂ)^d * e.c₀ R.s R.c (R.t*Complex.I) i (x+a)) *
        (Y.ss (a/2+i*(R.t*Complex.I)) (Y.y x))^(e.r*n) := by
  rw [e.h_eq,Y.ss_eq _ x hx,mul_pow,
    show ((x:ℂ)+a)/2+i*(R.t*Complex.I) = x/2+(a/2+i*(R.t*Complex.I)) by ring]
  ring

theorem edge_good (Y : EndChart R.s R.c E) (O : Off R E) (sym : Sym R.s R.c)
    (e : Lim.Ends) (P : ∀ n, Measure (Ω n)) (i : ℕ) {a : ℂ} (ha : a.re = 0)
    (hnz : Y.ss (a/2+i*(R.t*Complex.I)) 0 ≠ 0)
    (hy : ∀ u v, (∀ x ∈ Icc u v, x ∉ E) → ContinuousOn Y.y (Icc u v)) :
    Y.Good P (fun n => e.r*n) (fun n _ => e.h R.s R.c (R.t*Complex.I) n i) a := by
  let η := (R.t:ℂ)*Complex.I
  let s := Y.ss (a/2+i*η)
  let b (x : ℝ) := e.c₀ R.s R.c η i (x+a)
  have hb : Y.Rep b := by
    unfold b
    cases e with
    | per z hz => exact Rep.const Y ((z^i)⁻¹)
    | op g g' => exact Y.rep_cOpen sym η g g' i a
  obtain ⟨B,hB,he⟩ := hb
  have hs : AnalyticAt ℂ s 0 := Y.ss_an _
  constructor
  · obtain ⟨d,C,r,hC,hr,h,_⟩ := uniform_edges (b := fun _ : Unit => B)
      (s := fun _ => s) (fun _ => hB) (fun _ => hs)
    refine ⟨d,C,r,hC.le,hr,fun n hn _ =>
      ⟨_,h () (e.r*n) hn,fun x hx hy' _ => ?_⟩⟩
    dsimp only
    rw [he x hx hy',scaled_edge Y e i n d a hx]
  obtain ⟨C,r,_,hr,H⟩ := common_disc (f := fun _ : Unit => s) (fun _ => hs)
  filter_upwards [size_spec 0 (C+1) hr] with q hq
  intro u v huv hvalid
  have hx : ∀ x ∈ Icc u v, x ∉ E := fun x h => (hvalid x h).1
  let U := {w : ℂ | w.re ∉ E}
  have hw : MapsTo (fun x : ℝ => (x:ℂ)+a) (Icc u v) U := by
    intro x h
    change ((x:ℂ)+a).re ∉ E
    simpa only [Complex.add_re,Complex.ofReal_re,ha,add_zero] using hx x h
  have hreg := Har.c₀_good e O.s O.c O.eta (U := U) (fun w h => O.reg w h) i
  have hc : ContinuousOn b (Icc u v) := hreg.2.continuousOn.comp
    (show ContinuousOn (fun x : ℝ => (x:ℂ)+a) (Icc u v) by fun_prop) hw
  let A (x : ℝ) := (Y.y x:ℂ)^q.1 * b x
  have hA : ContinuousOn (fun x => ‖A x‖) (Icc u v) :=
    ((((Complex.continuous_ofReal.comp_continuousOn (hy u v hx)).pow q.1).mul hc).norm)
  obtain ⟨x₀,h₀,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr huv.le) hA
  have hp : 0 < ‖A x₀‖ := norm_pos_iff.mpr (mul_ne_zero
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (abs_pos.mp (hvalid x₀ h₀).2.1)))
    (hreg.1 _ (hw h₀)))
  filter_upwards [(tendN P e.tendsto_rL).eventually (edge_lower hp C)] with p hlow
  intro x h
  have hball : (Y.y x:ℂ) ∈ closedBall (0:ℂ) r := by
    simpa using ((hvalid x h).2.2.trans hq.2.2.2)
  unfold wt
  rw [scaled_edge Y e i p.1 q.1 a (hx x h)]
  refine le_trans ?_ (hlow (A x) (s (Y.y x)) (hmin h) ((H () _ hball).2.2.1 hnz))
  rw [Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right hq.2.1 (by positivity)

#print axioms edge_good
end XXZ.AnnalsGibbs.TBA.Bridge.Six.EndChart
end
