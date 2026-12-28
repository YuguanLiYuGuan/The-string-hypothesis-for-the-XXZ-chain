import StringsIX.XiRates

/-! Strict intervals with recursive splits. The parameter is a point of
a preconnected path. The filters (e.g. the large-probability filters)
may be different at every point. Only deterministic scalar rates need
to be continuous. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Filter
open scoped Topology
set_option maxHeartbeats 850000

structure Data (T α : Type) [TopologicalSpace T] where
  start : T
  law : T → Filter α
  proper : ∀ t, (law t).NeBot
  q : T → α → ℕ → ℂ
  h : T → α → ℕ → ℂ
  s : T → α → ℝ
  scale : ∀ t, Tendsto (s t) (law t) atTop
  H : ℕ → ℝ
  edge : ∀ t k, Rate (law t) (s t) (fun x => h t x k) (H k)
  γ : ℝ
  pos : 0 < γ

namespace Data
variable {T α : Type} [TopologicalSpace T] {d : Data T α} {i k j : ℕ}

structure Pair (d : Data T α) (i j : ℕ) where
  len : i < j
  a : T → ℝ
  b : T → ℝ
  ca : Continuous a
  cb : Continuous b
  first : a d.start = origin (j-i) (d.H i) (d.H j)
  last : b d.start = origin (j-i) (d.H j) (d.H i)
  left : ∀ t, Rate (d.law t) (d.s t) (fun x => A (d.q t x) (d.h t x) i j) (a t)
  right : ∀ t, Rate (d.law t) (d.s t) (fun x => B (d.q t x) (d.h t x) i j) (b t)
  inversion : ∀ t, ∀ᶠ x in d.law t,
    ‖p (d.q t x) (d.h t x) i j - 1‖ ≤ Real.exp (-d.γ*d.s t x)

def Ready (e : d.Pair i j) : Prop :=
  j = i+1 ∨ ∃ c : T → ℝ, Continuous c ∧ c d.start < e.a d.start ∧
    c d.start < e.b d.start ∧
    ∀ t, Rate (d.law t) (d.s t) (fun x => C (d.q t x) (d.h t x) i j) (c t) ∧
      ∀ᶠ x in d.law t, C (d.q t x) (d.h t x) i j ≠ 0

def splitX (d : Data T α) (i k j : ℕ) (t : T) (x : α) :=
  xi (d.q t x) (d.h t x) i k j

theorem tolerance (d : Data T α) (t : T) :
    Tendsto (fun x => Real.exp (-d.γ*d.s t x)) (d.law t) (𝓝 0) :=
  Real.tendsto_exp_atBot.comp
    (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr d.pos) (d.scale t))

theorem Pair.regular (e : d.Pair i j) (t : T) :
    ∀ᶠ x in d.law t, p (d.q t x) (d.h t x) i j ≠ 0 := by
  filter_upwards [e.inversion t,
    (tolerance d t).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with x hx ht
  exact p_near hx ht.le

theorem select_small [PreconnectedSpace T]
    (l : d.Pair i k) (r : d.Pair k j) (p₀ : d.Pair i j)
    (hl : Ready l) (hr : Ready r) :
    ∀ t, Tendsto (d.splitX i k j t) (d.law t) (𝓝 0) := by
  rcases hl with h|⟨c,hc,_,hl₀,hcl⟩
  · exact fun t => tendsto_const_nhds.congr fun _ => (single_xi _ _ (.inl h)).symm
  rcases hr with h|⟨e,he,hr₀,_,her⟩
  · exact fun t => tendsto_const_nhds.congr fun _ => (single_xi _ _ (.inr h)).symm
  let g := fun t => c t + e t - (l.b t + r.a t)
  have hneg : g d.start < 0 := sub_neg.mpr (add_lt_add hl₀ hr₀)
  have rate (t : T) : Rate (d.law t) (d.s t) (d.splitX i k j t) (g t) := by
    apply xi_rate (hcl t).1 (her t).1 (l.right t) (r.left t)
    exact (hcl t).2.and ((her t).2.and ((l.regular t).and (r.regular t)))
  have aux (t : T) : Realized d.γ (g t) := by
    have := d.proper t
    apply select (d.scale t) (rate t)
    filter_upwards [l.inversion t,r.inversion t,p₀.inversion t,
      (tolerance d t).eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))]
      with x h1 h2 h3 h4
    exact actual_close l.len r.len h1 h2 h3 h4.le
  have cg : Continuous g := (hc.add he).sub (l.cb.add r.ca)
  intro t
  have ht := path isPreconnected_univ cg.continuousOn d.pos (Set.mem_univ _) hneg
    (fun u _ => aux u) t (Set.mem_univ _)
  have h : Tendsto (fun x => Real.log ‖d.splitX i k j t x‖) (d.law t) atBot := by
    apply ((show Tendsto _ _ _ from rate t).neg_mul_atTop
      (show g t < 0 by linarith [d.pos]) (d.scale t)).congr'
    filter_upwards [(d.scale t).eventually (eventually_gt_atTop 0)] with x hx
    exact div_mul_cancel₀ _ hx.ne'
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply (Real.tendsto_exp_atBot.comp h).congr'
  filter_upwards [h.eventually (eventually_lt_atBot 0)] with x hx
  exact Real.exp_log (norm_pos_iff.mpr (fun heq => by simp [heq] at hx))

#print axioms Pair.regular
#print axioms select_small
end Data
end XXZ.StringsIX.Segment
end
