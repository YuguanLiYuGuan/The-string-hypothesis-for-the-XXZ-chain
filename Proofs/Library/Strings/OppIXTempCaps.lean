import StringsIX.OppFiniteLimit
import StringsIX.OppIXTempBulk

/-! The quotient estimates and the Gibbs cut constant are uniform on a
compact family of interactions. At a fixed spectral point, all other
entries of Opp.Caps are bounds in the ordinary operator norm and are
unchanged when b and z vary. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Filter hiding join
open scoped Topology Matrix.Norms.L2Operator
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 570000
variable {M n : ℕ} {η u : ℂ} {hp : Interior M η} {c : Model} {Δ z : ℝ}
open Step61.Site.Fusion.Spin.MetricForm.Line
open AnnalsGibbs.Inversion
open Complex (I)
variable {phaseBit : Bool} {b w t x y B K δ : ℝ} {v : ℂ}
open XXZ.StringsIX.Returns

theorem Caps.change_state {a s D B' K' g : ℝ}
    (h : Caps hp u b z Δ B K δ) (hB : B ≤ B') (hK : 0 < K') (hg : 0 < g)
    (hk : Cut (rootAt a s D) K')
    (hr : ∀ n i j, Both (rootAt a s D) (resid hp u n i j) (B' * Real.exp (-g*n))) :
    Caps hp u a s D B' K' g := by
  refine ⟨h.pos.trans_le hB,hK,hg,hk,fun i => (h.unit i).trans hB,
    fun n i => (h.row n i).trans hB,fun n i j => (h.norm n i j).trans hB,hr,?_,?_,?_⟩
  · intro n d i j
    exact (h.der n d i j).trans (by gcongr)
  · intro n d i
    exact (h.col n d i).trans (by gcongr)
  · intro n d
    exact (h.tr n d).trans (by gcongr)

theorem strict_caps_compact {T : Type} [TopologicalSpace T] [CompactSpace T]
    {a s D : T → ℝ} (ha : Continuous a) (hs : Continuous s) (hD : Continuous D)
    (hy : PassNorm.Admissible (M+1) phaseBit t y) (hx : x ≠ 0)
    (hp : Interior (M+1) (anisotropy t)) :
    ∃ B K δ : ℝ, ∀ p, Caps hp (point (M+1) phaseBit t x y) (a p) (s p) (D p) B K δ := by
  let u := point (M+1) phaseBit t x y
  obtain ⟨R,_,_,hR⟩ := strict_caps 0 0 0 hy hx hp
  obtain ⟨J,hJ⟩ := Gibbs.Bond.compact_size ha hs hD
  obtain ⟨_,hρ⟩ := Gibbs.Bond.free_actual ha hs hD
  obtain ⟨W,g,hW,hg,hw⟩ := ScalarQuotient.compact_free_decay (M:=M)
    (show Continuous (fun _ : Unit => t) from continuous_const)
    (show Continuous (fun _ : Unit => x) from continuous_const)
    (show Continuous (fun _ : Unit => y) from continuous_const)
    (fun _ => hy) (fun _ => hx) hρ
  obtain ⟨F,_,hf⟩ := rem_free hp u
  refine ⟨max R (F*W),cutConstant J,g,fun p =>
    hR.self_of_nhds.change_state (le_max_left ..) (cutConstant_pos J) hg (xxz_cut (hJ p)) ?_⟩
  intro n i j
  have h₁ := hf n (rootAt (a p) (s p) (D p)) (Product.order false n)
    (W * Real.exp (-g*n)) (by positivity) (hw () p n false) i j
  rw [← mul_assoc] at h₁
  exact (Both.of_add h₁).le (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_pos _).le)

theorem strict_caps_temp (b z Δ : ℝ) (hy : PassNorm.Admissible (M+1) phaseBit t y)
    (hx : x ≠ 0) (hp : Interior (M+1) (anisotropy t)) :
    ∃ B K δ : ℝ, ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z),
      Caps hp (point (M+1) phaseBit t x y) p.1 p.2 Δ B K δ := by
  let Z := Metric.closedBall (b,z) 1
  have hc : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  obtain ⟨B,K,δ,h⟩ := strict_caps_compact
    (show Continuous (fun p : Z => p.val.1) from continuous_subtype_val.fst)
    (show Continuous (fun p : Z => p.val.2) from continuous_subtype_val.snd)
    (continuous_const (y:=Δ)) hy hx hp
  refine ⟨B,K,δ,?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (b,z) zero_lt_one] with p hp'
  exact h ⟨p,hp'⟩

/-- The centred response in a finite chain obeys one bound throughout
a neighbourhood of the pair (b,z). -/
theorem traceD_temp (hc : BergamaschiChen (linkTemperature b z Δ))
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), Caps hp u p.1 p.2 Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), ∀ n : ℕ, 0 < n →
      Both (rootAt p.1 p.2 Δ) (traceD hp u (centre hp u p.1 Δ p.2) n) (D * Real.sqrt n) := by
  have h₀ := h.self_of_nhds
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), ∀ k,
      let A := diffF (response hp u) k
      freeNorm (rootAt p.1 p.2 Δ) A + freeNorm (rootAt p.1 p.2 Δ) Aᴴ ≤
        incrementCost M B K δ * Real.exp (-δ*k) := by
    filter_upwards [h] with p hp' k
    exact (hp'.increment hg k).2
  obtain ⟨D,hD,hd⟩ := blockDifference_temp hc (response_diffF_preserves hp u)
    (fun k => (h₀.increment hg k).1) h₀.dg he
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with p hp' n hn
  rw [centre,traceD_block hp hg]
  exact Both.of_add (hp' n hn)

/-- A uniform finite-length approximation at a fixed spectral argument.
No uniformity in the cited temperature is required. -/
theorem finite_temp_error (hc : BergamaschiChen (linkTemperature b z Δ))
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), Caps hp u p.1 p.2 Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), ∀ n : ℕ, 0 < n →
      dist (finiteMean hp p.1 p.2 Δ n u) (centre hp u p.1 Δ p.2) ≤ D / Real.sqrt n := by
  obtain ⟨D,hD,hd⟩ := traceD_temp hc h hg
  refine ⟨D,hD,?_⟩
  filter_upwards [hd] with p hp' n hn
  rw [dist_eq_norm]
  refine (finite_error hp hg p.1 p.2 Δ _ hn).trans
    ((div_le_div_of_nonneg_right (hp' n hn).fwd (Nat.cast_nonneg _)).trans_eq ?_)
  rw [mul_div_assoc,Real.sqrt_div_self,div_eq_mul_inv]

theorem finite_temp_continuous (hp : Interior M η) (u : ℂ) (n : ℕ) (Δ : ℝ) :
    Continuous (fun p : ℝ × ℝ => finiteMean hp p.1 p.2 Δ n u) := by
  have hs := state_continuous (free_continuous (b:=Prod.fst) (z:=Prod.snd)
    (Δ:=fun _ : ℝ × ℝ => Δ) continuous_fst continuous_snd continuous_const n)
    (fun p => free_self p.1 p.2 Δ n)
  have ht := hs.mul (continuous_const (y:=traceD hp u 0 n))
  simp only [finiteMean,mean,Matrix.trace,Matrix.diag_apply]
  exact (continuous_finsetSum _ fun i _ => ht.matrix_elem i i).div_const _

theorem centre_temp (hc : BergamaschiChen (linkTemperature b z Δ))
    (h : ∀ᶠ p : ℝ × ℝ in 𝓝 (b,z), Caps hp u p.1 p.2 Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) :
    ContinuousAt (fun p : ℝ × ℝ => centre hp u p.1 Δ p.2) (b,z) := by
  obtain ⟨D,_,hd⟩ := finite_temp_error hc h hg
  have hl : Tendsto (fun n : ℕ => D / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  obtain ⟨n,hn,hε⟩ := ((eventually_gt_atTop 0).and
    (hl.eventually_lt_const (show 0 < ε/3 by positivity))).exists
  have ht := (finite_temp_continuous hp u n Δ).continuousAt (x:=(b,z))
  filter_upwards [hd,Metric.tendsto_nhds.mp ht.tendsto (ε/3) (by positivity)] with p h₁ h₂
  refine (dist_triangle4 _ (finiteMean hp p.1 p.2 Δ n u) (finiteMean hp b z Δ n u) _).trans_lt ?_
  rw [dist_comm (centre hp u p.1 Δ p.2)]
  exact (add_lt_add (add_lt_add ((h₁ n hn).trans_lt hε) h₂)
    ((hd.self_of_nhds n hn).trans_lt hε)).trans_eq (by ring)

#print axioms XXZ.StringsIX.Resonance.Opp.Caps.change_state
#print axioms XXZ.StringsIX.Resonance.Opp.strict_caps_compact
#print axioms XXZ.StringsIX.Resonance.Opp.strict_caps_temp
#print axioms XXZ.StringsIX.Resonance.Opp.traceD_temp
#print axioms XXZ.StringsIX.Resonance.Opp.finite_temp_error
#print axioms XXZ.StringsIX.Resonance.Opp.finite_temp_continuous
#print axioms XXZ.StringsIX.Resonance.Opp.centre_temp
end XXZ.StringsIX.Resonance.Opp
end
