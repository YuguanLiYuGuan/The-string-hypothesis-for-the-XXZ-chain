import XXZ.PhaseFourRoof
import XXZ.PhaseFourApplied

/-! One-sided uniform convergence on compact subintervals, step 70 §3. -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace XXZ.Step70
open Arithmetic Angles

theorem moving_angle {G : ℝ → ℝ} (hl : ThermalLimit G) (hc : ContinuousOn G (Ioo 0 1))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop) {μ : ProbabilityMeasure ℂ}
    (hw : Tendsto (jointLaw ∘ j) atTop (𝓝 μ))
    {q : ℝ} (hq : Tendsto (fun k => density (j k+2)) atTop (𝓝 q))
    {y : ℕ → ℝ} {a : ℝ} (hy : Tendsto y atTop (𝓝 a)) (ha : a ∈ Ioo (0:ℝ) 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, Gfinite (j k+2) (y k) < G (y k) + ε := by
  have hi := (thermal_identity hj hw hq hl hc) a ha
  have hpos : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8)
    (isClosed_Icc.mem_of_tendsto hq (Eventually.of_forall fun k => density_mem (by omega))).1
  have hj' : Tendsto (fun k => j k+2) atTop atTop := tendsto_atTop_mono (fun _ => by omega) hj
  have hd := (all_limits hj hw).rootLimit
  have ht : Tendsto (fun k => V (j k+2) (point a)) atTop (𝓝 (G a / q)) :=
    scaled_limit hj' hq ((hl a ha).comp hj')
  have hn := (lower_integral hd (fun _ => xxzPoly_noReal _) ht).1
  let A := U μ (point a)+ε/(2*q)
  have ha' : U μ (point a) < A := lt_add_of_pos_right _ (by positivity)
  have hu := moving_upper hd (fun _ => xxzPoly_noReal _)
    ((show Continuous point by unfold point; fun_prop).continuousAt.tendsto.comp hy) hn hi.1 ha'
  have hv := hq.mul ((at_origin.comp hj').const_sub A)
  have hw' := ((hc.continuousAt (isOpen_Ioo.mem_nhds ha)).tendsto.comp hy).add_const ε
  have hb : q*(A-0) < G a + ε := by
    unfold A
    rw [sub_zero,mul_add,hi.2]
    have h : q*(ε/(2*q)) = ε/2 := by field_simp
    linarith
  filter_upwards [hu,hv.eventually_lt hw' hb] with i hu' hv'
  have hn2 : 2 ≤ j i+2 := by omega
  have hpos' : 0 < density (j i+2) :=
    (by norm_num : (0:ℝ)<1/8).trans_le (density_mem hn2).1
  rw [Gfinite,traceValue_eq hn2]
  exact (mul_lt_mul_of_pos_left (sub_lt_sub_right hu' (V (j i+2) 0)) hpos').trans hv'

theorem compact_upper (hl : ThermalLimit G) {s : Set ℝ} (hs : IsCompact s)
    (hi : s ⊆ Ioo (0:ℝ) 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a ∈ s, Gfinite n a < G a + ε := by
  by_contra hn
  have bad (i : ℕ) : ∃ k, i ≤ k ∧ ∃ a ∈ s, G a + ε ≤ Gfinite (k+2) a := by
    by_contra! h
    apply hn
    refine eventually_atTop.mpr ⟨i+2,?_⟩
    intro m hm
    simpa only [Nat.sub_add_cancel (show 2 ≤ m by omega)] using h (m-2) (by omega)
  choose j hj y hy hb using bad
  have ht : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
  obtain ⟨a,ha,φ,hφ,ht'⟩ := hs.tendsto_subseq hy
  obtain ⟨μ,ψ,hψ,hw⟩ := Near.jointLaw_subsequence (j ∘ φ)
  have he (k : ℕ) : density (j (φ (ψ k))+2) ∈ Icc (1/8:ℝ) 8 := density_mem (by omega)
  obtain ⟨q,_,γ,hγ,hq⟩ := isCompact_Icc.tendsto_subseq he
  have hd := hψ.tendsto_atTop.comp hγ.tendsto_atTop
  have hu := moving_angle hl continuousOn_G (j:=j ∘ (φ ∘ (ψ ∘ γ)))
    (ht.comp (hφ.tendsto_atTop.comp hd)) (hw.comp hγ.tendsto_atTop) hq
    (ht'.comp hd) (hi ha) hε
  obtain ⟨k,hk⟩ := hu.exists
  exact (hb _).not_gt hk

end XXZ.Step70

