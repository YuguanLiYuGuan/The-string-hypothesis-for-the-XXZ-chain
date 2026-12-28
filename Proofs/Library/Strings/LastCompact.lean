import StringsIX.LastStable

/-! Fixed-length dependence of the zero counts. Only boundary expressions
are needed to pass to the limit; no convergence of chosen Bethe roots. -/
noncomputable section
namespace XXZ.StringsIX.LastPair
open Set Filter
open scoped Topology
variable {K : Set ℂ} {A : Type} [TopologicalSpace A] {a : A} {w : ℕ → A}
set_option maxHeartbeats 1100000

theorem uniform (hK : IsCompact K) (hw : Tendsto w atTop (𝓝 a)) (G : A → ℂ → ℂ)
    (hc : ∀ y ∈ K, ContinuousAt (Function.uncurry G) (a,y)) :
    TendstoUniformlyOn (fun n z => G (w n) z) (G a) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have ht : ∀ᶠ x in 𝓝 a, ∀ y ∈ K, dist (G a y) (G x y) < ε := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    have h : ContinuousAt (fun p : A × ℂ => dist (G a p.2) (G p.1 p.2)) (a,y) :=
      ((hc y hy).comp (x := (a,y)) (f:=fun z : A × ℂ => (a,z.2))
        (continuousAt_const.prodMk continuous_snd.continuousAt)).dist (hc y hy)
    exact h.eventually (gt_mem_nhds (by simpa using hε))
  exact hw.eventually ht

theorem regular (hK : IsCompact K) (hw : Tendsto w atTop (𝓝 a)) (G : A → ℂ → ℂ)
    (hc : ∀ y ∈ K, ContinuousAt (Function.uncurry G) (a,y)) (h : ∀ y ∈ K, G a y ≠ 0) :
    ∀ᶠ n in atTop, ∀ y ∈ K, G (w n) y ≠ 0 := by
  have e : ∀ᶠ x in 𝓝 a, ∀ y ∈ K, G x y ≠ 0 := by
    apply hK.eventually_forall_of_forall_eventually
    intro y hy
    exact (hc y hy).eventually_ne (h y hy)
  exact hw.eventually e

theorem replace_uniform {f g : ℕ → ℂ → ℂ} {h h' : ℂ → ℂ}
    (hf : TendstoUniformlyOn f h atTop K)
    (e : ∀ᶠ i in atTop, EqOn (f i) (g i) K) (e' : EqOn h h' K) :
    TendstoUniformlyOn g h' atTop K := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [e,Metric.tendstoUniformlyOn_iff.mp hf ε hε] with i hi he y hy
  rw [← e' hy,← hi hy]
  exact he y hy

#print axioms uniform
#print axioms regular
#print axioms replace_uniform
end XXZ.StringsIX.LastPair
end
