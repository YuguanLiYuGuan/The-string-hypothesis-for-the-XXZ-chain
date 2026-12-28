import AFZSmall
noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Main Set Filter MeasureTheory Metric Raw
open scoped Topology Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace EndChart
variable {s c : ℂ → ℂ} {E : Set ℝ} {Y : EndChart s c E}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  {N : ℕ → ℕ} {a : ℂ} {g : ∀ n, Ω n → ℂ → ℂ}

variable {d : ℕ} {D : Set ℝ} {test : ℝ → Prop} {S : ∀ n, Ω n → Set ℝ}
    {T : ∀ n, Ω n → QuotientTerms d}

private theorem simultaneous {G : ∀ n, Ω n → Fin d → ℂ → ℂ}
    (hg : ∀ j, Y.Good P N (fun n i => G n i j) a) (hn : Tendsto N atTop atTop) :
    ∀ᶠ q in sizes, ∀ u v, u < v → (∀ x ∈ Icc u v, Y.valid q.2.2 x) →
      ∀ᶠ p : Sigma Ω in likely P, ∃ A : Fin d → ℂ → ℂ,
      (∀ j, FusedFactor (N p.1) q.2.1 q.2.2 Y.y u v (A j)) ∧
      ∀ x : ℝ, Y.valid q.2.2 x → ∀ j, A j (Y.y x) =
        Y.wt q (N p.1) x * G p.1 p.2 j (x+a) := by
  filter_upwards [eventually_all.mpr (fun j => (upper (hg j).1).and (hg j).2)] with q hq
  intro u v hu hx
  filter_upwards [(tendN P hn).eventually (eventually_gt_atTop 0),
    eventually_all.mpr (fun j => (hq j).2 u v hu hx)] with p hp hl
  choose A ha he using fun j => (hq j).1 p.1 hp p.2
  refine ⟨A, fun j => ⟨(ha j).1, (ha j).2, ?_⟩, fun x h j => he j x h⟩
  intro x ht
  rw [he j _ (hx _ ht)]
  exact Or.inl (hl j _ ht)

theorem small (hN : Tendsto N atTop atTop) (hY : Y.Window D test)
    (hg : (∀ j, Y.Good P N (fun n i => (T n i).num j) a) ∧
          (∀ j, Y.Good P N (fun n i => (T n i).den j) a))
    (hs : ∀ n i, ∀ x ∈ S n i, x ∉ E →
      Pos (fun w => (T n i).ratio (w+a)) x)
    (him : Imag P test (fun n i w => (T n i).ratio (w+a))) :
    Small P N (fun n i => S n i ∩ D) Y.y := by
  obtain ⟨q,⟨_,hC,hR,_⟩,hA,hB⟩ := ((size_spec 0 0 zero_lt_one).and
    ((simultaneous (G := fun n i => (T n i).num) hg.1 hN).and
      (simultaneous (G := fun n i => (T n i).den) hg.2 hN))).exists
  let C := q.2.1
  have hc : 0 ≤ C := hC
  apply small_of_data hN hY (C := d*C) (H := 2*(d*(3*C+1))) (by positivity) (by positivity) hR
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iic_mem_nhds hR)] with δ hδ hr
  obtain ⟨u,v,hu,hx⟩ := hY.pick δ hδ
  have inc : ∀ x, Y.valid δ x → Y.valid q.2.2 x :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.trans hr⟩
  have hy := fun x h => inc _ (hx x h).2

  filter_upwards [hA u v hu hy, hB u v hu hy, him u v hu (fun x h => (hx x h).1),
    (tendN P hN).eventually (eventually_gt_atTop 0)] with p ha hb hi hn
  obtain ⟨A,ha,ha'⟩ := ha
  obtain ⟨B,hb,hb'⟩ := hb
  obtain ⟨aa,ab,al⟩ := product_control ha hn hC
  obtain ⟨ba,bb,bl⟩ := product_control hb hn hC
  have eq : ∀ x, Y.valid δ x →
      (T p.1 p.2).ratio (x+a) = (∏ j, A j (Y.y x))/(∏ j, B j (Y.y x)) := by
    intro x h
    exact QuotientTerms.ScaledAt.ratio_eq (W := ⟨A,B⟩)
      ⟨_,wt_ne q (N p.1) h,ha' x (inc x h),hb' x (inc x h)⟩
  refine ⟨_,_,⟨aa,ab⟩,⟨ba,bb⟩,?_,?_⟩
  · intro x h h'
    rw [← eq x h']
    simpa only [Complex.neg_im,Complex.ofReal_im,neg_zero] using congrArg Complex.im
      (hs p.1 p.2 x h h'.1)
  · obtain ⟨x,ht,hh⟩ := hi
    refine ⟨x,(hx _ ht).2.2.2,?_,?_⟩
    · rwa [← eq x (hx x ht).2]
    · rw [norm_mul,show -(2*(d*(3*C+1))*(N p.1:ℝ)) =
        -(d*(3*C+1)*N p.1) + -(d*(3*C+1)*N p.1) by ring,Real.exp_add]
      exact mul_le_mul (al _ ht) (bl _ ht) (Real.exp_pos _).le (norm_nonneg _)

#print axioms small
end EndChart

end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
