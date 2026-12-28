import XXZ.PhaseFourGAngleWeakLower
import XXZ.PhaseFourFluxProof

/-! Comparing the cardinality used in the actual physical bound (15)
to the independently observed occupation at all centres. -/
noncomputable section
open Real Set Filter MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Contour Contour.Extension Step33 Volume Volume.Slice
variable {l M C α γ : ℝ} {k : ℕ} {β : ℕ → ℝ}
  {N q b : ℕ → ℕ} {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}
  {s : ∀ n, Step65.Physical.Data n (β n)} {E : ∀ n, Finset (Word n)} {S : CentreSets}

theorem mass_range (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hc : 0 ≤ C) (hρ : ∀ j, (ordinaryRow α j).Bounded C) (hk : 0 < k)
    (hl : 0 < l) (hm : l < M) :
    0 < targetMass α k l M ∧ targetMass α k l M ≤ 1 := by
  constructor
  · unfold targetMass
    apply Finset.sum_pos _ (Finset.nonempty_range_iff.mpr hk.ne')
    intro j _
    let t := atRow hα hi j
    have hp (x : ℝ) : 0 < (ordinaryRow α j).density x := by
      change 0 < (state α j).rowDensity α x
      rw [(atRow_data hα hi j).2.2.2]
      exact stringDensity_pos t.hu t.hv t.upper t.lower t.order (atRow_invariant hα hi j) x
    have hu : 0 < (ordinaryRow α j).len := by
      change 0 < (state α j).rowLength α
      rw [←(atRow_data hα hi j).1]
      exact t.hu
    refine mul_pos (Nat.cast_pos.mpr hu) ?_
    unfold targetRow
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (Eventually.of_forall (fun x => (hp x).le)) (hρ j).integrable.integrableOn]
    have he : Function.support (ordinaryRow α j).density = Set.univ :=
      Set.eq_univ_of_forall (fun x => (hp x).ne')
    rw [he,Set.univ_inter,Real.volume_Icc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hm)
  have hu : 0 ≤ (state α k).remainder := by unfold Pair.remainder remainingMass;positivity
  linarith only [hu,(targetMass_bounds hα hc hρ k hl.le hm.le).1]

theorem rowSum_limit {f : ℕ → ℕ → ℕ} (h : ∀ j < k,
    Tendsto (fun i => (f i j:ℝ)/N i) atTop (𝓝 (targetRow α l M j))) :
    Tendsto (fun i => (observedCount α k (f i):ℝ)/N i) atTop (𝓝 (targetMass α k l M)) := by
  have hh := tendsto_finsetSum (Finset.range k) fun j hj =>
    (h j (Finset.mem_range.mp hj)).const_mul ((ordinaryRow α j).len:ℝ)
  simpa only [observedCount,Nat.cast_sum,Nat.cast_mul,Finset.sum_div,mul_div_assoc,targetMass] using hh

theorem sum_large (hn : Tendsto N atTop atTop)
    (hq : Tendsto (fun i => (q i:ℝ)/N i) atTop (𝓝 C)) (hc : 0 < C) (B : ℝ) :
    ∀ᶠ i in atTop, B * (log (N i))^2 ≤ 2*(q i:ℝ) := by
  have hh : Tendsto (fun i => (log (N i))^2/(N i:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp hn)
  have hu := (hh.const_mul B).eventually_lt_const (show B*0 < C by simpa)
  filter_upwards [hu,hq.eventually_const_lt (half_lt_self hc),
    hn.eventually (eventually_gt_atTop 0)] with i hi ht hp
  have hp' : 0 < (N i:ℝ) := by exact_mod_cast hp
  rw [←mul_div_assoc,div_lt_iff₀ hp'] at hi
  rw [lt_div_iff₀ hp'] at ht
  linarith

theorem deficit {c : ℕ → ℕ} (hn : Tendsto N atTop atTop)
    (hc : Tendsto (fun i => (c i:ℝ)/N i) atTop (𝓝 C)) (h : C ≤ 1) :
    Tendsto (fun i => ((N i-c i:ℕ):ℝ)/N i) atTop (𝓝 (1-C)) := by
  have hu := (hc.const_sub 1).max (tendsto_const_nhds (x:=(0:ℝ)))
  rw [max_eq_left (sub_nonneg.mpr h)] at hu
  refine hu.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
  have hp : 0 < (N i:ℝ) := by exact_mod_cast hi
  rcases le_total (c i) (N i) with hl|hl
  · rw [Nat.cast_sub hl,max_eq_left (sub_nonneg.mpr ((div_le_one hp).mpr
      (by exact_mod_cast hl))),sub_div,div_self hp.ne']
  rw [Nat.sub_eq_zero_of_le hl,Nat.cast_zero,zero_div,
    max_eq_right (sub_nonpos.mpr ((one_le_div hp).mpr (by exact_mod_cast hl)))]

end XXZ.Step70.Angles.Potential
end
