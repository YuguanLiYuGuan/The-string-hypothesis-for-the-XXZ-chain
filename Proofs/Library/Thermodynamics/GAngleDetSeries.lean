import XXZ.PhaseFourGAngleDetTerms

/-! Step 70 determinant §6. The series defining the actual integral in (15)
converges under rational approximation, including both terminal rows of (21). -/
noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace XXZ.Step70.Angles

variable {ι : Type*} {l : Filter ι} {β : ι → ℝ} {α C : ℝ}

private theorem sum_product {f : ℕ → ℝ} {T : ℝ} (h : 0 ≤ f) (hf : HasSum f T) :
    HasSum (fun k : ℕ × ℕ => f k.1 * f k.2) (T*T) := by
  have hp := hf.summable.mul_of_nonneg hf.summable h h
  exact HasSum.mul hf hf hp

private theorem weight_product {R : ℕ → DetRow} {T : ℝ}
    (h : ∀ n, (R n).Bounded C) (hs : HasSum (fun n => (R n).weight) T) :
    HasSum (fun k : ℕ × ℕ => (R k.1).weight*(R k.2).weight) (T*T) := by
  exact sum_product (fun n => (h n).weight_nonneg) hs

theorem tendsto_detIntegral {R : ℕ → DetRow} {F : ι → ℕ → DetRow} {t : ι → ℝ} {T : ℝ}
    (hR : ∀ n, (R n).Bounded C) (hT : HasSum (fun n => (R n).weight) T)
    (ht : Tendsto t l (𝓝 T))
    (hF : ∀ᶠ i in l, (∀ n, (F i n).Bounded C) ∧ HasSum (fun n => (F i n).weight) (t i))
    (hw : ∀ n, Tendsto (fun i => (F i n).weight) l (𝓝 (R n).weight))
    (hs : ∀ n, Tendsto (fun i => detSingle (β i) (F i n)) l (𝓝 (detSingle α (R n))))
    (hp : ∀ n m, Tendsto (fun i => detPair (β i) (F i n) (F i m)) l
      (𝓝 (detPair α (R n) (R m)))) :
    Tendsto (fun i => detIntegral (β i) (F i)) l (𝓝 (detIntegral α R)) := by
  obtain ⟨h1,h2⟩ := detIntegral_summable hR hT.summable α
  have hl : Tendsto (fun i => ∑' n : ℕ, detSingle (β i) (F i n)) l
      (𝓝 (∑' n : ℕ, detSingle α (R n))) := by
    refine tendsto_varying_sum (g := fun i n => singleControl C * (F i n).weight)
      h1 (hT.mul_left (singleControl C)) (ht.const_mul _)
      hs (fun n => (hw n).const_mul _) ?_
    filter_upwards [hF] with i hi
    exact ⟨hi.2.mul_left _,fun n => detSingle_bound (hi.1 n) _⟩
  have hr : Tendsto (fun i => ∑' k : ℕ × ℕ, detPair (β i) (F i k.1) (F i k.2)) l
      (𝓝 (∑' k : ℕ × ℕ, detPair α (R k.1) (R k.2))) := by
    refine tendsto_varying_sum (g := fun i (k : ℕ × ℕ) =>
        pairControl C * ((F i k.1).weight*(F i k.2).weight))
      h2 ((weight_product hR hT).mul_left (pairControl C)) ((ht.mul ht).const_mul _)
      (fun k => hp k.1 k.2) (fun k => ((hw k.1).mul (hw k.2)).const_mul _) ?_
    filter_upwards [hF] with i hi
    exact ⟨(weight_product hi.1 hi.2).mul_left _,
      fun k => detPair_bound (hi.1 k.1) (hi.1 k.2) _⟩
  exact hl.add hr

theorem tendsto_ordinary_rows (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto β l (𝓝 α)) {F : ι → ℕ → DetRow}
    (he : ∀ n, ∀ᶠ i in l, F i n = ordinaryRow (β i) n)
    {t : ι → ℝ} (ht : Tendsto t l (𝓝 2))
    (hF : ∀ᶠ i in l, ∀ n, (F i n).Bounded C)
    (hR : ∀ n, (ordinaryRow α n).Bounded C)
    (hm : ∀ᶠ i in l, HasSum (fun n => (F i n).weight) (t i)) :
    Tendsto (fun i => detIntegral (β i) (F i)) l (𝓝 (detIntegral α (ordinaryRow α))) := by
  refine tendsto_detIntegral hR (mass_total hα hi) ht (hF.and hm) ?_ ?_ ?_
  · intro n
    refine ((ordinary_weight_continuous hα hi n).tendsto.comp hb).congr' ?_
    filter_upwards [he n] with i h
    simp only [Function.comp_apply,h]
  · intro n
    refine ((ordinary_single_continuous hα hi n).tendsto.comp hb).congr' ?_
    filter_upwards [he n] with i h
    simp only [Function.comp_apply,h]
  · intro n m
    refine ((ordinary_detPair_continuous hα hi n m).tendsto.comp hb).congr' ?_
    filter_upwards [he n,he m] with i hn hm
    simp only [Function.comp_apply,hn,hm]

theorem detIntegral_rational_limit {p s : ι → ℕ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < s i ∧ Nat.Coprime (p i) (s i)) :
    Tendsto (fun i => detIntegral ((p i:ℝ)/s i) (rationalRow ((p i:ℝ)/s i) (s i))) l
      (𝓝 (detIntegral α (ordinaryRow α))) := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hR⟩
  have hs := denominator_atTop hα hi hb (hq.mono fun i h => h.1)
  have ht : Tendsto (fun i => 2 - 2/(s i:ℝ)) l (𝓝 2) := by
    have hz : Tendsto (fun i => 2/(s i:ℝ)) l (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hs)
    simpa only [sub_zero] using hz.const_sub 2
  have hh := hb.eventually (Ioo_mem_nhds hα.1 hα.2)
  refine tendsto_ordinary_rows hα hi hb
    (F:=fun i => rationalRow ((p i:ℝ)/s i) (s i)) ?_ ht ?_
    (ordinaryRow_bounded hα h0 (by linarith) h2.le) ?_
  · intro n
    filter_upwards [hs.eventually (eventually_gt_atTop n)] with i he
    simp only [rationalRow,ite_eq_left he]
  · filter_upwards [hh,hb.eventually (Ioo_mem_nhds h1 h2),
      hs.eventually (eventually_gt_atTop 1)] with i hx hy he
    exact rationalRow_bounded hx h0 (by linarith [hy.1]) hy.2.le he
  · filter_upwards [hh,hq] with i hx h
    exact rationalRow_weight_sum hx h.1 (div_mul_cancel₀ _ (Nat.cast_pos.mpr h.1).ne') h.2

theorem detIntegral_irrational_limit
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto β l (𝓝 α)) (hq : ∀ᶠ i in l, Irrational (β i)) :
    Tendsto (fun i => detIntegral (β i) (ordinaryRow (β i))) l
      (𝓝 (detIntegral α (ordinaryRow α))) := by
  obtain ⟨R,hR,h1,h2⟩ := compact_interval hα
  have h0 : R ∈ Ico (0:ℝ) 1 := ⟨(hα.1.trans h2).le,hR⟩
  have hh := hb.eventually (Ioo_mem_nhds hα.1 hα.2)
  refine tendsto_ordinary_rows hα hi hb
    (F:=fun i => ordinaryRow (β i)) (fun _ => Eventually.of_forall fun _ => rfl)
    (t:=fun _ => 2) tendsto_const_nhds ?_ (ordinaryRow_bounded hα h0 (by linarith) h2.le) ?_
  · filter_upwards [hh,hb.eventually (Ioo_mem_nhds h1 h2)] with i hx hy
    exact ordinaryRow_bounded hx h0 (by linarith [hy.1]) hy.2.le
  · filter_upwards [hh,hq] with i hx he
    exact mass_total hx he

theorem detIntegral_identify [l.NeBot] {p s : ι → ℕ}
    (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (hb : Tendsto (fun i => (p i:ℝ)/s i) l (𝓝 α))
    (hq : ∀ᶠ i in l, 0 < p i ∧ p i < s i ∧ Nat.Coprime (p i) (s i))
    (h21 : ∀ᶠ i in l, rationalRate (p i) (s i) =
      -2*log (sin (π*((p i:ℝ)/s i))) +
      detIntegral ((p i:ℝ)/s i) (rationalRow ((p i:ℝ)/s i) (s i)) +
      (s i:ℝ)/4 * centerEnergy (p i) (s i)) :
    -2*log (sin (π*α)) + detIntegral α (ordinaryRow α) = G α :=
  identify_determinant_integral hα hi hb (hq.mono fun _ h => ⟨h.1,h.2.1⟩) h21
    (detIntegral_rational_limit hα hi hb (hq.mono fun _ h => ⟨h.1.trans h.2.1,h.2.2⟩))

end XXZ.Step70.Angles
end
