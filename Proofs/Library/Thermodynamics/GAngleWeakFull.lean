import XXZ.PhaseFourGAngleWeakFinal
import XXZ.PhaseFourSmoothPhysical

/-! Step 70, step70_det §§3–5. If there are no further deletions,
the number of retained centres still has the exact target limit on
each row. Domination then determines the whole limiting measure.
The smoothed diagonal has an order-n lower bound on all these strings. -/
noncomputable section
open Real Set Filter Metric MeasureTheory
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Contour.Extension Volume Volume.Slice

variable {α a l M A B C c : ℝ} {n k j : ℕ}
  {N : ℕ → ℕ} {T : ℕ → ℕ → Finset ℝ} {τ : ℕ → Measure ℝ}
  {Z : ℕ → Finset ℝ} {s : Step65.Physical.Data n a} {u : Word n}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α}

theorem complete_row (hα : α ∈ Ioo (0:ℝ) 1)
    (h : Rows l M A k N (ordinaryRow α) T τ)
    (j : ℕ) (hj : j < k)
    (hm : Tendsto (fun i => ((T j i).card:ℝ)/N i) atTop (𝓝 (targetRow α l M j))) :
    τ j = (ordinaryRow α j).positive.restrict (Ioc l M) := by
  have h₁ := h.row j hj
  have h₂ := tendsto_nhds_unique h₁.count hm
  have := h₁.finite
  have := positive_finite hα j
  have : NullSingletonClass (ordinaryRow α j).positive := by
    unfold DetRow.positive positiveAxis
    infer_instance
  apply Measure.eq_of_le_of_measure_univ_eq
  · rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact (Measure.restrict_eq_self_of_ae_mem h₁.bounded).symm.le.trans
      (Measure.restrict_mono (Subset.refl _) (h.dominated j hj))
  rw [Measure.restrict_apply_univ]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (h₂.trans (positive_mass hα j h₁.lower M).symm)

theorem Packed.diagonal (v : Packed hα hi s u Z k l M c B C)
    (h : Smooth.UniformRows hα hi k l M a B n) (i : StringIndex k Z) :
    c*n < ‖Smooth.ideal v.A i (atRow hα hi i.1) a i.2.val‖ := by
  apply v.witness.lower i
  rw [norm_sub_rev]
  exact Smooth.difference v.scale.low v.actual v.witness h v.upper i


variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)} {S : CentreSets}
  {W : ∀ i, Word (N i)} {d₀ : ℝ}

theorem WindowRows.packed (h : WindowRows d hα hi l M E S)
    (hn : Tendsto N atTop atTop) (hw : ∀ᶠ i in atTop, W i ∉ E (N i))
    (hβ : Tendsto β atTop (𝓝 α))
    (hm : ∀ n, β n ∈ Ioo (0:ℝ) 1) (hi' : ∀ n, Irrational (β n)) (hc : 0 < d₀)
    (ht : ∀ᶠ n in atTop, Termwise.admissible d₀ n (β n))
    (hρ : ∀ j < k, (ordinaryRow α j).Bounded A) (B : ℝ) :
    ∃ (φ : ℕ → ℕ) (τ : ℕ → Measure ℝ) (T : ℕ → ℕ → Finset ℝ) (c C : ℝ)
        (_v : ∀ i, Packed hα hi (d (N (φ i))) (W (φ i)) (fun j => T j i) k l M c B C),
      StrictMono φ ∧ 0 < c ∧ 0 < C ∧
      Rows l M A k (N ∘ φ) (ordinaryRow α) T τ ∧
      (∀ j < k, τ j = (ordinaryRow α j).positive.restrict (Ioc l M)) ∧
      ∀ j < k, Tendsto (fun i => ((T j i).card:ℝ)/N (φ i)) atTop (𝓝 (targetRow α l M j)) := by
  obtain ⟨c,Y,hc',hy,hw'⟩ := h.witnesses hn hw hβ hm hi' k B hc ht
  obtain ⟨φ,τ,C,hφ,hC,hτ,⟨v⟩⟩ :=
    h.extract (T:=fun j i => Y i j) hn hw hβ hm hi' hc ht hρ
      (hw'.mono fun _ => And.left) (hw'.mono fun _ => And.right)
  let T := fun j i => Y (φ i) j
  have hy' (j) (hj : j < k) : Tendsto (fun i => ((T j i).card:ℝ)/N (φ i))
      atTop (𝓝 (targetRow α l M j)) := (hy j hj).comp hφ.tendsto_atTop
  exact ⟨φ,τ,T,c,C,v,hφ,hc',hC,hτ,fun j hj => complete_row hα hτ j hj (hy' j hj),hy'⟩

end XXZ.Step70.Angles.Potential
end
