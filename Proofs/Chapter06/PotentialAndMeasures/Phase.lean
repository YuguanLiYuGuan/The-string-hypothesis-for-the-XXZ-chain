import AnnalsGibbs.ClaudeTBAGapC

noncomputable section
namespace XXZ.AnnalsGibbs.TBA.Bridge.Six
open Set Filter MeasureTheory Pairs
open scoped Topology Real
set_option autoImplicit false

/-- The point may depend on the sample. Rotating the quotient preserves
the logarithmic derivative used in the density theorem. -/
theorem imaginary_value {ι : Type*} {F : Filter ι} {n : ι → ℝ} {f : ℝ → ℝ}
    {u v s σ : ℝ} (huv : u < v) {Ψ : ι → ℂ → ℂ} (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) (hn : Tendsto n F atTop)
    (hσ : σ = 1 ∨ σ = -1) (h : ∀ᶠ L in F, Regular (Ψ L) u v s)
    (h' : TendstoUniformlyOn (fun L (x : ℝ) => Har.DD (n L) (Ψ L) ((x:ℂ) - s * Complex.I)) (fun x => -2 * σ * f x) F (Icc u v)) :
    ∀ᶠ i in F, ∃ x ∈ Icc u v, (Ψ i (x - s * Complex.I)).re = 0 := by
  let Φ : ι → ℂ → ℂ := fun i w => Complex.I * Ψ i w
  have hr : ∀ᶠ i in F, Regular (Φ i) u v s := by
    filter_upwards [h] with i hi
    obtain ⟨U,ho,hd,hz,hh⟩ := hi
    exact ⟨U,ho,hd.const_mul _,
      fun w hw => mul_ne_zero Complex.I_ne_zero (hz w hw), hh⟩
  have ht : TendstoUniformlyOn (fun i (x : ℝ) => Har.DD (n i) (Φ i) ((x:ℂ) - s * Complex.I))
      (fun x => -2 * σ * f x) F (Icc u v) := by
    simpa only [Har.DD, Φ, norm_mul, Complex.norm_I, one_mul] using h'
  have hi : IntervalIntegrable f volume u v :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le huv.le).2 hf.integrableOn_Icc
  have hp : 0 < ∫ x in u..v, f x :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hi (fun x hx => hf0 x (Ioo_subset_Icc_self hx)) huv
  filter_upwards [(density_psi hf hf0 hn hσ hr ht).2 _ (half_pos hp)] with i hq
  have hg := (hq u (left_mem_Icc.mpr huv.le) v (right_mem_Icc.mpr huv.le) huv.le).2
  have hne : (PosPsi (Φ i) u v s).Nonempty := by
    by_contra hzero
    rw [not_nonempty_iff_eq_empty.mp hzero, empty_inter, ncard_empty, Nat.cast_zero,
        zero_div, zero_sub, abs_neg, abs_of_pos hp] at hg
    linarith
  obtain ⟨x,hx,he⟩ := hne
  refine ⟨x,hx,?_⟩
  simpa [Φ] using congrArg Complex.im he

#print axioms imaginary_value
end XXZ.AnnalsGibbs.TBA.Bridge.Six
end
