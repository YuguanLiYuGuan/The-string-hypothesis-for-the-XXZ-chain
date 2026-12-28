import XXZ.PhaseThreePrimitiveRegular

/-! The finite-sum limit at active heights. The normalization is the
one used in Step 26, with both exterior Baxter factors kept as in
the matrix test, before splitting the roots into levels. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open FusionPhysicalFrozenRows

variable {n : ℕ} {p : ℕ → Line n} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}

theorem family_product (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0) :
    ∏ r, -b r = 1 := by
  have h := eval g (Eventually.of_forall fun i => (p i).q_ne) hq
    ((∑ r, |f r|) + 1) (tendsto_const_nhds (x := (0:ℂ)))
  have ht (r) : f r < (∑ k, |f k|) + 1 :=
    lt_of_le_of_lt ((le_abs_self _).trans
      (single_le_sum (f := fun k => |f k|) (s := univ) (fun k _ => abs_nonneg _) (mem_univ r)))
        (lt_add_one _)
  have he : order f ((∑ r, |f r|) + 1) = 0 := by
    rw [order,← family_balanced g hq hb]
    exact sum_congr rfl fun r _ => min_eq_right (ht r).le
  have hl : layer f b ((∑ r, |f r|) + 1) 0 = ∏ r, -b r := by
    exact prod_congr rfl fun r _ => by rw [factor,ite_eq_left (ht r)]
  rw [hl,he] at h
  apply tendsto_nhds_unique h
  apply (tendsto_const_nhds (x := (1:ℂ))).congr'
  filter_upwards with i
  simp only [mul_zero,zpow_zero,div_one,← Polynomial.coeff_zero_eq_eval_zero,familyA,
    (Step37.FcWronskian.A_leading n (p i).w).2.2]

theorem low (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0)
    (j : ℕ) (hj : 0 < j) (active : ∃ r, (j:ℤ)-1 ≤ f r) :
    ∀ᶠ z in cofinite, Tendsto (fun i =>
      (p i).q ^ (-(order f ((j:ℤ)+1) - order f ((j:ℤ)-1))) * value (p i) j z)
      atTop (𝓝 (((-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1)) *
        layer f b ((j:ℤ)+1) z⁻¹ * layer f b ((j:ℤ)+1) z *
        (FusionPhysicalFrozenRows.value (2*n) f b j z -
          FusionPhysicalFrozenRows.value (2*n) f b j z⁻¹))) := by
  filter_upwards [admissible_cofinite b] with z hz
  have nq : ∀ᶠ i in atTop, (p i).q ≠ 0 := Eventually.of_forall (fun i => (p i).q_ne)
  have W := fused g nq hq (2*n)
    (Eventually.of_forall fun i _ he => baxter_reciprocal (p i) he) hj active
    (tendsto_const_nhds (x := z)) hz.1.1
    (fun e _ _ => ⟨admissible_regular hz.1 hb e,admissible_regular hz.2 hb e⟩)
  have A (w : ℂ) := eval g nq hq ((j:ℤ)+1) (tendsto_const_nhds (x := w))
  apply ((((A z⁻¹).const_mul _).mul (A z)).mul W).congr'
  filter_upwards [value_eq_W_eventually g hq hb hz.1 j] with i hi
  have hp : (p i).q^((j:ℤ)+1) = (p i).q^(j+1) := by
    rw [zpow_add₀ (p i).q_ne,zpow_natCast,zpow_one,pow_succ]
  have hw : (p i).q ^ (-(order f ((j:ℤ)+1) - order f ((j:ℤ)-1))) =
      ((p i).q ^ order f ((j:ℤ)+1))⁻¹ * ((p i).q ^ order f ((j:ℤ)+1))⁻¹ *
        (p i).q ^ FusionPhysicalFrozenRows.weight f j := by
    rw [← zpow_neg,← zpow_add₀ (p i).q_ne,← zpow_add₀ (p i).q_ne]
    congr 1
    unfold FusionPhysicalFrozenRows.weight
    ring
  rw [hi,hw]
  simp only [hp,familyA,Line.baxter,div_eq_mul_inv]
  ring

end XXZ.Step61.Fixed.Comparison.Fused
