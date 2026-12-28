import XXZ.PhaseThreePrimitiveRegular

/-! Above the occupied levels both exterior Baxter factors have finite
limits. Every individual summand of W has a finite limit, using the
reflection identity for negative shifts. -/

noncomputable section
open Filter Finset
open scoped Topology
namespace XXZ.Step61.Fixed.Comparison.Fused
open FusionPhysicalFrozenRows

variable {n : ℕ} {p : ℕ → Line n} {f : Fin (2*n) → ℤ} {b : Fin (2*n) → ℂ}

private theorem v_limit_ge (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0)
    {z : ℂ} (hz : admissible b z) (e : ℤ) (he : 0 ≤ e) :
    ∃ c, Tendsto (fun i => FusionWidePhysical.V (2*n) (p i).q (familyA p i) e z)
      atTop (𝓝 c) := by
  have h₀ := family_balanced g hq hb
  have le (a : ℤ) : order f a ≤ 0 :=
    (sum_le_sum (s := univ) (fun i _ => min_le_right a (f i))).trans_eq h₀
  have hw : FusionPhysicalFrozenRows.weight f e ≤ 0 := add_nonpos (le _) (le _)
  have h := row g (Eventually.of_forall fun i => (p i).q_ne) hq (2*n) he
    (tendsto_const_nhds (x := z)) (admissible_regular hz hb e)
  rcases hw.eq_or_lt with h'|h'
  · rw [h'] at h
    exact ⟨FusionPhysicalFrozenRows.value (2*n) f b e z,by simpa using h⟩
  have ht := (positive_pow hq (neg_pos.mpr h')).mul h
  rw [zero_mul] at ht
  refine ⟨0,ht.congr' (Eventually.of_forall fun i => ?_)⟩
  simp only [← mul_assoc,← zpow_add₀ (p i).q_ne,neg_add_cancel,zpow_zero,one_mul]

theorem W_limit (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0)
    {z : ℂ} (hz : admissible b z) (hi : admissible b z⁻¹) (j : ℕ) :
    ∃ c, Tendsto (fun i => FusionWidePhysical.W (2*n) (p i).q (familyA p i) j z)
      atTop (𝓝 c) := by
  have ht (e : ℤ) : ∃ c, Tendsto
      (fun i => FusionWidePhysical.V (2*n) (p i).q (familyA p i) e z) atTop (𝓝 c) := by
    rcases le_or_gt 0 e with h|h
    · exact v_limit_ge g hq hb hz e h
    obtain ⟨c,hc⟩ := v_limit_ge g hq hb hi (-e) (by omega)
    refine ⟨-c,hc.neg.congr' (Eventually.of_forall fun i => ?_)⟩
    simpa only [neg_neg] using
      (FusionWidePhysical.flip (2*n) (p i).q_ne hz.1 (familyA p i)
        (fun _ hx => baxter_reciprocal (p i) hx) (-e)).symm
  choose c hc using ht
  exact ⟨_,tendsto_finsetSum (range (j+1)) fun r _ => hc (2*(r:ℤ)-j)⟩

theorem high (g : Germ atTop (fun i => (p i).q) (familyA p) f b)
    (hq : Tendsto (fun i => (p i).q) atTop (𝓝 0)) (hb : ∀ r, b r ≠ 0)
    (j : ℕ) (hj : ∀ r, f r ≤ (j:ℤ)+1) :
    ∃ S : Set ℂ, S.Infinite ∧ ∀ z ∈ S, ∃ C : ℝ, ∀ᶠ i in atTop, ‖value (p i) j z‖ ≤ C := by
  have h₀ : order f ((j:ℤ)+1) = 0 := by
    rw [order,← family_balanced g hq hb]
    exact sum_congr rfl fun r _ => min_eq_right (hj r)
  have he (z : ℂ) : Tendsto (fun i => (p i).baxter ((p i).q^(j+1)*z)) atTop
      (𝓝 (layer f b ((j:ℤ)+1) z)) := by
    have h := eval g (Eventually.of_forall fun i => (p i).q_ne) hq ((j:ℤ)+1)
      (tendsto_const_nhds (x := z))
    simpa only [h₀,zpow_zero,div_one,zpow_add₀ (Line.q_ne _),zpow_natCast,zpow_one,
      pow_succ,Line.baxter,familyA] using h
  refine ⟨{z | admissible b z ∧ admissible b z⁻¹},
    Set.infinite_iff_frequently_cofinite.mpr (admissible_cofinite b).frequently,?_⟩
  rintro z ⟨hz,hi⟩
  obtain ⟨c,hc⟩ := W_limit g hq hb hz hi j
  have h : Tendsto (fun i => value (p i) j z) atTop _ :=
    ((((he z⁻¹).const_mul ((-2:ℂ)⁻¹ * z^(2*n) * (if Even j then 1+z else 1))).mul
    (he z)).mul hc).congr' ((value_eq_W_eventually g hq hb hz j).mono fun _ e => e.symm)
  exact ⟨_,h.norm.eventually (ge_mem_nhds (lt_add_one _))⟩

end XXZ.Step61.Fixed.Comparison.Fused
