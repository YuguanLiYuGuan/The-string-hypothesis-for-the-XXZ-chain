import AnnalsGibbs.ClaudeTBAPotTr

/-!
The measure Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx) of (1.6), as a measure on X × ℝ: total mass
Σ_j j ∫ρ_j, invariance under conjugation, and the differences Λ_k(u) - Λ_k(u') of its transforms.
The terms of one string cancel in pairs, which leaves the edges |n-j|+1, …, n+j-1 of C_nj.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- Cancellation in pairs: for odd ψ the sum over n+j-1, n+j-3, …, n-j+1 is the sum over
|n-j|+1, |n-j|+3, …, n+j-1. -/
theorem odd_sum {ψ : ℤ → ℝ} (hψ : ∀ p, ψ (-p) = -ψ p) (n j : ℕ) :
    ∑ r ∈ Finset.range j, ψ ((n:ℤ) + j - 1 - 2*r) =
      ∑ l ∈ Finset.range (min n j), ψ ((gap n j : ℤ) + 2*l + 1) := by
  have refl : ∀ (m : ℕ) (c : ℤ), ∑ r ∈ Finset.range m, ψ (c + m - 1 - 2*r) =
      ∑ l ∈ Finset.range m, ψ (c - m + 1 + 2*l) := by
    intro m c
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    congr 1
    have : ((m - 1 - l : ℕ) : ℤ) = m - 1 - l := by omega
    rw [this]; ring
  have zero : ∀ m : ℕ, ∑ r ∈ Finset.range m, ψ ((m:ℤ) - 1 - 2*r) = 0 := by
    intro m
    have h1 := refl m 0
    have h2 : ∑ l ∈ Finset.range m, ψ (0 - (m:ℤ) + 1 + 2*l) = -∑ r ∈ Finset.range m, ψ ((m:ℤ) - 1 - 2*r) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hψ]; congr 1; ring
    rw [h2] at h1
    simp only [zero_add] at h1
    linarith
  rcases le_total j n with hjn | hnj
  · rw [min_eq_right hjn, refl j n]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have : (gap n j : ℤ) = n - j := by unfold gap; omega
    rw [this]; ring
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hnj
    rw [min_eq_left hnj, Finset.sum_range_add]
    have h1 : ∑ x ∈ Finset.range m, ψ ((n:ℤ) + ((n+m : ℕ):ℤ) - 1 - 2*((n+x : ℕ):ℤ)) = 0 := by
      rw [← zero m]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1; push_cast; ring
    rw [h1, add_zero]
    have h2 := refl n ((n:ℤ) + m)
    rw [show ∑ r ∈ Finset.range n, ψ ((n:ℤ) + ((n+m : ℕ):ℤ) - 1 - 2*r) =
      ∑ r ∈ Finset.range n, ψ ((n:ℤ) + m + n - 1 - 2*r) from
        Finset.sum_congr rfl fun r _ => by congr 1; push_cast; ring, h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    have : (gap n (n+m) : ℤ) = m := by unfold gap; omega
    rw [this]; ring

/-- F_τ(a+c) - F_τ(b+c) = e^{-τc}(F_τ(a) - F_τ(b)). -/
theorem Fr_shift (τ a b c : ℝ) :
    Fr τ (a + c) - Fr τ (b + c) = Real.exp (-(τ * c)) * (Fr τ a - Fr τ b) := by
  rw [Fr_sub, Fr_sub, ← intervalIntegral.integral_comp_add_right (fun s => Real.exp (-(τ * s))),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => ?_
  change Real.exp (-(τ * (s + c))) = _
  rw [← Real.exp_add]; congr 1; ring

/-- The part of the string measure given by strings of length j. -/
def rowM (μ : Measure X) (t : ℝ) (ρ : ℕ → X → ℝ) (j : ℕ) : Measure (X × ℝ) :=
  ∑ k ∈ Finset.Icc 1 j, (μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map
    fun x => (x, (2*(k:ℝ) - j - 1) * t)

/-- Σ_j Σ_{k=1}^j (x ↦ (x, θ_{j,k}))_*(ρ_j dx), θ_{j,k} = (2k-j-1)t. -/
def strM (μ : Measure X) (t : ℝ) (ρ : ℕ → X → ℝ) : Measure (X × ℝ) := Measure.sum (rowM μ t ρ)

section Str
variable {t : ℝ} {ρ : ℕ → X → ℝ}

theorem meas_lift (v : ℝ) : Measurable fun x : X => (x, v) := measurable_id.prodMk measurable_const

theorem rowM_univ (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x) (j : ℕ) :
    rowM μ t ρ j univ = ENNReal.ofReal (j * ∫ x, ρ j x ∂μ) := by
  unfold rowM
  rw [FunLike.coe_sum, Finset.sum_apply]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have h1 : ∀ k ∈ Finset.Icc 1 j, ((μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map
        fun x => (x, (2*(k:ℝ) - j - 1) * t)) univ = ENNReal.ofReal (∫ x, ρ j x ∂μ) := by
      intro k _
      rw [Measure.map_apply (meas_lift _) MeasurableSet.univ, preimage_univ,
        withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ofReal_integral_eq_lintegral_ofReal (hi j hj) (h0 j hj)]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ENNReal.ofReal_mul (Nat.cast_nonneg j), ENNReal.ofReal_natCast, Nat.add_sub_cancel]

theorem strM_univ (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x)
    (hs : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ) :
    strM μ t ρ univ = ENNReal.ofReal (∑' j : ℕ, (j:ℝ) * ∫ x, ρ j x ∂μ) := by
  unfold strM
  rw [Measure.sum_apply _ MeasurableSet.univ, ENNReal.ofReal_tsum_of_nonneg (fun j => ?_) hs]
  · exact tsum_congr fun j => rowM_univ hi h0 j
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exact mul_nonneg (Nat.cast_nonneg j) (integral_nonneg_of_ae (h0 j hj))

theorem strM_finite (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x)
    (hs : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ) : IsFiniteMeasure (strM μ t ρ) :=
  ⟨by rw [strM_univ hi h0 hs]; exact ENNReal.ofReal_lt_top⟩

/-- The string measure is invariant under conjugation. -/
theorem strM_symm : (strM μ t ρ).map (fun p : X × ℝ => (p.1, -p.2)) = strM μ t ρ := by
  have hm : Measurable (fun p : X × ℝ => (p.1, -p.2)) := by fun_prop
  unfold strM
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext j
  unfold rowM
  rw [Measure.map_finset_sum hm.aemeasurable]
  refine Finset.sum_nbij' (fun k => j + 1 - k) (fun k => j + 1 - k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k hk; rw [Finset.mem_Icc] at hk; omega
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Measure.map_map hm (meas_lift _)]
    congr 1
    funext x
    change (x, -((2*(k:ℝ) - j - 1) * t)) = (x, (2*((j + 1 - k : ℕ):ℝ) - j - 1) * t)
    rw [Nat.cast_sub (by omega)]
    congr 1
    push_cast; ring

/-- Integration against the string measure. -/
theorem strM_hasSum (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ) (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x)
    (hs : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ) {f : X × ℝ → ℂ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ p, ‖f p‖ ≤ C) :
    HasSum (fun j : ℕ => ∑ k ∈ Finset.Icc 1 j, ∫ x, (ρ j x : ℂ) * f (x, (2*(k:ℝ) - j - 1) * t) ∂μ)
      (∫ p, f p ∂(strM μ t ρ)) := by
  haveI := strM_finite (t := t) hi h0 hs
  have hint : Integrable f (strM μ t ρ) :=
    (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hb)
  have h1 := hasSum_integral_measure (μ := rowM μ t ρ) hint
  have e : (fun j : ℕ => ∑ k ∈ Finset.Icc 1 j, ∫ x, (ρ j x : ℂ) * f (x, (2*(k:ℝ) - j - 1) * t) ∂μ) =
      fun j => ∫ p, f p ∂(rowM μ t ρ j) := by
    funext j
    have hle : rowM μ t ρ j ≤ strM μ t ρ := Measure.le_sum _ _
    have hk : ∀ k ∈ Finset.Icc 1 j, (μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map
        (fun x => (x, (2*(k:ℝ) - j - 1) * t)) ≤ rowM μ t ρ j := fun k hk =>
      Finset.single_le_sum (f := fun k : ℕ => (μ.withDensity fun x => ENNReal.ofReal (ρ j x)).map
        (fun x => (x, (2*(k:ℝ) - j - 1) * t))) (fun _ _ => Measure.zero_le _) hk
    unfold rowM
    rw [integral_finsetSum_measure fun k hk' => hint.mono_measure ((hk k hk').trans hle)]
    refine Finset.sum_congr rfl fun k hk' => ?_
    have hj : 1 ≤ j := by rw [Finset.mem_Icc] at hk'; omega
    rw [integral_map (meas_lift _).aemeasurable hf.aestronglyMeasurable,
      integral_withDensity_eq_integral_toReal_smul₀ (hi j hj).aemeasurable.ennreal_ofReal
        (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [h0 j hj] with x hx
    rw [ENNReal.toReal_ofReal hx, Complex.real_smul]
  rw [e]
  exact h1

/-- Λ_k(u) - Λ_k(u') for the string measure. -/
theorem strM_Lam (Γ : Chars X μ) (hi : ∀ j, 1 ≤ j → Integrable (ρ j) μ)
    (h0 : ∀ j, 1 ≤ j → ∀ᵐ x ∂μ, 0 ≤ ρ j x) (hs : Summable fun j : ℕ => (j:ℝ) * ∫ x, ρ j x ∂μ)
    (k : Γ.ι) (u u' : ℝ) :
    HasSum (fun j : ℕ => Γ.tr (ρ j) k * ((∑ r ∈ Finset.Icc 1 j,
      (Fr (Γ.τ k) |u - (2*(r:ℝ) - j - 1) * t| - Fr (Γ.τ k) |u' - (2*(r:ℝ) - j - 1) * t|) : ℝ) : ℂ))
      (Γ.Lam (strM μ t ρ) k u - Γ.Lam (strM μ t ρ) k u') := by
  haveI := strM_finite (t := t) hi h0 hs
  have hc := Γ.cont k
  have hF := continuous_Fr (Γ.τ k)
  have h1 := strM_hasSum (t := t) hi h0 hs
    (f := fun p => Γ.c k p.1 * ((Fr (Γ.τ k) |u - p.2| - Fr (Γ.τ k) |u' - p.2| : ℝ) : ℂ))
    (by fun_prop) (C := |u - u'|) (fun p => by
      rw [norm_mul, Γ.norm, one_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (Fr_lip (Γ.τ_nonneg k) (abs_nonneg _) (abs_nonneg _)).trans ?_
      have := abs_abs_sub_abs_le_abs_sub (u - p.2) (u' - p.2)
      rwa [sub_sub_sub_cancel_right] at this)
  rw [Γ.Lam_sub]
  have e : (fun j : ℕ => Γ.tr (ρ j) k * ((∑ r ∈ Finset.Icc 1 j,
      (Fr (Γ.τ k) |u - (2*(r:ℝ) - j - 1) * t| - Fr (Γ.τ k) |u' - (2*(r:ℝ) - j - 1) * t|) : ℝ) : ℂ)) =
      fun j : ℕ => ∑ r ∈ Finset.Icc 1 j, ∫ x, (ρ j x : ℂ) * (Γ.c k x *
        ((Fr (Γ.τ k) |u - (2*(r:ℝ) - j - 1) * t| - Fr (Γ.τ k) |u' - (2*(r:ℝ) - j - 1) * t| : ℝ) : ℂ)) ∂μ := by
    funext j
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    unfold Chars.tr
    rw [← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Γ.c k x * (ρ j x : ℂ) * _ = (ρ j x : ℂ) * (Γ.c k x * _)
    ring
  rw [e]
  exact h1

end Str

namespace Heights
variable {M : Model X μ} {Γ : Chars X μ} {h : Heights M Γ}

theorem tr_a (h : Heights M Γ) (n : ℕ) (k : Γ.ι) :
    Γ.tr (M.a (n+1)) k = ((Real.exp (-(Γ.τ k * (((n+1 : ℕ):ℝ) * h.t))) : ℝ) : ℂ) := by
  rw [h.A_row, h.A_tr (mul_pos (by positivity) h.t_pos), mul_comm]

/-- The transform of K_y in terms of F: K̂_y (1 + e^{-2t|k|}) = F(t+y) - F(t-y). -/
theorem Ki_tr (J : h.Joint) {y : ℝ} (hy : |y| < h.t) (k : Γ.ι) :
    Γ.tr (h.Ki y) k * (1 + ((Real.exp (-(Γ.τ k * (2 * h.t))) : ℝ) : ℂ)) =
      ((Fr (Γ.τ k) (h.t + y) - Fr (Γ.τ k) (h.t - y) : ℝ) : ℂ) := by
  have hy' := abs_lt.1 hy
  have h1 := (D_tr J (r := h.t + y) (r' := h.t - y) (by linarith) (by linarith)).2 k
  have e : (fun x => h.U x (h.t + y) - h.U x (h.t - y)) =
      fun x => π * (conv μ (h.Ki y) (M.a 2) x + h.Ki y x) := by
    funext x
    have h2 := h.U_diff 0 hy x
    simp only [zero_add, Nat.cast_one, one_mul] at h2
    rw [h2]
    rfl
  have hK := h.Ki_reg hy
  have ha : Integrable (M.a 2) μ := M.a_int 1
  rw [e, Γ.tr_smul, Γ.tr_add (Reg.conv hK.int (ker_a M 1).reg).int hK.int, Γ.tr_conv hK.int ha,
    h.tr_a 1] at h1
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine mul_left_cancel₀ hpi ?_
  rw [Complex.ofReal_mul] at h1
  rw [← h1]
  push_cast
  ring_nf

/-- F(pt+y) - F(pt-y) = 2 cosh(t|k|) e^{-pt|k|} K̂_y for p ≥ 1. -/
theorem Fr_row (J : h.Joint) {y : ℝ} (hy : |y| < h.t) (k : Γ.ι) (p : ℕ) :
    ((Fr (Γ.τ k) (((p+1 : ℕ):ℝ) * h.t + y) - Fr (Γ.τ k) (((p+1 : ℕ):ℝ) * h.t - y) : ℝ) : ℂ) =
      Γ.tr (M.a (p+1)) k * ((2 * Real.cosh (h.t * Γ.τ k) : ℝ) : ℂ) * Γ.tr (h.Ki y) k := by
  have h1 := Fr_shift (Γ.τ k) (h.t + y) (h.t - y) (p * h.t)
  rw [show ((p+1 : ℕ):ℝ) * h.t + y = h.t + y + p * h.t by push_cast; ring,
    show ((p+1 : ℕ):ℝ) * h.t - y = h.t - y + p * h.t by push_cast; ring, h1, Complex.ofReal_mul,
    ← Ki_tr J hy k, h.tr_a p]
  have h2 : Real.exp (-(Γ.τ k * (p * h.t))) * (1 + Real.exp (-(Γ.τ k * (2 * h.t)))) =
      Real.exp (-(Γ.τ k * (((p+1 : ℕ):ℝ) * h.t))) * (2 * Real.cosh (h.t * Γ.τ k)) := by
    rw [Real.cosh_eq, mul_add, ← Real.exp_add, mul_one, show ∀ a b c : ℝ, a * (2 * ((b + c)/2)) = a * b + a * c by
      intros; ring, ← Real.exp_add, ← Real.exp_add]
    congr 2 <;> push_cast <;> ring
  have h3 := congrArg (fun x : ℝ => (x : ℂ)) h2
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one] at h3
  rw [Complex.ofReal_mul]
  linear_combination Γ.tr (h.Ki y) k * h3

end Heights
#print axioms strM_Lam
#print axioms strM_symm
#print axioms strM_univ
#print axioms Heights.Fr_row
end XXZ.AnnalsGibbs.TBA.Axis
