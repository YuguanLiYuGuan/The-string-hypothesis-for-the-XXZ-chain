import StringsIX.CumulIXSeries

/-! Finite-volume Taylor error in the form used for a logarithm of a
Loschmidt echo in a product state.  The bound itself is an explicit
argument.  This file normalizes by the volume and adds back the
zero-temperature-parameter constant. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1200000
variable {n R : ℕ}

/-- A specialization of the uniform geometric estimate of Wild and
Alhambra. Here the number of bonds is L, and N is one more than the
degree retained. A prefactor of L is allowed on the right. -/
def UniformRemainder (G : ℕ → ℝ → ℂ) : Prop :=
  ∃ T : ℝ, 0 < T ∧ ∀ x : ℝ, |x| < T → ∀ (N L : ℕ), 2 ≤ N → 3 ≤ L →
    ‖G L x - polynomial (values (G L)) N x‖ ≤
      L * (|x|/T)^N / (1-|x|/T)

theorem polynomial_shift (f : ℝ → ℂ) (c : ℂ) (L : ℕ) (x : ℝ) (N : ℕ) :
    polynomial (values (fun y => c + f y / L)) (N+1) x =
      c + polynomial (values f) (N+1) x / L := by
  induction N with
  | zero =>
    simp only [polynomial,values,Nat.zero_add,range_one,sum_singleton,pow_zero,one_smul,
      iteratedDeriv_zero,Nat.factorial_zero,Nat.cast_one,div_one]
  | succ N ih =>
    simp only [polynomial] at ih ⊢
    rw [sum_range_succ _ (N+1),sum_range_succ _ (N+1),ih]
    unfold values
    rw [iteratedDeriv_const_add (Nat.succ_pos _),iteratedDeriv_div_const]
    simp only [Complex.real_smul]
    ring

theorem shifted_error (f : ℝ → ℂ) (c : ℂ) (L : ℕ) (x : ℝ)
    (N : ℕ) (hn : 0 < N) :
    ‖(c + f x / L) - polynomial (values (fun y => c + f y / L)) N x‖ =
      ‖f x - polynomial (values f) N x‖ / L := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [polynomial_shift,add_sub_add_left_eq_sub,←sub_div,norm_div,Complex.norm_natCast]

theorem tail_of_remainder {F G : ℕ → ℝ → ℂ} (h : UniformRemainder G)
    (he : ∀ᶠ L in atTop, ∃ c : ℂ, F L = fun y => c + G L y / L) : Tail F := by
  obtain ⟨T,hT,hG⟩ := h
  have hu : ∀ᶠ x : ℝ in 𝓝 0, |x| < T :=
    (continuous_abs.continuousAt.eventually (gt_mem_nhds (by simpa using hT)))
  filter_upwards [hu] with x hx
  let q := |x|/T
  have hq : q < 1 := (div_lt_one hT).mpr hx
  refine ⟨(1-q)⁻¹,q,div_nonneg (abs_nonneg _) hT.le,hq,?_⟩
  filter_upwards [eventually_ge_atTop 2] with N hN
  filter_upwards [eventually_ge_atTop 3,he] with L hL hF
  obtain ⟨c,hc⟩ := hF
  rw [hc,shifted_error _ _ _ _ _ (by omega)]
  refine (div_le_div_of_nonneg_right (hG x hx N L hN hL) (Nat.cast_nonneg L)).trans_eq ?_
  have hl : (L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp : 1-q ≠ 0 := (sub_pos.mpr hq).ne'
  change (L:ℝ) * q^N / (1-q) / L = _
  field_simp

theorem identify_of_remainder {F G : ℕ → ℝ → ℂ} {p : ℝ → ℂ} {a : ℕ → ℂ}
    (h : UniformRemainder G)
    (he : ∀ᶠ L in atTop, ∃ c : ℂ, F L = fun y => c + G L y / L)
    (hj : ∀ k, ∀ᶠ L in atTop, values (F L) k = a k)
    (ht : ∀ x, Tendsto (fun L => F L x) atTop (𝓝 (p x))) :
    AnalyticAt ℝ p 0 ∧ ∀ k, iteratedDeriv k p 0 = a k :=
  identify hj ht (tail_of_remainder h he)

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.polynomial_shift
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.shifted_error
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.tail_of_remainder
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant.identify_of_remainder
end XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Cumulant
end
