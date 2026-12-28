import AnnalsGibbs.ClaudeTBALemma41

/-!
The proof of Lemma 4.1 (06_hyperbolic.tex:43-57), for the rows j ≥ 1 and all rapidities.

Bounded functions with |d| ≤ K|d| vanish.  The iteration of (4.2) from l⁰ is monotone in the direction of sign b and stays between
l⁰ and l⁰ + 4π b g a.  The first n terms of G K (1-q) on the function 1 telescope to at most 1 - (Kq)ⁿ1.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Real BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

section Iterates
variable {Ω : Type*} [MeasurableSpace Ω] {κ : Kernel Ω Ω} [IsSubMarkov κ]

/-- The first n terms of Σ (Kq)^m K(1-q) on the function 1 add up to at most 1 - (Kq)ⁿ 1. -/
theorem sum_iter_telescope {q : Ω → ℝ} (hq : BM q) (hq0 : ∀ y, 0 ≤ q y) (n : ℕ) (ω : Ω) :
    ∑ m ∈ Finset.range n, iter κ q (fun ω => ∫ y, (1 - q y) ∂κ ω) m ω ≤ 1 - iter κ q (fun _ => 1) n ω := by
  have h1 : BM fun _ : Ω => (1:ℝ) := BM.const 1
  have hd : BM fun ω => ∫ y, (1 - q y) ∂κ ω := (h1.sub hq).kernel
  have hk : BM fun ω => ∫ y, q y * 1 ∂κ ω := (hq.mul h1).kernel
  have hle : ∀ ω, (∫ y, (1 - q y) ∂κ ω) + ∫ y, q y * 1 ∂κ ω ≤ 1 := by
    intro ω
    have : (∫ y, (1 - q y) ∂κ ω) + ∫ y, q y * 1 ∂κ ω = (κ ω).real univ := by
      simp only [mul_one]
      rw [integral_sub (integrable_const _) (hq.integrable _)]
      simp
    rw [this]
    exact mass_real_le (κ := κ) ω
  have hstep : ∀ m, iter κ q (fun ω => ∫ y, (1 - q y) ∂κ ω) m ω + iter κ q (fun _ => 1) (m+1) ω ≤ iter κ q (fun _ => 1) m ω := by
    intro m
    rw [iter_succ', ← iter_add hq hd hk]
    exact iter_mono hq hq0 (hd.add hk) h1 hle m ω
  induction n with
  | zero => simp [iter]
  | succ n ih => rw [Finset.sum_range_succ]; linarith [hstep n]

end Iterates

namespace Table
variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (D : Table Ω)

/-- The iterates of u ↦ β σ + K(h(l⁰+u) - h(l⁰)) from zero, for real β. -/
def riter (β : ℝ) (n : ℕ) (ω : Ω) : ℝ := (D.approx β n ω).re

theorem ofReal_riter (β : ℝ) (n : ℕ) (ω : Ω) : (D.riter β n ω : ℂ) = D.approx β n ω :=
  Complex.ext rfl (by simp [D.approx_real])

theorem riter_bm (β : ℝ) (n : ℕ) : BM (D.riter β n) := by
  obtain ⟨M, hM⟩ := (D.approx_bm β n).bdd
  exact ⟨Complex.measurable_re.comp (D.approx_bm β n).meas, M, fun ω => (Complex.abs_re_le_norm _).trans (hM ω)⟩

theorem riter_zero (β : ℝ) (ω : Ω) : D.riter β 0 ω = 0 := rfl

theorem riter_succ (β : ℝ) (n : ℕ) (ω : Ω) :
    D.riter β (n+1) ω = β * D.σ ω + ∫ y, D.rincr (D.riter β n) y ∂D.κ ω := by
  have hi : ∀ y, D.incr (D.approx β n) y = ((D.rincr (D.riter β n) y : ℝ) : ℂ) := by
    intro y
    rw [incr, ← D.ofReal_riter, ← Complex.ofReal_add, tsoft_ofReal, rincr]
    push_cast
    ring
  have h : (D.riter β (n+1) ω : ℂ) = β * D.σ ω + ∫ y, D.incr (D.approx β n) y ∂D.κ ω := D.ofReal_riter β (n+1) ω
  simp only [hi] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem riter_mono {β : ℝ} (hβ : 0 ≤ β) (n : ℕ) (ω : Ω) : D.riter β n ω ≤ D.riter β (n+1) ω := by
  induction n generalizing ω with
  | zero =>
    rw [riter_succ, riter_zero]
    refine add_nonneg (mul_nonneg hβ (D.σ_nonneg ω)) (integral_nonneg fun y => ?_)
    simp [rincr, riter_zero]
  | succ n ih =>
    rw [riter_succ, riter_succ]
    exact add_le_add le_rfl (kernel_mono (κ := D.κ) (D.rincr_bm (D.riter_bm β n)) (D.rincr_bm (D.riter_bm β (n+1)))
      (fun y => sub_le_sub_right (soft_mono.monotone (add_le_add le_rfl (ih y))) _) ω)

theorem riter_anti {β : ℝ} (hβ : β ≤ 0) (n : ℕ) (ω : Ω) : D.riter β (n+1) ω ≤ D.riter β n ω := by
  induction n generalizing ω with
  | zero =>
    rw [riter_succ, riter_zero]
    refine add_nonpos (mul_nonpos_of_nonpos_of_nonneg hβ (D.σ_nonneg ω)) (integral_nonpos fun y => ?_)
    simp [rincr, riter_zero]
  | succ n ih =>
    rw [riter_succ, riter_succ]
    exact add_le_add le_rfl (kernel_mono (κ := D.κ) (D.rincr_bm (D.riter_bm β (n+1))) (D.rincr_bm (D.riter_bm β n))
      (fun y => sub_le_sub_right (soft_mono.monotone (add_le_add le_rfl (ih y))) _) ω)

theorem abs_riter_le (β : ℝ) (n : ℕ) (ω : Ω) : |D.riter β n ω| ≤ |β| * D.a ω := by
  have h := (D.approx_spec β n).2 ω
  rw [← D.ofReal_riter, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h

theorem tendsto_riter (β : ℝ) (ω : Ω) : Tendsto (fun n => D.riter β n ω) atTop (𝓝 (D.sol β ω)) :=
  (Complex.continuous_re.tendsto _).comp (D.tendsto_approx β ω)

end Table

section Operator
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

/-- **Absorption** (06_hyperbolic.tex:45-46): bounded functions of the rows j ≥ 1 and the rapidity with |d| ≤ K|d| vanish. -/
theorem KOp_absorb (S : HalfKernel X μ) {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    {d : ℕ → X → E} (hm : ∀ i, 1 ≤ i → Measurable (d i)) {C : ℝ} (hC : ∀ i, 1 ≤ i → ∀ x, ‖d i x‖ ≤ C)
    (h : ∀ j, 1 ≤ j → ∀ x, ‖d j x‖ ≤ KOp μ S.s (fun i y => ‖d i y‖) j x) {j : ℕ} (hj : 1 ≤ j) (x : X) : d j x = 0 := by
  let D : ℕ × X → ℝ := fun p => if p.1 = 0 then 0 else ‖d p.1 p.2‖
  have hDs : ∀ n x, D (n+1, x) = ‖d (n+1) x‖ := fun n x => by simp [D]
  have hD0 : ∀ ω, 0 ≤ D ω := by
    rintro ⟨n, x⟩
    cases n with
    | zero => simp [D]
    | succ n => rw [hDs]; exact norm_nonneg _
  have hD : BM D := by
    refine ⟨measurable_rows fun n => ?_, max C 0, ?_⟩
    · cases n with
      | zero => simp [D]
      | succ n => simp only [hDs]; exact (hm (n+1) (by omega)).norm
    · intro ω
      rw [Real.norm_of_nonneg (hD0 ω)]
      obtain ⟨n, x⟩ := ω
      cases n with
      | zero => simp [D]
      | succ n => rw [hDs]; exact (hC (n+1) (by omega) x).trans (le_max_left _ _)
  have key : ∀ ω, D ω ≤ ∫ y, D y ∂S.walk ω := by
    rintro ⟨n, x⟩
    cases n with
    | zero => rw [S.integral_walk_zero]; simp [D]
    | succ n =>
      rw [S.integral_walk hD.meas (fun n => HalfKernel.bm_row hD _), hDs]
      refine (h (n+1) (by omega) x).trans (le_of_eq (KOp_congr (fun i hi y => ?_) (by omega) x))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
      exact (hDs m y).symm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h1 := S.walk_absorbs D hD hD0 key (n+1, x)
  rw [hDs] at h1
  exact norm_eq_zero.1 h1

theorem KqOp_iterate_congr {s : X → ℝ} {q h h' : ℕ → X → ℝ} (hh : ∀ i, 1 ≤ i → ∀ y, h i y = h' i y) (n : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (x : X) : (KqOp μ s q)^[n] h j x = (KqOp μ s q)^[n] h' j x := by
  induction n generalizing j x with
  | zero => exact hh j hj x
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact KOp_congr (fun i hi y => by rw [ih hi]) hj x

end Operator

namespace Model
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] (M : Model X μ)

/-- The iterates of l ↦ 4πbg e₁ s + K log(1+e^l) that start at l⁰. -/
def picard (z b : ℝ) : ℕ → ℕ → X → ℝ
  | 0 => fun j _ => lref z j
  | n + 1 => fun j x => 4 * π * b * M.g * src M.S.s j x +
      KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (picard z b n i y))) j x

theorem picard_eq (z b : ℝ) (n m : ℕ) (x : X) :
    M.picard z b n (m+1) x = lref z (m+1) + (M.table z).riter (M.β b) n (m+1, x) := by
  induction n generalizing m x with
  | zero => rw [Table.riter_zero, add_zero]; rfl
  | succ n ih =>
    set D := M.table z
    have hu : BM (D.riter (M.β b) n) := D.riter_bm _ _
    have hl : ∀ m y, D.l0 (m+1, y) = lref z (m+1) := fun m y => lΩ_succ z m y
    have h2 := D.integral_soft hu (m+1, x)
    have hm : Measurable fun y => soft (D.l0 y + D.riter (M.β b) n y) :=
      continuous_soft.measurable.comp (D.l0_cont.measurable.add hu.meas)
    obtain ⟨C, hC⟩ := hu.bdd
    have hb : ∀ m, BM fun y : X => soft (D.l0 (m+1, y) + D.riter (M.β b) n (m+1, y)) := by
      intro m
      refine ⟨hm.comp measurable_prodMk_left, |soft (lref z (m+1))| + C, fun y => ?_⟩
      have h3 := soft_lipschitz (lref z (m+1) + D.riter (M.β b) n (m+1, y)) (lref z (m+1))
      rw [add_sub_cancel_left] at h3
      rw [hl, Real.norm_eq_abs]
      have h5 := abs_sub_abs_le_abs_sub (soft (lref z (m+1) + D.riter (M.β b) n (m+1, y))) (soft (lref z (m+1)))
      have h6 : |D.riter (M.β b) n (m+1, y)| ≤ C := hC _
      linarith
    rw [M.table_rows z hm hb, hl] at h2
    rw [Table.riter_succ]
    have h8 : KOp μ M.S.s (fun i y => Real.log (1 + Real.exp (M.picard z b n i y))) (m+1) x =
        KOp μ M.S.s (fun i y => soft (D.l0 (i, y) + D.riter (M.β b) n (i, y))) (m+1) x := by
      refine KOp_congr (fun i hi y => ?_) (by omega) x
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [ih, hl]; rfl
    change 4 * π * b * M.g * src M.S.s (m+1) x + KOp μ M.S.s _ (m+1) x = _
    rw [h8, h2]
    have h9 : D.σ (m+1, x) = src M.S.s (m+1) x := rfl
    rw [h9]
    unfold β
    ring

/-- **The iteration for b ≥ 0** (06_hyperbolic.tex:49-51): l⁰ ≤ l^(n) ≤ l^(n+1) ≤ l⁰ + 4πbg a in every row j ≥ 1. -/
theorem picard_nonneg (z : ℝ) {b : ℝ} (hb : 0 ≤ b) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    lref z j ≤ M.picard z b n j x ∧ M.picard z b n j x ≤ M.picard z b (n+1) j x ∧
      M.picard z b n j x ≤ lref z j + 4 * π * b * M.g * M.a j x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hβ : 0 ≤ M.β b := by unfold β; have := M.g_pos; positivity
  have h0 : 0 ≤ (M.table z).riter (M.β b) n (m+1, x) :=
    monotone_nat_of_le_succ (f := fun n => (M.table z).riter (M.β b) n (m+1, x))
      (fun n => (M.table z).riter_mono hβ n _) (Nat.zero_le n)
  have h1 := (le_abs_self _).trans ((M.table z).abs_riter_le (M.β b) n (m+1, x))
  rw [abs_of_nonneg hβ] at h1
  change _ ≤ _ * M.aΩ (m+1, x) at h1
  rw [aΩ_succ] at h1
  have e : M.β b * M.a (m+1) x = 4 * π * b * M.g * M.a (m+1) x := rfl
  rw [picard_eq, picard_eq]
  exact ⟨by linarith, by linarith [(M.table z).riter_mono hβ n (m+1, x)], by linarith⟩

/-- **The iteration for b ≤ 0**: l⁰ + 4πbg a ≤ l^(n+1) ≤ l^(n) ≤ l⁰ in every row j ≥ 1. -/
theorem picard_nonpos (z : ℝ) {b : ℝ} (hb : b ≤ 0) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    M.picard z b n j x ≤ lref z j ∧ M.picard z b (n+1) j x ≤ M.picard z b n j x ∧
      lref z j + 4 * π * b * M.g * M.a j x ≤ M.picard z b n j x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have hβ : M.β b ≤ 0 := by
    unfold β
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hb) M.g_pos.le
  have h0 : (M.table z).riter (M.β b) n (m+1, x) ≤ 0 :=
    antitone_nat_of_succ_le (f := fun n => (M.table z).riter (M.β b) n (m+1, x))
      (fun n => (M.table z).riter_anti hβ n _) (Nat.zero_le n)
  have h1 := (neg_le_abs _).trans ((M.table z).abs_riter_le (M.β b) n (m+1, x))
  rw [abs_of_nonpos hβ] at h1
  change _ ≤ _ * M.aΩ (m+1, x) at h1
  rw [aΩ_succ] at h1
  have e : M.β b * M.a (m+1) x = 4 * π * b * M.g * M.a (m+1) x := rfl
  rw [picard_eq, picard_eq]
  exact ⟨by linarith, by linarith [(M.table z).riter_anti hβ n (m+1, x)], by linarith⟩

/-- The iterates converge to the solution of (4.2), (4.4) in every row and at every rapidity. -/
theorem tendsto_picard (z b : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    Tendsto (fun n => M.picard z b n j x) atTop (𝓝 (M.l z b j x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  refine Tendsto.congr (fun n => (M.picard_eq z b n m x).symm) ?_
  exact ((M.table z).tendsto_riter (M.β b) (m+1, x)).const_add _

/-- The telescoping bound (06_hyperbolic.tex:56-57): Σ_{m<n} (Kq)^m K(1-q) 1 ≤ 1 - (Kq)ⁿ 1 in every row j ≥ 1. -/
theorem telescope (z b : ℝ) (n : ℕ) {j : ℕ} (hj : 1 ≤ j) (x : X) :
    ∑ m ∈ Finset.range n, (KqOp μ M.S.s (M.q z b))^[m] (KOp μ M.S.s fun i y => 1 - M.q z b i y) j x ≤
      1 - (KqOp μ M.S.s (M.q z b))^[n] (fun _ _ => 1) j x := by
  set D := M.table z
  set Q := D.q (M.β b)
  have hQ : BM Q := D.q_bm _
  have h1 : BM fun _ : ℕ × X => (1:ℝ) := BM.const 1
  have h1Q : BM fun y => 1 - Q y := h1.sub hQ
  have hb : BM fun ω => ∫ y, (1 - Q y) ∂D.κ ω := h1Q.kernel
  have h := sum_iter_telescope (κ := D.κ) hQ (fun y => (D.q_pos _ y).le) n (j, x)
  have hq' : ∀ i, 1 ≤ i → ∀ y, Q (i, y) = M.q z b i y := fun i hi y => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact M.table_q z b m y
  have e1 : ∀ m, iter D.κ Q (fun ω => ∫ y, (1 - Q y) ∂D.κ ω) m (j, x) =
      (KqOp μ M.S.s (M.q z b))^[m] (KOp μ M.S.s fun i y => 1 - M.q z b i y) j x := by
    intro m
    rw [show iter D.κ Q (fun ω => ∫ y, (1 - Q y) ∂D.κ ω) m (j, x) = _ from iter_eq M.S hQ hb m hj x, KqOp_congr hq' m hj x]
    refine KqOp_iterate_congr (fun i hi y => ?_) m hj x
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [M.table_rows z h1Q.meas (fun n => HalfKernel.bm_row h1Q _)]
    exact KOp_congr (fun i hi y => by rw [hq' i hi]) hi y
  have e2 : iter D.κ Q (fun _ => 1) n (j, x) = (KqOp μ M.S.s (M.q z b))^[n] (fun _ _ => 1) j x := by
    rw [show iter D.κ Q (fun _ => 1) n (j, x) = _ from iter_eq M.S hQ h1 n hj x, KqOp_congr hq' n hj x]
  simp only [e1, e2] at h
  exact h

end Model

#print axioms sum_iter_telescope
#print axioms KOp_absorb
#print axioms Model.picard_nonneg
#print axioms Model.picard_nonpos
#print axioms Model.tendsto_picard
#print axioms Model.telescope
end XXZ.AnnalsGibbs.TBA
end
