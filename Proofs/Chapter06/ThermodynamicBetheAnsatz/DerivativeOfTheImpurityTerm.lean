import AnnalsGibbs.ClaudeTBAImp
import AnnalsGibbs.ClaudeTBADiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
Lemma 6.4 (lem:different, 13c_distinct.tex) for the infinite table at an irrational easy-plane angle: the total densities
of distinct rows are not proportional on any open interval.  The only input is `Impurity`, that is Lemma 6.3 with the
formulas (6.7), (6.9), (6.10) and the first formula of (6.11).  The second formula of (6.11), ∂_b l_j = 4π sin(πα) σ_j T_j,
is proved here by passing from rational to irrational angles.  For α > 1/2 Definition 1.1 takes the densities at 1 - α with b
replaced by -b, so the statement for all real b covers this case.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Plane

/-! ### The derivative of l_j in b -/

/-- For a finite table the solution is the analytic solution of Lemma 4.5. -/
theorem finite_sol {a : ℝ} {J : ℕ} (hL : IsLen a J) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ J) (b z : ℝ) :
    dev a b z j = Sys.rowL j (hL.complete.toAdm.W (b, z)) ∧ tot a b z j = Sys.rowL j (hL.complete.toAdm.T (b, z)) := by
  have hC := hL.complete
  have hP := planeSol hL.pos hL.le_half b z
  rw [← hL.eq_len] at hP
  have hs : PlaneSolAE a J b z (fun j x => lP0 a z j + (dev a b z j).fn x)
      (fun j x => (tot a b z j).fn x) (fun j x => (hole a b z j).fn x) := by
    refine ⟨fun i _ _ => ?_, fun i _ _ => LL.of_bdd _, fun i a b => Eventually.of_forall (hP.nl i a b),
      fun i a b => Eventually.of_forall (hP.lin i a b), fun i a b => Eventually.of_forall (hP.hole i a b)⟩
    have e : (fun x => lP0 a z i + (dev a b z i).fn x - lP0 a z i) = (dev a b z i).fn :=
      funext fun x => add_sub_cancel_left _ _
    rw [e]; exact LL.of_bdd _
  obtain ⟨a1, a2, -⟩ := hC.unique hs h1 h3
  have eqv : ∀ {f g : BInt}, (∀ᵐ x, f.fn x = g.fn x) → f = g := fun {f g} h =>
    BInt.ext (DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume (map_continuous f.fn) (map_continuous g.fn)).1 h))
  refine ⟨eqv ?_, eqv a2⟩
  filter_upwards [a1] with x hx
  exact add_left_cancel hx

/-- ∂_b l_j = 4π sin(πα) σ_j T_j for a finite table, at a fixed rapidity. -/
theorem finite_deriv {a : ℝ} {J : ℕ} (hL : IsLen a J) {j : ℕ} (h1 : 1 ≤ j) (h3 : j ≤ J) (b z x : ℝ) :
    HasDerivAt (fun b => (dev a b z j).fn x) (4 * π * Real.sin (π * a) * (row a j).σ * (tot a b z j).fn x) b := by
  have h : HasDerivAt (fun b => dev a b z j) ((4 * π * Real.sin (π * a) * (row a j).σ) • tot a b z j) b := by
    obtain ⟨i, rfl⟩ : ∃ i : Fin J, j = i + 1 := ⟨⟨j-1, by omega⟩, by simp; omega⟩
    have e : (fun b => dev a b z (i+1)) = fun b => hL.complete.toAdm.W (b, z) i := funext fun b => by
      rw [(finite_sol hL h1 h3 b z).1, Sys.rowL_succ]
    rw [e, (finite_sol hL h1 h3 b z).2, Sys.rowL_succ]
    exact hL.complete.toAdm.hasDerivAt_W b z i
  exact (ev x).hasFDerivAt.comp_hasDerivAt b h

variable {α : ℝ}

/-- T_j(x) is continuous in b. -/
theorem continuous_tot_b {N : ℕ∞} (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (z x : ℝ) :
    Continuous fun b => (tot α b z j).fn x := by
  have h3 : Continuous fun b : ℝ => (b, z) := by fun_prop
  have h4 : Continuous fun b => tot α b z j :=
    Continuous.comp (g := fun p : ℝ × ℝ => tot α p.1 p.2 j) (f := fun b => (b, z)) (continuous_sol hL h1 h2).2.1 h3
  exact (ev x).continuous.comp h4

/-- Rational angles that decrease to α. -/
theorem exists_rat_seq (h : α < 1/2) : ∃ a : ℕ → ℝ, (∀ n, α < a n ∧ a n < 1/2 ∧ ¬ Irrational (a n)) ∧
    Tendsto a atTop (𝓝 α) := by
  have h1 : ∀ n : ℕ, ∃ q : ℚ, α < q ∧ (q:ℝ) < min (1/2) (α + 1 / ((n:ℝ) + 1)) := fun n =>
    exists_rat_btwn (lt_min h (lt_add_of_pos_right _ (by positivity)))
  choose q h2 h3 using h1
  refine ⟨fun n => q n, fun n => ⟨h2 n, (h3 n).trans_le (min_le_left _ _), fun hi => hi ⟨q n, rfl⟩⟩, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun n : ℕ => α + 1 / ((n:ℝ) + 1)) ?_
    (fun n => (h2 n).le) fun n => ((h3 n).trans_le (min_le_right _ _)).le
  simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- The integrated form of the second formula of (6.11) for the infinite table. -/
theorem dev_eq_integral (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    ∫ s in (0:ℝ)..b, 4 * π * Real.sin (π * α) * (row α j).σ * (tot α s z j).fn x =
      (dev α b z j).fn x - (dev α 0 z j).fn x := by
  obtain ⟨a, ha, ht⟩ := exists_rat_seq h
  have ha0 : ∀ n, 0 < a n := fun n => h0.trans (ha n).1
  have ha2 : ∀ n, a n ≤ 1/2 := fun n => (ha n).2.1.le
  have lim := fun s : ℝ => irrational_limit h0 h.le hi ha0 ha2 ht (tendsto_const_nhds (x := s)) (tendsto_const_nhds (x := z))
  have tab : ∀ n, ∃ J : ℕ, IsLen (a n) J := fun n => by
    have h1 := isLen_len (ha0 n) (ha2 n)
    have h2 : len (a n) ≠ ⊤ := fun h3 => (ha n).2.2 ((len_eq_top_iff (ha0 n) (ha2 n)).1 h3)
    obtain ⟨J, hJ⟩ := ENat.ne_top_iff_exists.1 h2
    exact ⟨J, by rw [hJ]; exact h1⟩
  choose J hJ using tab
  have hjJ : ∀ᶠ n in atTop, j ≤ J n ∧ (row (a n) j).σ = (row α j).σ := by
    filter_upwards [(lim 0).1 j] with n h1
    rw [← (hJ n).eq_len] at h1
    exact ⟨by exact_mod_cast h1.1.le, h1.2.σ⟩
  -- the finite identities
  have fin : ∀ᶠ n in atTop, ∫ s in (0:ℝ)..b, 4 * π * Real.sin (π * a n) * (row (a n) j).σ * (tot (a n) s z j).fn x =
      (dev (a n) b z j).fn x - (dev (a n) 0 z j).fn x := by
    filter_upwards [hjJ] with n h1
    have c : Continuous fun s => 4 * π * Real.sin (π * a n) * (row (a n) j).σ * (tot (a n) s z j).fn x :=
      continuous_const.mul (continuous_tot_b (hJ n) hj (by exact_mod_cast h1.1) z x)
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => finite_deriv (hJ n) hj h1.1 s z x)
      (c.intervalIntegrable _ _)
  have l1 : Tendsto (fun n => (dev (a n) b z j).fn x - (dev (a n) 0 z j).fn x) atTop
      (𝓝 ((dev α b z j).fn x - (dev α 0 z j).fn x)) :=
    (((ev x).continuous.tendsto _).comp ((lim b).2.1 j hj).1).sub (((ev x).continuous.tendsto _).comp ((lim 0).2.1 j hj).1)
  have l2 : Tendsto (fun n => ∫ s in (0:ℝ)..b, 4 * π * Real.sin (π * a n) * (row (a n) j).σ * (tot (a n) s z j).fn x) atTop
      (𝓝 (∫ s in (0:ℝ)..b, 4 * π * Real.sin (π * α) * (row α j).σ * (tot α s z j).fn x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 4 * π * bdC α) ?_ ?_
      intervalIntegrable_const ?_
    · filter_upwards [hjJ] with n h1
      exact (continuous_const.mul (continuous_tot_b (hJ n) hj (by exact_mod_cast h1.1) z x)).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun s _ => ?_
      have h1 : |(tot (a n) s z j).fn x| ≤ bdC α := ((tot (a n) s z j).abs_le_norm x).trans
        ((tot_norm (ha0 n) (ha2 n) s z j).trans (bdC_anti h0 (ha n).1.le))
      have h2 : |(row (a n) j).σ| = 1 := by rcases sg_cases (a n) j with h | h <;> rw [h] <;> simp
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, h2, mul_one, abs_of_pos (by positivity : 0 < 4 * π)]
      have h3 := Real.abs_sin_le_one (π * a n)
      have h4 : 0 ≤ bdC α := (abs_nonneg _).trans h1
      have h5 : 4 * π * |Real.sin (π * a n)| ≤ 4 * π := mul_le_of_le_one_right (by positivity) h3
      exact mul_le_mul h5 h1 (abs_nonneg _) (by positivity)
    · refine Eventually.of_forall fun s _ => ?_
      have h1 : Tendsto (fun n => 4 * π * Real.sin (π * a n) * (row (a n) j).σ) atTop
          (𝓝 (4 * π * Real.sin (π * α) * (row α j).σ)) := by
        have h2 : Tendsto (fun n => 4 * π * Real.sin (π * a n) * (row α j).σ) atTop
            (𝓝 (4 * π * Real.sin (π * α) * (row α j).σ)) :=
          (((Real.continuous_sin.tendsto _).comp (ht.const_mul π)).const_mul (4 * π)).mul_const _
        refine h2.congr' ?_
        filter_upwards [hjJ] with n h3
        rw [h3.2]
      exact h1.mul (((ev x).continuous.tendsto _).comp ((lim s).2.1 j hj).2.1)
  exact tendsto_nhds_unique (l2.congr' fin) l1

/-- The second formula of (6.11) for the infinite table: ∂_b l_j = 4π sin(πα) σ_j T_j. -/
theorem hasDerivAt_lE (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α) (b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    HasDerivAt (fun b => lE α b z j x) (4 * π * Real.sin (π * α) * (row α j).σ * TE α b z j x) b := by
  have hc : Continuous fun s => 4 * π * Real.sin (π * α) * (row α j).σ * (tot α s z j).fn x :=
    continuous_const.mul (continuous_tot_b (inf_of_irrational h0 h.le hi) hj le_top z x)
  have h1 := (hc.integral_hasStrictDerivAt 0 b).hasDerivAt.const_add (lP0 α z j + (dev α 0 z j).fn x)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  beta_reduce
  rw [dev_eq_integral h0 h hi s z hj x, lE_apply]
  ring

/-! ### The lemma -/

/-- The dimensions u + 2v increase strictly with the row. -/
theorem dim_lt (h : α ≤ 1/2) {j k : ℕ} (hjk : j < k) :
    (row α j).u + 2 * (row α j).v < (row α k).u + 2 * (row α k).v := by
  have h1 : ∀ n, (row α n).u + 2 * (row α n).v < (row α (n+1)).u + 2 * (row α (n+1)).v := fun n => by
    have h2 := v_pos α n
    rw [row_succ h]
    by_cases h3 : (row α n).d < (row α n).c
    · rw [Step.next_sw _ h3]; dsimp only; omega
    · rw [Step.next_not _ h3]; dsimp only; omega
  exact strictMono_nat_of_lt_succ (f := fun n => (row α n).u + 2 * (row α n).v) h1 hjk

/-- For j < k the point x = (u+2v)η - iφ_u of row k, where its factor F_{0,u+2v} is singular, is a regular point of row j. -/
theorem regR_shift (h : α ≤ 1/2) (hi : Irrational α) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    RegR α (row α j).u (row α j).v (sft α j - sft α k) := by
  have hd := dim_lt h hjk
  have hu := u_pos α j hj
  obtain ⟨m, hm⟩ := (phases_int α j).1
  obtain ⟨m', hm'⟩ := (phases_int α k).1
  have q : ∀ i : ℤ, 0 ≤ i → Reg α i (sft α j - sft α k) := fun i h => by
    have h1 := reg_of hi 0 (m - m') (n := ((row α k).u + 2 * (row α k).v) - ((row α j).u + 2 * (row α j).v)) (i := i)
      (by omega)
    unfold sft
    rw [hm, hm']
    convert h1 using 1
    push_cast; ring
  exact ⟨q _ le_rfl, q _ (by omega), q _ (by omega), q _ (by omega)⟩

variable {b z : ℝ} {Z : ℕ → ℝ → ℂ → ℂ}

/-- The points of proportionality are isolated, for two rows in increasing order. -/
theorem isolated_aux (h0 : 0 < α) (h : α < 1/2) (hi : Irrational α) (hZ : Impurity α z Z) {j k : ℕ} (hj : 1 ≤ j)
    (hjk : j < k) (c x₀ : ℝ) : ¬ ∃ᶠ x in 𝓝[≠] x₀, TE α b z k x = c * TE α b z j x := fun hf => by
  have hk : 1 ≤ k := by omega
  have hs : 0 < Real.sin (π * α) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have dj := fun x => hasDerivAt_lE h0 h hi b z hj x
  have dk := fun x => hasDerivAt_lE h0 h hi b z hk x
  have d1 := hasDerivAt_lE h0 h hi b z le_rfl 0
  have T1 : 0 < TE α b z 1 0 := (((irrational_solution h0 h.le hi).2.2.1 b z 1 le_rfl).1 0).1
  have hl : 4 * π * Real.sin (π * α) * (row α 1).σ * TE α b z 1 0 ≠ 0 := by
    have e : (row α 1).σ = 1 := rfl
    rw [e]; positivity
  have hf' : ∃ᶠ x in 𝓝[≠] x₀, 4 * π * Real.sin (π * α) * (row α k).σ * TE α b z k x =
      (c * (row α j).σ * (row α k).σ) * (4 * π * Real.sin (π * α) * (row α j).σ * TE α b z j x) := hf.mono fun x hx => by
    have e : (row α j).σ * (row α j).σ = 1 := by rcases sg_cases α j with h | h <;> rw [h] <;> norm_num
    rw [hx]
    linear_combination (-(4 * π * Real.sin (π * α) * (row α k).σ * c * TE α b z j x)) * e
  exact hZ.rows_false hi (u_pos α j hj) (v_pos α j) (u_pos α k hk) (v_pos α k) (regR_shift h.le hi hj hjk) d1 hl
    fun δ h1 h2 => hZ.rows_near (regR_real hi hj) (regR_real hi hk) (fun x => hZ.row_deriv hi hj (dj x))
      (fun x => hZ.row_deriv hi hk (dk x)) hf' h1 h2

/-- The points of proportionality of two rows of the infinite table are isolated. -/
theorem isolated_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hZ : Impurity α z Z) {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hjk : j ≠ k) (c x₀ : ℝ) : ¬ ∃ᶠ x in 𝓝[≠] x₀, TE α b z j x = c * TE α b z k x := fun hf => by
  have h' : α < 1/2 := lt_of_le_of_ne h fun e => hi ⟨1/2, by rw [e]; norm_num⟩
  have pos : ∀ i, 1 ≤ i → ∀ x, 0 < TE α b z i x := fun i hi1 x =>
    (((irrational_solution h0 h hi).2.2.1 b z i hi1).1 x).1
  rcases lt_or_gt_of_ne hjk with h1 | h1
  · refine isolated_aux (b := b) h0 h' hi hZ hj h1 c⁻¹ x₀ (hf.mono fun x hx => ?_)
    have h2 : c ≠ 0 := fun h3 => by rw [h3, zero_mul] at hx; exact (pos j hj x).ne' hx
    rw [hx, inv_mul_cancel_left₀ h2]
  · exact isolated_aux h0 h' hi hZ hk h1 c x₀ hf

/-- **Lemma 6.4 (lem:different) for the infinite table at an irrational easy-plane angle**: on every open interval the
total densities T_j, T_k of two distinct rows are linearly independent, for all real b and z. -/
theorem lemma_6_4_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hZ : Impurity α z Z) {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hjk : j ≠ k) {u v : ℝ} (huv : u < v) {p q : ℝ}
    (hpq : ∀ x ∈ Ioo u v, p * TE α b z j x + q * TE α b z k x = 0) : p = 0 ∧ q = 0 :=
  Smooth.indep_of_isolated (fun x => (((irrational_solution h0 h hi).2.2.1 b z k hk).1 x).1)
    (isolated_easyPlane h0 h hi hZ hj hk hjk) huv hpq

/-- The ratio T_j/T_k of two distinct rows takes each value finitely often on a compact interval. -/
theorem ratio_finite_easyPlane (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (hZ : Impurity α z Z) {j k : ℕ} (hj : 1 ≤ j)
    (hk : 1 ≤ k) (hjk : j ≠ k) (c u v : ℝ) : {x ∈ Icc u v | TE α b z j x = c * TE α b z k x}.Finite :=
  Smooth.finite_of_isolated (isolated_easyPlane h0 h hi hZ hj hk hjk c) u v

#print axioms hasDerivAt_lE
#print axioms lemma_6_4_easyPlane
#print axioms ratio_finite_easyPlane
end XXZ.AnnalsGibbs.TBA.Imp
end
