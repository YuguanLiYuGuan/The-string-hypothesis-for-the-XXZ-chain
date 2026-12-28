import AnnalsGibbs.ClaudeTBAGapB7

/-!
The linear problem (q⁻¹ - 𝒦_{[1,t]}) Y = e_j ψ on a prefix of an infinite table: bounds for its solution that do not depend on t
(08_easyplane.tex:431-445).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical

namespace XXZ.AnnalsGibbs.TBA

/-! ### One input in the elimination -/

namespace Rows
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] {J : ℕ} (R : Rows E J)

/-- The contribution of an input in row j alone is at most 2 ‖g_j‖ in every row i ≤ j. -/
theorem G_single {g : ℕ → E} {j : ℕ} (hg : ∀ i, i ≠ j → g i = 0) {k i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) (h : i + k = J)
    (h3 : j ≤ J) : ‖R.G g k i‖ ≤ 2 * ‖g j‖ := by
  have hj : 1 ≤ j := h1.trans h2
  have key : ∀ k, j + k = J → ‖R.G g k j‖ ≤ 2 * ‖g j‖ := fun k hk => by
    have h4 := (R.invariants k j hj hk).2.1
    cases k with
    | zero => exact geo_apply_norm h4 _
    | succ k =>
      have h5 : R.G g k (j+1) = 0 := R.G_eq_zero k (j+1) fun i hi => hg i (by omega)
      change ‖geo (R.q j * R.P (k+1) j) (g j + R.q j (if R.sw j then - R.s (j+1) (R.G g k (j+1)) else
        R.s (j+1) (R.G g k (j+1))))‖ ≤ _
      rw [h5, map_zero, neg_zero, ite_self, map_zero, add_zero]
      exact geo_apply_norm h4 _
  obtain ⟨m, rfl⟩ : ∃ m, j = i + m := ⟨j - i, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, k = n + m := ⟨k - m, by omega⟩
  exact (R.G_le_add m i h1 (by omega) fun l a b => hg l (by omega)).trans (key n (by omega))

/-- **One input** (08_easyplane.tex:437-441): the solution with an input in row j alone satisfies ‖H_i‖ ≤ 2 min(i, j) ‖g_j‖ in
every row, whatever the number of rows. -/
theorem single_norm {H g : ℕ → E} {j : ℕ} (h2 : j ≤ J) (h0 : H 0 = 0) (hg : ∀ i, i ≠ j → g i = 0)
    (h : ∀ i, 1 ≤ i → i ≤ J → H i = g i + R.q i (R.cpl H i)) : ∀ i, i ≤ J → ‖H i‖ ≤ 2 * (min i j : ℕ) * ‖g j‖ := by
  intro i
  induction i with
  | zero => intro _; rw [h0, norm_zero]; positivity
  | succ i ih =>
    intro hi
    have hk : i + 1 + (J - (i+1)) = J := by omega
    rw [R.reduce (J - (i+1)) (i+1) (by omega) hk fun l a b => h l (by omega) b, Nat.add_sub_cancel]
    have hW := (R.W (J - (i+1)) (i+1)).le_of_opNorm_le (R.W_norm (by omega) hk) (H i)
    rw [one_mul] at hW
    have h4 := ih (by omega)
    by_cases h5 : i + 1 ≤ j
    · have h6 := R.G_single hg (show 1 ≤ i+1 by omega) h5 hk h2
      rw [min_eq_left h5]
      rw [min_eq_left (by omega : i ≤ j)] at h4
      refine (norm_add_le _ _).trans ((add_le_add (hW.trans h4) h6).trans (le_of_eq ?_))
      push_cast; ring
    · rw [R.G_eq_zero _ (i+1) fun l hl => hg l (by omega), add_zero, min_eq_right (by omega)]
      rw [min_eq_right (by omega : j ≤ i)] at h4
      exact hW.trans h4

end Rows

namespace Plane
variable {α : ℝ} {N : ℕ∞}

/-! ### The operator on the rows 1, …, t -/

/-- The rows 1, …, t of a sequence of functions. -/
def trunc (t : ℕ) (Y : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ := if 1 ≤ i ∧ i ≤ t then Y i x else 0

theorem trunc_of {t : ℕ} (Y : ℕ → ℝ → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) : trunc t Y i = Y i :=
  funext fun _ => ite_eq_left ⟨h1, h2⟩

theorem trunc_not {t : ℕ} (Y : ℕ → ℝ → ℝ) {i : ℕ} (h : ¬ (1 ≤ i ∧ i ≤ t)) : trunc t Y i = fun _ => 0 :=
  funext fun _ => ite_eq_right h

/-- 𝒦_{[1,t]} with its diagonal term in row t is `KP α t`, and it is 𝒦 on sequences that vanish beyond row t. -/
theorem KP_trunc {t : ℕ} (ht : (t:ℕ∞) < N) (Y : ℕ → ℝ → ℝ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) (x : ℝ) :
    KP α N (trunc t Y) i x = KP α t Y i x := by
  have hi : (i:ℕ∞) < N := lt_of_le_of_lt (by exact_mod_cast h2) ht
  unfold KP
  rw [trunc_of Y h1 h2, ite_eq_left hi]
  congr 1
  congr 1
  · by_cases h : 2 ≤ i
    · rw [ite_eq_left h, ite_eq_left h, trunc_of Y (by omega) (by omega)]
    · rw [ite_eq_right h, ite_eq_right h]
  · by_cases h3 : i < t
    · rw [ite_eq_left (show (i:ℕ∞) < (t:ℕ∞) by exact_mod_cast h3), trunc_of Y (by omega) (by omega)]
    · rw [ite_eq_right (show ¬ (i:ℕ∞) < (t:ℕ∞) by exact_mod_cast h3), trunc_not Y (by omega)]
      unfold conv
      simp

/-- ⟨f, g⟩ ≤ ‖f‖ ‖g‖. -/
theorem pair_le_nrm {f g : ℝ → ℝ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ∫ x, f x * g x ≤ √(∫ x, f x ^ 2) * √(∫ x, g x ^ 2) := by
  have h1 : (∫ x, f x * g x) / 2 ≤ 1/2 * (√(∫ x, f x ^ 2) * √(∫ x, g x ^ 2)) := by
    refine le_of_young (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _) fun s hs => ?_
    have h2 : ∫ x, f x * g x ≤ ∫ x, (s / 2 * f x ^ 2 + s⁻¹ / 2 * g x ^ 2) := by
      refine integral_mono (hf.integrable_mul hg) ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _)) fun x => ?_
      have h3 : 0 ≤ s⁻¹ * (s * f x - g x) ^ 2 := by positivity
      have h4 : s⁻¹ * (s * f x - g x) ^ 2 = s * f x ^ 2 - 2 * (f x * g x) + s⁻¹ * g x ^ 2 := by field_simp; ring
      change f x * g x ≤ s / 2 * f x ^ 2 + s⁻¹ / 2 * g x ^ 2
      linarith
    rw [integral_add (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _), integral_const_mul, integral_const_mul] at h2
    linarith
  linarith

/-- **The L² bounds on a prefix** (08_easyplane.tex:433-436): if row t ends a run, 0 < q ≤ 1 and (q⁻¹ - 𝒦_{[1,t]}) Y = e_j ψ on
the rows 1, …, t, then ‖Y_j‖₂ ≤ 2 j ‖ψ‖₂ and ‖Y_i‖₂² ≤ 4 i j ‖ψ‖₂², with constants that do not depend on t. -/
theorem prefix_bound (hL : IsLen α ⊤) {t j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t) (hs : (row α t).sw) {q Y : ℕ → ℝ → ℝ} {ψ : ℝ → ℝ}
    (hq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, 0 < q i x ∧ q i x ≤ 1) (hY : ∀ i, 1 ≤ i → i ≤ t → MemLp (Y i) 2) (hψ : MemLp ψ 2)
    (h : ∀ i, 1 ≤ i → i ≤ t → ∀ᵐ x, (q i x)⁻¹ * Y i x - KP α t Y i x = if i = j then ψ x else 0) :
    √(∫ x, Y j x ^ 2) ≤ 2 * j * √(∫ x, ψ x ^ 2) ∧
      ∀ i, 1 ≤ i → i ≤ t → ∫ x, Y i x ^ 2 ≤ 4 * i * j * ∫ x, ψ x ^ 2 := by
  have ht : ((t:ℕ):ℕ∞) < ⊤ := ENat.natCast_lt_top t
  have hφ : ∀ i, MemLp (trunc t Y i) 2 := fun i => by
    by_cases hi : 1 ≤ i ∧ i ≤ t
    · rw [trunc_of Y hi.1 hi.2]; exact hY i hi.1 hi.2
    · rw [trunc_not Y hi]; exact MemLp.zero'
  have g := prefix_gap hL hφ (h1.trans h2) ht hs
  have g0 : nrm (cx (trunc t Y) (t+1)) = 0 := by
    rw [nrm_cx, trunc_not Y (by omega)]; simp
  rw [g0, mul_zero, mul_zero, add_zero] at g
  -- each row of the form is at most the pairing with the input
  have e1 : ∀ i ∈ Finset.range t, ∫ x, trunc t Y (i+1) x * (trunc t Y (i+1) x - KP α ⊤ (trunc t Y) (i+1) x) ≤
      if i + 1 = j then ∫ x, Y j x * ψ x else 0 := fun i hi => by
    have hi' : i + 1 ≤ t := by have := Finset.mem_range.1 hi; omega
    have a1 := hY (i+1) (by omega) hi'
    have e2 : (if i + 1 = j then ∫ x, Y j x * ψ x else 0) = ∫ x, Y (i+1) x * (if i + 1 = j then ψ x else 0) := by
      by_cases h3 : i + 1 = j
      · simp only [ite_eq_left h3]; rw [h3]
      · simp only [ite_eq_right h3, mul_zero, integral_zero]
    have i1 : Integrable fun x => trunc t Y (i+1) x * (trunc t Y (i+1) x - KP α ⊤ (trunc t Y) (i+1) x) :=
      ((hφ (i+1)).integrable_sq.sub (KP_pair hL hφ (hφ (i+1)) (show 1 ≤ i+1 by omega) le_top).1).congr
        (Eventually.of_forall fun x => by
          change trunc t Y (i+1) x ^ 2 - trunc t Y (i+1) x * KP α ⊤ (trunc t Y) (i+1) x = _
          ring)
    have i2 : Integrable fun x => Y (i+1) x * (if i + 1 = j then ψ x else 0) := by
      by_cases h3 : i + 1 = j
      · simp only [ite_eq_left h3]; exact a1.integrable_mul hψ
      · simp only [ite_eq_right h3, mul_zero]; exact integrable_zero _ _ _
    rw [e2]
    refine integral_mono_ae i1 i2 ?_
    filter_upwards [h (i+1) (by omega) hi'] with x hx
    rw [← hx, KP_trunc ht Y (by omega) hi' x, trunc_of Y (by omega) hi']
    obtain ⟨b1, b2⟩ := hq (i+1) (by omega) hi' x
    have b3 : 1 ≤ (q (i+1) x)⁻¹ := (one_le_inv₀ b1).2 b2
    have b4 : Y (i+1) x ^ 2 ≤ (q (i+1) x)⁻¹ * Y (i+1) x ^ 2 := le_mul_of_one_le_left (sq_nonneg _) b3
    nlinarith
  have e3 : ∑ i ∈ Finset.range t, (if i + 1 = j then ∫ x, Y j x * ψ x else 0) = ∫ x, Y j x * ψ x := by
    rw [Finset.sum_eq_single (j-1) (fun i _ hi => ite_eq_right (by omega))
      (fun hi => absurd (Finset.mem_range.2 (by omega)) hi), ite_eq_left (by omega)]
  have g1 : gapSum α t (cx (trunc t Y)) ≤ √(∫ x, Y j x ^ 2) * √(∫ x, ψ x ^ 2) :=
    (g.trans (Finset.sum_le_sum e1)).trans (e3.le.trans (pair_le_nrm (hY j h1 h2) hψ))
  have g2 : ∀ i, 1 ≤ i → i ≤ t → ∫ x, Y i x ^ 2 ≤ 2 * i * (√(∫ x, Y j x ^ 2) * √(∫ x, ψ x ^ 2)) := fun i a b => by
    have h3 := gapSum_ge (α := α) a b (cx (trunc t Y))
    rw [nrm_cx_sq, trunc_of Y a b] at h3
    exact h3.trans (mul_le_mul_of_nonneg_left g1 (by positivity))
  have p1 : 0 ≤ ∫ x, Y j x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have p2 : 0 ≤ ∫ x, ψ x ^ 2 := integral_nonneg fun x => sq_nonneg _
  have g3 : √(∫ x, Y j x ^ 2) ≤ 2 * j * √(∫ x, ψ x ^ 2) := by
    rcases (Real.sqrt_nonneg (∫ x, Y j x ^ 2)).eq_or_lt with h3 | h3
    · rw [← h3]; positivity
    · have h4 := g2 j h1 h2
      nth_rewrite 1 [← Real.sq_sqrt p1] at h4
      refine le_of_mul_le_mul_left ?_ h3
      nlinarith
  refine ⟨g3, fun i a b => (g2 i a b).trans ?_⟩
  have h5 := mul_le_mul_of_nonneg_right g3 (Real.sqrt_nonneg (∫ x, ψ x ^ 2))
  rw [mul_assoc, Real.mul_self_sqrt p2] at h5
  calc _ ≤ 2 * (i:ℝ) * (2 * j * ∫ x, ψ x ^ 2) := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- **The uniform bound in L^∞** (08_easyplane.tex:437-441): if 0 ≤ q ≤ 1 and Y = q (𝒦_{[1,t]} Y + e_j ψ) on the rows 1, …, t of
an infinite table, then ‖Y_i‖_∞ ≤ 2 min(i, j) ‖ψ‖_∞ for i ≤ t, with a constant that does not depend on t. -/
theorem prefix_sup (hL : IsLen α ⊤) {t j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t) {q Y : ℕ → ℝ →ᵇ ℝ} {ψ : ℝ →ᵇ ℝ}
    (hq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, 0 ≤ q i x ∧ q i x ≤ 1)
    (h : ∀ i, 1 ≤ i → i ≤ t → ∀ x, Y i x = q i x * ((if i = j then ψ x else 0) + KP α t (fun i y => Y i y) i x)) {i : ℕ}
    (h3 : 1 ≤ i) (h4 : i ≤ t) : ‖Y i‖ ≤ 2 * (min i j : ℕ) * ‖ψ‖ := by
  have ht : ((t:ℕ):ℕ∞) < ⊤ := ENat.natCast_lt_top t
  have hA := hL.adm (h1.trans h2) (le_top (a := (t:ℕ∞)))
  set S := tableSys hA with hS
  set q' : ℕ → ℝ →ᵇ ℝ := fun i => if 1 ≤ i ∧ i ≤ t then q i else 0 with hq'
  set Y' : ℕ → ℝ →ᵇ ℝ := fun i => if 1 ≤ i ∧ i ≤ t then Y i else 0 with hY'
  have q'1 : ∀ i x, 0 ≤ q' i x ∧ q' i x ≤ 1 := fun i x => by
    simp only [hq']
    by_cases hi : 1 ≤ i ∧ i ≤ t
    · rw [ite_eq_left hi]; exact hq i hi.1 hi.2 x
    · rw [ite_eq_right hi]; exact ⟨le_rfl, zero_le_one⟩
  have hF : S.Fill q' := ⟨fun i x => (q'1 i x).1, fun i _ x => (q'1 i x).2, fun i x => (q'1 i x).2.trans one_le_two⟩
  have hY0 : Y' 0 = 0 := ite_eq_right (by omega)
  have hYt : ∀ i, 1 ≤ i → i ≤ t → Y' i = Y i := fun i a b => ite_eq_left ⟨a, b⟩
  set g : ℕ → ℝ →ᵇ ℝ := fun i => if i = j then q' j * ψ else 0 with hg
  have key : ∀ i, 1 ≤ i → i ≤ t → Y' i = g i + repB.mu (q' i) (S.K repB Y' i) := fun i a b => by
    ext x
    have e1 : KP α t (fun i y => Y i y) i x = S.K repB Y' i x := by
      rw [← KP_trunc ht (fun i y => Y i y) a b x]
      have e2 : KP α ⊤ (trunc t fun i y => Y i y) i x = KP α ⊤ (fun i y => Y' i y) i x := by
        refine KP_congr (fun l c _ y => ?_) a le_top x
        by_cases hl : l ≤ t
        · rw [trunc_of _ c hl, hYt l c hl]
        · rw [trunc_not _ (by omega)]
          have : Y' l = 0 := ite_eq_right (by omega)
          rw [this]; rfl
      rw [e2, KP_KB hL a le_top Y' x, KB_eq hA le_top hY0 a b]
      have e3 : (if i = t ∧ (t:ℕ∞) < ⊤ then cvB (sM (row α (t+1)).c) (Y' (t+1)) else 0) = 0 := by
        have : Y' (t+1) = 0 := ite_eq_right (by omega)
        rw [this, map_zero, ite_self]
      rw [e3, add_zero]
    have e4 : q' i = q i := ite_eq_left ⟨a, b⟩
    rw [hYt i a b, h i a b x, e1, mul_add]
    change _ = g i x + q' i x * S.K repB Y' i x
    rw [e4]
    congr 1
    simp only [hg]
    by_cases hi : i = j
    · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl, e4]; rfl
    · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]; rfl
  have nsg : ∀ (l : ℕ) (f : ℝ →ᵇ ℝ), ‖S.sg l • f‖ = ‖f‖ := fun l f => by
    rw [norm_smul, Real.norm_eq_abs, S.sg_abs, one_mul]
  have h5 := (S.rows repB hF).single_norm (H := fun i => S.sg i • Y' i) (g := fun i => S.sg i • g i) h2
    (by simp only [hY0, smul_zero]) (fun i hi => by simp only [hg, ite_eq_right hi, smul_zero])
    (fun i a b => (S.lin_iff repB hF g Y' a b).1 (key i a b)) i h4
  simp only [nsg] at h5
  rw [hYt i h3 h4] at h5
  refine h5.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simp only [hg, ite_eq_left]
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x => ?_
  change ‖q' j x * ψ x‖ ≤ _
  rw [norm_mul, Real.norm_of_nonneg (q'1 j x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (q'1 j x).2).trans (ψ.norm_coe_le_norm x)

/-! ### Pairing with a solution of the homogeneous equation of the holes -/

/-- For every ψ and every j ≤ t the prefix problem Y = q (𝒦_{[1,t]} Y + e_j ψ) has a bounded continuous solution. -/
theorem prefix_exists (hL : IsLen α ⊤) {t j : ℕ} (ht1 : 1 ≤ t) {q : ℕ → ℝ →ᵇ ℝ} (hq : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1) (ψ : ℝ →ᵇ ℝ) :
    ∃ Y : ℕ → ℝ →ᵇ ℝ, (∀ i, ¬ (1 ≤ i ∧ i ≤ t) → Y i = 0) ∧ ∀ i, 1 ≤ i → i ≤ t → ∀ x,
      Y i x = q i x * ((if i = j then ψ x else 0) + KP α ⊤ (fun i y => Y i y) i x) := by
  have hA := hL.adm ht1 (le_top (a := (t:ℕ∞)))
  have hF : (tableSys hA).Fill q :=
    ⟨fun i x => (hq i x).1, fun i _ x => (hq i x).2, fun i x => (hq i x).2.trans one_le_two⟩
  obtain ⟨Z, hZ0, hZ⟩ := (tableSys hA).lin_exists repB hF fun i => if i = j then q j * ψ else 0
  set Y : ℕ → ℝ →ᵇ ℝ := fun i => if 1 ≤ i ∧ i ≤ t then Z i else 0 with hY
  have hY0 : Y 0 = 0 := ite_eq_right (by omega)
  have hYt : ∀ i, i ≤ t → Y i = Z i := fun i a => by
    rcases Nat.eq_zero_or_pos i with h | h
    · subst h; rw [hY0, hZ0]
    · exact ite_eq_left ⟨h, a⟩
  refine ⟨Y, fun i hi => ite_eq_right hi, fun i a b x => ?_⟩
  have e3 : (if i = t ∧ (t:ℕ∞) < ⊤ then cvB (sM (row α (t+1)).c) (Y (t+1)) else 0) = 0 := by
    have : Y (t+1) = 0 := ite_eq_right (by omega)
    rw [this, map_zero, ite_self]
  rw [KP_KB hL a le_top Y x, KB_eq hA le_top hY0 a b, e3, add_zero, (tableSys hA).K_congr repB (Y' := Z)
    (hYt _ (by omega)) (hYt _ b) (fun h => hYt _ (by omega)), hYt i b]
  nth_rewrite 1 [hZ i a b]
  change (if i = j then q j * ψ else 0 : ℝ →ᵇ ℝ) x + q i x * (tableSys hA).K repB Z i x = _
  rw [mul_add]
  congr 1
  by_cases hi : i = j
  · subst hi; rw [ite_eq_left rfl, ite_eq_left rfl]; rfl
  · rw [ite_eq_right hi, ite_eq_right hi, mul_zero]; rfl

/-- **Pairing on a finite prefix** (08_easyplane.tex:441-443): a solution of the homogeneous equation D = q 𝒦ᵀ D with integrable
rows satisfies |⟨ψ, D_j⟩| ≤ j ‖ψ‖_∞ ‖D_{t+1}‖₁ for every t ≥ j. -/
theorem pair_prefix (hL : IsLen α ⊤) {q : ℕ → ℝ →ᵇ ℝ} (hq : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1) {D : ℕ → ℝ → ℝ}
    (hD : ∀ i, 1 ≤ i → Integrable (D i)) (h : ∀ i, 1 ≤ i → ∀ᵐ x, D i x = q i x * KPt α ⊤ D i x) {t j : ℕ} (h1 : 1 ≤ j)
    (h2 : j ≤ t) (ψ : ℝ →ᵇ ℝ) : |∫ x, D j x * ψ x| ≤ j * ‖ψ‖ * ∫ x, |D (t+1) x| := by
  obtain ⟨Y, hY0, hY⟩ := prefix_exists hL (j := j) (h1.trans h2) hq ψ
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have ht : (((s+1:ℕ)):ℕ∞) < ⊤ := ENat.natCast_lt_top (s+1)
  have hD' : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ ⊤ → Integrable (D i) := fun i a _ => hD i a
  have g := green hL hD' Y s le_top
  rw [ite_eq_left ht] at g
  have e1 : ∀ i ∈ Finset.range (s+1), (∫ x, KPt α ⊤ D (i+1) x * Y (i+1) x) - ∫ x, D (i+1) x * KP α ⊤ (fun i => Y i) (i+1) x =
      if i + 1 = j then ∫ x, D j x * ψ x else 0 := fun i hi => by
    have hi' : i + 1 ≤ s + 1 := by have := Finset.mem_range.1 hi; omega
    rw [← integral_sub (pair_KPt hL hD' (Y (i+1)) (by omega) le_top).1 (pair_KP hL (hD (i+1) (by omega)) Y (by omega) le_top).1]
    have e2 : ∫ x, (KPt α ⊤ D (i+1) x * Y (i+1) x - D (i+1) x * KP α ⊤ (fun i => Y i) (i+1) x) =
        ∫ x, D (i+1) x * (if i + 1 = j then ψ x else 0) := by
      refine integral_congr_ae ?_
      filter_upwards [h (i+1) (by omega)] with x hx
      rw [hY (i+1) (by omega) hi' x, hx]
      ring
    rw [e2]
    by_cases h3 : i + 1 = j
    · simp only [ite_eq_left h3]; rw [h3]
    · simp only [ite_eq_right h3, mul_zero, integral_zero]
  rw [Finset.sum_congr rfl e1, Finset.sum_eq_single (j-1) (fun i _ hi => ite_eq_right (by omega))
    (fun hi => absurd (Finset.mem_range.2 (by omega)) hi), ite_eq_left (by omega)] at g
  have hYn : ‖Y (s+1)‖ ≤ 2 * j * ‖ψ‖ := by
    have := prefix_sup hL h1 h2 (fun i _ _ => hq i) (Y := Y) (ψ := ψ) (fun i a b x => by
      rw [hY i a b x, ← KP_trunc ht (fun i y => Y i y) a b x]
      congr 2
      refine KP_congr (fun l c _ y => ?_) a le_top x
      by_cases hl : l ≤ s + 1
      · rw [trunc_of _ c hl]
      · rw [trunc_not _ (by omega), hY0 l (by omega)]; rfl) (show 1 ≤ s+1 by omega) le_rfl
    rwa [min_eq_right h2] at this
  have hc := hL.c_pos (show 1 ≤ s+1+1 by omega) (le_top (a := ((s+1+1:ℕ):ℕ∞)))
  have hb : ∀ x, |conv (sP (row α (s+1+1)).c) (Y (s+1)) x| ≤ j * ‖ψ‖ := fun x => by
    have := conv_abs_le (half_sP hc) (Y (s+1)) (fun x => (Y (s+1)).norm_coe_le_norm x) x
    refine this.trans ?_
    linarith
  rw [g]
  unfold bdy
  rw [ite_eq_left (by omega), hY0 (s+1+1) (by omega), Nat.add_sub_cancel]
  have e3 : ∫ x, D (s+1) x * conv (sP (row α (s+1+1)).c) (0 : ℝ →ᵇ ℝ) x = 0 := by
    simp [conv]
  rw [e3, zero_sub, neg_neg, abs_mul]
  have e4 : |(row α (s+1+1)).σ * (row α (s+1)).σ| = 1 := by
    rw [← abs_one, ← sq_eq_sq_iff_abs_eq_abs, mul_pow]
    have a1 := sg_sq α (s+1+1); have a2 := sg_sq α (s+1)
    rw [sq, sq, a1, a2]; norm_num
  rw [e4, one_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  rw [mul_comm, ← integral_mul_const]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => abs_nonneg _) ((hD _ (by omega)).abs.mul_const _)
    (Eventually.of_forall fun x => ?_)
  change |D (s+1+1) x * _| ≤ |D (s+1+1) x| * _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _)

/-- **Linear uniqueness with a rate** (08_easyplane.tex:431-445): two competitors with the same fillings satisfy
|⟨ψ, H_j - H'_j⟩| ≤ 2 j ‖ψ‖_∞ / u_t at every run end t ≥ j, and u_t → ∞ along the run ends. -/
theorem Competitor.holes_rate (hL : IsLen α ⊤) {T ρ T' ρ' : ℕ → ℝ → ℝ} {τ τ' : ℝ → ℝ} (C : Competitor α ⊤ T ρ τ)
    (C' : Competitor α ⊤ T' ρ' τ') {q : ℕ → ℝ →ᵇ ℝ} (hq : ∀ i x, 0 ≤ q i x ∧ q i x ≤ 1)
    (hH : ∀ i, 1 ≤ i → holes ⊤ T ρ τ i =ᵐ[volume] fun x => q i x * T i x)
    (hH' : ∀ i, 1 ≤ i → holes ⊤ T' ρ' τ' i =ᵐ[volume] fun x => q i x * T' i x) {t j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ t)
    (hs : (row α t).sw) (ψ : ℝ →ᵇ ℝ) :
    |∫ x, (holes ⊤ T ρ τ j x - holes ⊤ T' ρ' τ' j x) * ψ x| ≤ 2 * j * ‖ψ‖ / (row α t).u := by
  have hi : ∀ i, 1 ≤ i → Integrable (holes ⊤ T ρ τ i) := fun i a => C.int_H a le_top
  have hi' : ∀ i, 1 ≤ i → Integrable (holes ⊤ T' ρ' τ' i) := fun i a => C'.int_H a le_top
  have hl : ∀ {F : ℝ → ℝ}, Integrable F → ∀ c : ℝ, LL fun x => c * F x := fun hF c =>
    (LL.of_one (memLp_one_iff_integrable.2 hF)).smul c
  have h3 := pair_prefix hL hq (D := fun i x => holes ⊤ T ρ τ i x - holes ⊤ T' ρ' τ' i x) (fun i a => (hi i a).sub (hi' i a))
    (fun i a => by
      filter_upwards [hH i a, hH' i a, C.eq i a le_top, C'.eq i a le_top] with x a1 a2 a3 a4
      have e : KPt α ⊤ (fun i x => holes ⊤ T ρ τ i x - holes ⊤ T' ρ' τ' i x) i x =
          KPt α ⊤ (holes ⊤ T ρ τ) i x - KPt α ⊤ (holes ⊤ T' ρ' τ') i x := by
        unfold KPt
        rw [← mul_sub, ← KP_sub_LL hL (fun k b _ => hl (hi k b) _) (fun k b _ => hl (hi' k b) _) a le_top x]
        congr 1
        exact KP_congr (fun k _ _ y => mul_sub _ _ _) a le_top x
      rw [e, a1, a2, a3, a4]
      ring) h1 h2 ψ
  refine h3.trans ?_
  have hu : (0:ℝ) < (row α t).u := by exact_mod_cast u_pos α t (h1.trans h2)
  -- the masses of the two holes in row t+1
  have key : ∀ {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}, Competitor α ⊤ T ρ τ → ∫ x, |holes ⊤ T ρ τ (t+1) x| ≤ 1 / (row α t).u := by
    intro T ρ τ C
    obtain ⟨b1, b2, b3⟩ := C.switch_mass hL (h1.trans h2) hs
    have b4 : ∫ x, |holes ⊤ T ρ τ (t+1) x| = ∫ x, holes ⊤ T ρ τ (t+1) x := integral_congr_ae (by
      filter_upwards [C.H_nonneg (show 1 ≤ t+1 by omega) le_top] with x hx using abs_of_nonneg hx)
    have b5 : 0 ≤ ∫ x, holes ⊤ T ρ τ t x := integral_nonneg_of_ae (C.H_nonneg (h1.trans h2) le_top)
    have b6 : (0:ℝ) ≤ (row α t).v := Nat.cast_nonneg _
    rw [b4, le_div_iff₀ hu]
    nlinarith
  have h4 : ∫ x, |holes ⊤ T ρ τ (t+1) x - holes ⊤ T' ρ' τ' (t+1) x| ≤ 2 / (row α t).u := by
    refine (integral_mono ((hi _ (by omega)).sub (hi' _ (by omega))).abs ((hi _ (by omega)).abs.add (hi' _ (by omega)).abs)
      fun x => abs_sub _ _).trans ?_
    refine (integral_add (hi _ (by omega)).abs (hi' _ (by omega)).abs).le.trans ((add_le_add (key C) (key C')).trans ?_)
    rw [← add_div]; norm_num
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans (le_of_eq ?_)
  ring

end Plane

#print axioms Rows.single_norm
#print axioms Plane.prefix_bound
#print axioms Plane.prefix_sup
#print axioms Plane.pair_prefix
#print axioms Plane.Competitor.holes_rate
end XXZ.AnnalsGibbs.TBA
end
