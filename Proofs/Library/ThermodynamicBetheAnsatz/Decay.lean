import AnnalsGibbs.ClaudeTBAPlaneTable

/-!
Decay of the influence of the last row in the elimination, in the space of bounded continuous
functions.  Write G_j for the contribution of an input in the last row t to row j.  Always
‖G_j‖ ≤ ‖G_{j+1}‖, and ‖G_j‖ ≤ ‖G_{j+2}‖/2 if the triples are interchanged at row j.  For
irrational α there are infinitely many interchanges, so that the influence of row t on a fixed
row tends to zero.  No bound on the lengths of the runs is needed.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA

/-! ### The order unit of C_b -/

theorem abs_le_norm_smul (f : ℝ →ᵇ ℝ) : |f| ≤ ‖f‖ • (1 : ℝ →ᵇ ℝ) := fun x => by
  change |f x| ≤ ‖f‖ * 1
  rw [mul_one]; exact f.norm_coe_le_norm x

theorem norm_le_of_le_smul {f : ℝ →ᵇ ℝ} {c : ℝ} (hc : 0 ≤ c) (h : |f| ≤ c • (1 : ℝ →ᵇ ℝ)) :
    ‖f‖ ≤ c := (BoundedContinuousFunction.norm_le hc).2 fun x => by
  have h1 : |f x| ≤ c * 1 := h x
  rwa [mul_one] at h1

namespace Rows
section General
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] [CompleteSpace E] {J : ℕ} (R : Rows E J)

/-- Without an input in row j the contribution does not grow. -/
theorem G_le_succ {g : ℕ → E} {k j : ℕ} (hj : 1 ≤ j) (h : j + (k+1) = J) (hg : g j = 0) :
    ‖R.G g (k+1) j‖ ≤ ‖R.G g k (j+1)‖ := by
  have h1 := (R.invariants (k+1) j hj h).2.1
  have h2 : ‖(if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1)))‖ ≤
      1 / 2 * ‖R.G g k (j+1)‖ := by
    have h3 : ‖R.s (j+1) (R.G g k (j+1))‖ ≤ 1 / 2 * ‖R.G g k (j+1)‖ :=
      ((R.s (j+1)).le_opNorm _).trans (mul_le_mul_of_nonneg_right (R.s_norm _) (norm_nonneg _))
    split_ifs
    · rw [norm_neg]; exact h3
    · exact h3
  change ‖geo _ (g j + R.q j _)‖ ≤ _
  rw [hg, zero_add]
  refine (geo_apply_norm h1 _).trans ?_
  have h4 := ((R.q j).le_opNorm (if R.sw j then - R.s (j+1) (R.G g k (j+1)) else
    R.s (j+1) (R.G g k (j+1)))).trans
      (mul_le_mul (R.q_norm hj (by omega)) h2 (norm_nonneg _) zero_le_one)
  linarith

/-- The contribution of the input in row j itself. -/
theorem G_last {g : ℕ → E} (hJ : 1 ≤ J) : ‖R.G g 0 J‖ ≤ 2 * ‖g J‖ :=
  geo_apply_norm (R.invariants 0 J hJ (by omega)).2.1 _

theorem G_le_add {g : ℕ → E} {k : ℕ} : ∀ i j, 1 ≤ j → j + (k+i) = J →
    (∀ l, j ≤ l → l < j + i → g l = 0) → ‖R.G g (k+i) j‖ ≤ ‖R.G g k (j+i)‖ := by
  intro i
  induction i with
  | zero => intro j _ _ _; exact le_rfl
  | succ i ih =>
    intro j hj h hg
    refine (R.G_le_succ hj h (hg j le_rfl (by omega))).trans ?_
    have := ih (j+1) (by omega) (by omega) fun l h1 h2 => hg l (by omega) (by omega)
    rwa [show j + 1 + i = j + (i+1) by ring] at this

end General

/-! ### The gain at an interchange -/

variable {J : ℕ} (R : Rows (ℝ →ᵇ ℝ) J)

/-- The convolutions have masses 1/2 and 1. -/
structure Unit : Prop where
  s_one : ∀ j, 1 ≤ j → j ≤ J → R.s j 1 = (1/2 : ℝ) • 1
  V_one : ∀ j, 1 ≤ j → j ≤ J → R.V j 1 ≤ 1

/-- geo(q P) q. -/
def A (k j : ℕ) : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) := geo (R.q j * R.P k j) * R.q j

theorem A_pos {k j : ℕ} (hj : 1 ≤ j) (h : j + k = J) : Pos (R.A k j) :=
  (geo_pos ((R.q_pos j).mul (R.invariants k j hj h).1) (R.norm_qP hj h)).mul (R.q_pos j)

theorem abs_G_le {g : ℕ → ℝ →ᵇ ℝ} {k j : ℕ} (hj : 1 ≤ j) (h : j + (k+1) = J) (hg : g j = 0)
    {f : ℝ →ᵇ ℝ} (hf : |R.G g k (j+1)| ≤ f) :
    |R.G g (k+1) j| ≤ R.A (k+1) j (R.s (j+1) f) := by
  have hA := R.A_pos hj h
  have hs := R.s_pos (j+1)
  have e : |R.G g (k+1) j| = |R.A (k+1) j (R.s (j+1) (R.G g k (j+1)))| := by
    have e1 : R.G g (k+1) j = R.A (k+1) j
        (if R.sw j then - R.s (j+1) (R.G g k (j+1)) else R.s (j+1) (R.G g k (j+1))) := by
      change geo _ (g j + R.q j _) = _
      rw [hg, zero_add]; rfl
    rw [e1]
    split_ifs
    · rw [map_neg, abs_neg]
    · rfl
  rw [e]
  refine (hA.abs_apply_le _).trans (hA.mono ?_)
  exact (hs.abs_apply_le _).trans (hs.mono hf)

/-- An interchange halves the contribution from two rows further. -/
theorem G_halve (hU : R.Unit) {g : ℕ → ℝ →ᵇ ℝ} {k j : ℕ} (hj : 1 ≤ j) (h : j + (k+2) = J)
    (hsw : R.sw j) (h0 : g j = 0) (h1 : g (j+1) = 0) :
    ‖R.G g (k+2) j‖ ≤ 1 / 2 * ‖R.G g k (j+1+1)‖ := by
  set c := ‖R.G g k (j+1+1)‖ with hc
  have hc0 : 0 ≤ c := norm_nonneg _
  -- the contribution to row j+1
  have hI := R.invariants (k+1) (j+1) (by omega) (by omega)
  have e1 : |R.G g (k+1) (j+1)| ≤ c • R.W (k+1) (j+1) 1 := by
    have h2 := R.abs_G_le (by omega : 1 ≤ j+1) (by omega : j+1+(k+1) = J) h1
      (abs_le_norm_smul (R.G g k (j+1+1)))
    rw [map_smul, map_smul, hU.s_one (j+1+1) (by omega) (by omega),
      ← hU.s_one (j+1) (by omega) (by omega)] at h2
    exact h2
  -- the contribution to row j
  have e2 := R.abs_G_le (k := k+1) hj h h0 e1
  rw [map_smul, map_smul] at e2
  set u := R.s (j+1) (R.W (k+1) (j+1) 1) with hu
  have hone : (0 : ℝ →ᵇ ℝ) ≤ 1 := fun _ => zero_le_one
  have hW1 : R.W (k+1) (j+1) 1 ≤ 1 :=
    (Pos.apply_le hI.2.2.2.1 hone).trans (hU.V_one (j+1) (by omega) (by omega))
  have hu1 : u ≤ (1/2 : ℝ) • 1 := by
    rw [← hU.s_one (j+1) (by omega) (by omega)]; exact (R.s_pos (j+1)).mono hW1
  have hI' := R.invariants (k+2) j hj h
  have hP1 : R.P (k+2) j 1 ≤ (1/2 : ℝ) • 1 - u := by
    have e3 : R.P (k+2) j = R.D j - R.s (j+1) * R.W (k+1) (j+1) := by
      rw [P_succ, ite_eq_left hsw]
    rw [e3]
    change R.D j 1 - u ≤ _
    refine sub_le_sub_right ?_ u
    rw [← hU.s_one (j+1) (by omega) (by omega)]
    exact (R.s_pos (j+1)).mono (hU.V_one (j+1) (by omega) (by omega))
  -- the constant 1/2 is a supersolution
  have key : R.A (k+2) j u ≤ (1/2 : ℝ) • 1 := by
    have hlt := R.norm_qP hj h
    have hg := geo_pos ((R.q_pos j).mul hI'.1) hlt
    have h3 : R.q j u ≤ (1 - R.q j * R.P (k+2) j) ((1/2 : ℝ) • 1) := by
      have h4 : u + (1/2 : ℝ) • R.P (k+2) j 1 ≤ (1/2 : ℝ) • 1 := by
        intro x
        have a1 := hu1 x
        have a2 := hP1 x
        change u x ≤ 1/2 * 1 at a1
        change R.P (k+2) j 1 x ≤ 1/2 * 1 - u x at a2
        change u x + 1/2 * R.P (k+2) j 1 x ≤ 1/2 * 1
        linarith
      have h5 : R.q j (u + (1/2 : ℝ) • R.P (k+2) j 1) ≤ (1/2 : ℝ) • 1 := by
        refine ((R.q_pos j).mono h4).trans ?_
        have h6 := R.q_le j hj (by omega) ((1/2 : ℝ) • 1) (by
          intro x; change (0:ℝ) ≤ 1/2 * 1; norm_num)
        change 0 ≤ (1/2 : ℝ) • (1 : ℝ →ᵇ ℝ) - R.q j ((1/2 : ℝ) • 1) at h6
        exact sub_nonneg.1 h6
      rw [map_add] at h5
      change R.q j u ≤ (1/2 : ℝ) • 1 - R.q j (R.P (k+2) j ((1/2 : ℝ) • 1))
      rw [map_smul (R.P (k+2) j)]
      exact le_sub_iff_add_le.2 h5
    have h7 := hg.mono h3
    have h8 : geo (R.q j * R.P (k+2) j) ((1 - R.q j * R.P (k+2) j) ((1/2 : ℝ) • 1)) =
        (1/2 : ℝ) • 1 := congrArg (fun B : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) => B ((1/2 : ℝ) • 1)) (geo_mul hlt)
    rw [h8] at h7
    exact h7
  refine norm_le_of_le_smul (by positivity) (e2.trans ?_)
  intro x
  have h9 := key x
  change R.A (k+2) j u x ≤ 1/2 * 1 at h9
  change c * R.A (k+2) j u x ≤ 1/2 * c * 1
  nlinarith

end Rows

namespace Plane
variable {α : ℝ}

theorem cvB_one {ν : Measure ℝ} [IsFiniteMeasure ν] : cvB ν 1 = (ν.real univ) • 1 := by
  refine BoundedContinuousFunction.ext fun x => ?_
  have := cvB_const ν 1 x
  exact this

theorem table_unit {t : ℕ} (h : Adm α t) {q : ℕ → ℝ →ᵇ ℝ} (hq : (tableSys h).Fill q) :
    ((tableSys h).rows repB hq).Unit where
  s_one j h1 h2 := by
    change cvB (sM (row α j).c) 1 = _
    rw [cvB_one, sM_real (h.inv j h2).c_pos]
  V_one j h1 h2 := by
    change cvB (kM (row α j).d (row α j).A) 1 ≤ 1
    rw [cvB_one]
    intro x
    change (kM _ _).real univ * 1 ≤ 1
    rw [mul_one]; exact kM_mass _ _

/-- All differences are positive: the table is infinite. -/
def Inf (α : ℝ) : Prop := ∀ j, 1 ≤ j → 0 < (row α j).d

theorem Inf.adm (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) {t : ℕ} (ht : 1 ≤ t) : Adm α t :=
  ⟨h0, h, ht, fun j hj _ => hi j hj⟩

/-- In an infinite table the triples are interchanged infinitely often. -/
theorem Inf.exists_sw (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) (j : ℕ) : ∃ i, j ≤ i ∧ (row α i).sw := by
  by_contra hne
  push Not at hne
  -- otherwise c is constant and A decreases by c in each step
  have hstep : ∀ k, (row α (j+k)).c = (row α j).c ∧
      (row α (j+k)).A = (row α j).A - k * (row α j).c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hd : 0 < (row α (j+k)).d := by
        rcases Nat.eq_zero_or_pos (j+k) with h2 | h2
        · rw [h2]; exact row_zero_d h
        · exact hi _ h2
      have hs : ¬ (row α (j+k)).d < (row α (j+k)).c := fun h3 => hne (j+k) (by omega) ⟨hd, h3⟩
      rw [show j + (k+1) = j + k + 1 by ring, row_succ h, Step.next_not _ hs]
      refine ⟨ih.1, ?_⟩
      change (row α (j+k)).A - (row α (j+k)).c = _
      rw [ih.1, ih.2]; push_cast; ring
  have hc := ((hi.adm h0 h (show 1 ≤ j+1 by omega)).inv j (by omega)).c_pos
  obtain ⟨k, hk⟩ := exists_nat_gt ((row α j).A / (row α j).c)
  rw [div_lt_iff₀ hc] at hk
  have hI := (hi.adm h0 h (show 1 ≤ j+k+1 by omega)).inv (j+k) (by omega)
  have h1 := hI.c_pos.trans_le hI.c_le
  rw [(hstep k).2] at h1
  linarith

/-- The contribution of an input in the last row t to a fixed row tends to zero as t → ∞. -/
theorem Inf.decay (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) : ∀ m j, 1 ≤ j → ∃ t₀, j ≤ t₀ ∧
    ∀ t, t₀ ≤ t → ∀ (h : Adm α t) (q : ℕ → ℝ →ᵇ ℝ) (hq : (tableSys h).Fill q) (g : ℕ → ℝ →ᵇ ℝ),
      (∀ i, i < t → g i = 0) → ∀ k, j + k = t →
        ‖((tableSys h).rows repB hq).G g k j‖ ≤ (1/2) ^ m * (2 * ‖g t‖) := by
  intro m
  induction m with
  | zero =>
    intro j hj
    refine ⟨j, le_rfl, fun t ht h q hq g hg k hk => ?_⟩
    have h3 := ((tableSys h).rows repB hq).G_le_add (g := g) (k := 0) k j hj (by omega)
      fun l _ h5 => hg l (by omega)
    rw [zero_add, hk] at h3
    rw [pow_zero, one_mul]
    exact h3.trans (((tableSys h).rows repB hq).G_last h.one_le)
  | succ m ih =>
    intro j hj
    obtain ⟨i, hij, hsw⟩ := hi.exists_sw h0 h2 j
    obtain ⟨t₀, h3, h4⟩ := ih (i+1+1) (by omega)
    refine ⟨t₀, by omega, fun t ht h q hq g hg k hk => ?_⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 + (i - j) := ⟨k - 2 - (i-j), by omega⟩
    have h5 := ((tableSys h).rows repB hq).G_le_add (g := g) (k := k'+2) (i-j) j hj hk
      fun l _ h5 => hg l (by omega)
    rw [show j + (i - j) = i by omega] at h5
    have h6 := ((tableSys h).rows repB hq).G_halve (table_unit h hq) (g := g) (k := k') (j := i)
      (by omega) (by omega) hsw (hg i (by omega)) (hg (i+1) (by omega))
    have h7 := h4 t ht h q hq g hg k' (by omega)
    refine h5.trans (h6.trans ?_)
    rw [pow_succ]
    calc _ ≤ 1 / 2 * ((1/2)^m * (2 * ‖g t‖)) := by gcongr
      _ = _ := by ring

/-- A solution of the linear equation in the rows 1, …, t with inputs of size a and an
additional input of size B in row t.  For fixed j the influence of B is as small as desired if
t is large. -/
theorem Inf.compare (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) {ε : ℝ}
    (hε : 0 < ε) : ∃ t₀, j ≤ t₀ ∧ ∀ t, t₀ ≤ t → ∀ (h : Adm α t) (q : ℕ → ℝ →ᵇ ℝ),
      (tableSys h).Fill q → ∀ (X g : ℕ → ℝ →ᵇ ℝ) (e : ℝ →ᵇ ℝ) (a B : ℝ), 0 ≤ a → 0 ≤ B →
      X 0 = 0 → (∀ i, 1 ≤ i → i ≤ t → X i = (g i + if i = t then e else 0) +
        repB.mu (q i) ((tableSys h).K repB X i)) → (∀ i, 1 ≤ i → i ≤ t → ‖g i‖ ≤ a) → ‖e‖ ≤ B →
      ∀ i, i ≤ j → ‖X i‖ ≤ j * (2 * t * a) + ε * B := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (j:ℝ) * ((1/2)^m * 2) ≤ ε := by
    have h1 : Tendsto (fun m : ℕ => (j:ℝ) * ((1/2:ℝ)^m * 2)) atTop (𝓝 (j * (0 * 2))) :=
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const 2).const_mul _
    rw [zero_mul, mul_zero] at h1
    exact ((h1.eventually (Iio_mem_nhds hε)).exists).imp fun m hm => hm.le
  obtain ⟨t₀, h3, h4⟩ := hi.decay h0 h2 m j hj
  refine ⟨t₀, h3, fun t ht h q hq X g e a B ha hB hX0 hX hg he => ?_⟩
  -- the two parts of the solution
  obtain ⟨Y, hY0, hY⟩ := (tableSys h).lin_exists repB hq g
  have hYn := (tableSys h).lin_norm repB hq hY0 hY hg ha
  set Z : ℕ → ℝ →ᵇ ℝ := fun i => X i - Y i with hZ
  have hZ0 : Z 0 = 0 := by rw [hZ]; simp [hX0, hY0]
  have hZe : ∀ i, 1 ≤ i → i ≤ t → Z i = (if i = t then e else 0) +
      repB.mu (q i) ((tableSys h).K repB Z i) := by
    intro i h5 h6
    have e1 : (tableSys h).K repB Z i = (tableSys h).K repB X i - (tableSys h).K repB Y i :=
      (tableSys h).K_sub repB X Y i
    rw [e1, map_sub]
    change X i - Y i = _
    nth_rewrite 1 [hX i h5 h6, hY i h5 h6]
    abel
  -- the influence of the last row
  let R := (tableSys h).rows repB hq
  let g' : ℕ → ℝ →ᵇ ℝ := fun i => (tableSys h).sg i • if i = t then e else 0
  let H : ℕ → ℝ →ᵇ ℝ := fun i => (tableSys h).sg i • Z i
  have hg' : ∀ i, i < t → g' i = 0 := fun i hi => by
    change (tableSys h).sg i • (if i = t then e else 0) = 0
    rw [ite_eq_right hi.ne, smul_zero]
  have hgt : ‖g' t‖ ≤ B := by
    change ‖(tableSys h).sg t • (if t = t then e else 0)‖ ≤ B
    rw [ite_eq_left rfl, norm_smul, Real.norm_eq_abs, (tableSys h).sg_abs, one_mul]; exact he
  have hH : ∀ i, 1 ≤ i → i ≤ t → H i = g' i + R.q i (R.cpl H i) := fun i h5 h6 =>
    ((tableSys h).lin_iff repB hq (fun i => if i = t then e else 0) Z h5 h6).1 (hZe i h5 h6)
  have hGj : ‖R.G g' (t-j) j‖ ≤ (1/2)^m * (2 * B) :=
    (h4 t ht h q hq g' hg' (t-j) (by omega)).trans (by gcongr)
  have hGi : ∀ i, 1 ≤ i → i ≤ j → ‖R.G g' (t-i) i‖ ≤ (1/2)^m * (2 * B) := by
    intro i h5 h6
    have h7 := R.G_le_add (g := g') (k := t-j) (j-i) i h5 (by omega) fun l _ h8 => hg' l (by omega)
    rw [show t - j + (j - i) = t - i by omega, show i + (j - i) = j by omega] at h7
    exact h7.trans hGj
  have hHn : ∀ i, i ≤ j → ‖H i‖ ≤ i * ((1/2)^m * (2 * B)) := by
    intro i
    induction i with
    | zero => intro _; change ‖(tableSys h).sg 0 • Z 0‖ ≤ _; rw [hZ0]; simp
    | succ i ih =>
      intro h5
      have h6 := R.reduce (g := g') (H := H) (t-(i+1)) (i+1) (by omega) (by omega)
        fun l h7 h8 => hH l (by omega) h8
      rw [Nat.add_sub_cancel] at h6
      rw [h6]
      refine (norm_add_le _ _).trans ?_
      have h7 : ‖R.W (t-(i+1)) (i+1) (H i)‖ ≤ ‖H i‖ := by
        refine ((R.W _ _).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
        exact R.W_norm (by omega) (by omega)
      have h8 := hGi (i+1) (by omega) h5
      have h9 := ih (by omega)
      push_cast
      linarith
  intro i hij
  have h5 : ‖Z i‖ ≤ ε * B := by
    have h6 := hHn i hij
    change ‖(tableSys h).sg i • Z i‖ ≤ _ at h6
    rw [norm_smul, Real.norm_eq_abs, (tableSys h).sg_abs, one_mul] at h6
    refine h6.trans ?_
    have h7 : (i:ℝ) ≤ j := by exact_mod_cast hij
    calc (i:ℝ) * ((1/2)^m * (2 * B)) ≤ j * ((1/2)^m * (2 * B)) := by gcongr
      _ = (j * ((1/2)^m * 2)) * B := by ring
      _ ≤ ε * B := by gcongr
  have h6 : ‖Y i‖ ≤ j * (2 * t * a) := by
    refine (hYn i (by omega)).trans ?_
    have h7 : (i:ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  have h7 : X i = Y i + Z i := by change X i = Y i + (X i - Y i); abel
  rw [h7]
  exact (norm_add_le _ _).trans (add_le_add h6 h5)

#print axioms Inf.compare
end Plane
end XXZ.AnnalsGibbs.TBA
end
