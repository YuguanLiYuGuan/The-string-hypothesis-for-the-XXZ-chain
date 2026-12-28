import AnnalsGibbs.ClaudeTBACauchyAx

/-!
Lemma 5.2 (10_axisroots.tex) from the limits (3.15) and (5.2).  First the algebra of (eq:finite) and (5.4) for the
sums F_ij = Q_i Q_j Σ_{i≤l<j} Y_l, Y_l = h_l/(Q_l Q_{l+1}).  Then the comparison of exponential orders in
Z_ik (1 + a_L/Z_ij) = 1 + a_L.  The property of Lemma 5.2 follows from the normalized logarithms of the edge
factors h_l, of Q_l and of three fused eigenvalues, so that these limits replace it as the input of (1.6).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Seg

/-! ### Algebra -/

/-- Y_l = h_l/(Q_l Q_{l+1}). -/
def Yr (h Q : ℕ → ℂ) (l : ℕ) : ℂ := h l / (Q l * Q (l+1))

/-- F_ij = Q_i Q_j Σ_{l=i}^{j-1} Y_l. -/
def Fu (h Q : ℕ → ℂ) (i j : ℕ) : ℂ := Q i * Q j * ∑ l ∈ Finset.Ico i j, Yr h Q l

variable {h Q : ℕ → ℂ}

theorem Fu_self (i : ℕ) : Fu h Q i i = 0 := by simp [Fu]

theorem Fu_succ (hQ : ∀ l, Q l ≠ 0) (i : ℕ) : Fu h Q i (i+1) = h i := by
  unfold Fu Yr
  rw [Finset.sum_Ico_succ_top le_rfl, Finset.Ico_self, Finset.sum_empty, zero_add]
  have := hQ i; have := hQ (i+1)
  field_simp

theorem sum_first (f : ℕ → ℂ) {i j : ℕ} (hij : i < j) :
    ∑ l ∈ Finset.Ico i j, f l = f i + ∑ l ∈ Finset.Ico (i+1) j, f l := by
  rw [Finset.sum_eq_sum_Ico_succ_bot hij]

theorem sum_last (f : ℕ → ℂ) {i j : ℕ} (hij : i ≤ j) :
    ∑ l ∈ Finset.Ico i (j+1), f l = (∑ l ∈ Finset.Ico i j, f l) + f j := Finset.sum_Ico_succ_top hij f

theorem h_eq (hQ : ∀ l, Q l ≠ 0) (l : ℕ) : h l = Yr h Q l * (Q l * Q (l+1)) := by
  unfold Yr
  have := hQ l; have := hQ (l+1)
  field_simp

/-- (eq:finite): A_ij B_ij = h_i h_j + C_ij F_{i,j+1}, with A_ij = F_ij, B_ij = F_{i+1,j+1}, C_ij = F_{i+1,j}. -/
theorem finite_identity (hQ : ∀ l, Q l ≠ 0) {i j : ℕ} (hij : i < j) :
    Fu h Q i j * Fu h Q (i+1) (j+1) = h i * h j + Fu h Q (i+1) j * Fu h Q i (j+1) := by
  rw [h_eq (h := h) hQ i, h_eq (h := h) hQ j]
  unfold Fu
  rw [sum_last _ (show i+1 ≤ j from hij), sum_last _ hij.le, sum_first _ hij]
  ring

/-- p_ij = A_ij B_ij/(h_i h_j). -/
def p (h Q : ℕ → ℂ) (i j : ℕ) : ℂ := Fu h Q i j * Fu h Q (i+1) (j+1) / (h i * h j)
/-- Z_ij = A_ij Q_{i+1}/(h_i Q_j). -/
def Zl (h Q : ℕ → ℂ) (i j : ℕ) : ℂ := Fu h Q i j * Q (i+1) / (h i * Q j)
/-- W_ij = B_ij Q_j/(h_j Q_{i+1}). -/
def Wr (h Q : ℕ → ℂ) (i j : ℕ) : ℂ := Fu h Q (i+1) (j+1) * Q j / (h j * Q (i+1))
/-- ξ = C_ik C_kj/(B_ik A_kj). -/
def xi (h Q : ℕ → ℂ) (i k j : ℕ) : ℂ := Fu h Q (i+1) k * Fu h Q (k+1) j / (Fu h Q (i+1) (k+1) * Fu h Q k j)
/-- a_L = C_ik A_ij/(A_kj h_i). -/
def aL (h Q : ℕ → ℂ) (i k j : ℕ) : ℂ := Fu h Q (i+1) k * Fu h Q i j / (Fu h Q k j * h i)
/-- a_R = C_kj B_ij/(B_ik h_j). -/
def aR (h Q : ℕ → ℂ) (i k j : ℕ) : ℂ := Fu h Q (k+1) j * Fu h Q (i+1) (j+1) / (Fu h Q (i+1) (k+1) * h j)

/-- Z_ij W_ij = p_ij. -/
theorem Z_mul_W (hQ : ∀ l, Q l ≠ 0) (i j : ℕ) : Zl h Q i j * Wr h Q i j = p h Q i j := by
  unfold Zl Wr p
  have := hQ (i+1); have := hQ j
  field_simp

/-- The six identities in terms of Y_i, l = Σ_{i<h<k} Y_h, Y_k, r = Σ_{k<h<j} Y_h, Y_j and the six factors Q. -/
theorem children_alg {qi qi' qk qk' qj qj' yi l yk r yj : ℂ} (h1 : qi ≠ 0) (h2 : qi' ≠ 0) (h3 : qk ≠ 0) (h4 : qk' ≠ 0)
    (h5 : qj ≠ 0) (h6 : qj' ≠ 0) (h7 : yi ≠ 0) (h8 : yk ≠ 0) (h9 : yj ≠ 0) (hB : l + yk ≠ 0) (hA : yk + r ≠ 0) :
    yk * (qk * qk') * (qi' * qj * (l + yk + r)) = (qi' * qk' * (l + yk)) * (qk * qj * (yk + r)) *
      (1 - (qi' * qk * l) * (qk' * qj * r) / ((qi' * qk' * (l + yk)) * (qk * qj * (yk + r)))) ∧
    ((qi' * qk * l) * (qi * qj * (yi + l + yk + r)) / ((qk * qj * (yk + r)) * (yi * (qi * qi')))) *
        ((qk' * qj * r) * (qi' * qj' * (l + yk + r + yj)) / ((qi' * qk' * (l + yk)) * (yj * (qj * qj')))) =
      ((qi * qj * (yi + l + yk + r)) * (qi' * qj' * (l + yk + r + yj)) / ((yi * (qi * qi')) * (yj * (qj * qj')))) *
        ((qi' * qk * l) * (qk' * qj * r) / ((qi' * qk' * (l + yk)) * (qk * qj * (yk + r)))) ∧
    1 + (qi' * qk * l) * (qi * qj * (yi + l + yk + r)) / ((qk * qj * (yk + r)) * (yi * (qi * qi'))) =
      ((qi * qk * (yi + l)) * (qi' * qk' * (l + yk)) / ((yi * (qi * qi')) * (yk * (qk * qk')))) *
        (1 - (qi' * qk * l) * (qk' * qj * r) / ((qi' * qk' * (l + yk)) * (qk * qj * (yk + r)))) ∧
    1 + (qk' * qj * r) * (qi' * qj' * (l + yk + r + yj)) / ((qi' * qk' * (l + yk)) * (yj * (qj * qj'))) =
      ((qk * qj * (yk + r)) * (qk' * qj' * (r + yj)) / ((yk * (qk * qk')) * (yj * (qj * qj')))) *
        (1 - (qi' * qk * l) * (qk' * qj * r) / ((qi' * qk' * (l + yk)) * (qk * qj * (yk + r)))) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem Z_alg {qi qi' qk qj yi l yk r : ℂ} (h1 : qi ≠ 0) (h2 : qi' ≠ 0) (h3 : qk ≠ 0) (h5 : qj ≠ 0) (h7 : yi ≠ 0)
    (hA : yk + r ≠ 0) (hA' : yi + l + yk + r ≠ 0) :
    (qi * qk * (yi + l)) * qi' / ((yi * (qi * qi')) * qk) *
      (1 + (qi' * qk * l) * (qi * qj * (yi + l + yk + r)) / ((qk * qj * (yk + r)) * (yi * (qi * qi'))) /
        ((qi * qj * (yi + l + yk + r)) * qi' / ((yi * (qi * qi')) * qj))) =
    1 + (qi' * qk * l) * (qi * qj * (yi + l + yk + r)) / ((qk * qj * (yk + r)) * (yi * (qi * qi'))) := by
  field_simp; ring

theorem W_alg {qi' qk' qj qj' l yk r yj : ℂ} (h2 : qi' ≠ 0) (h4 : qk' ≠ 0) (h5 : qj ≠ 0) (h6 : qj' ≠ 0) (h9 : yj ≠ 0)
    (hB : l + yk ≠ 0) (hB' : l + yk + r + yj ≠ 0) :
    (qk' * qj' * (r + yj)) * qj / ((yj * (qj * qj')) * qk') *
      (1 + (qk' * qj * r) * (qi' * qj' * (l + yk + r + yj)) / ((qi' * qk' * (l + yk)) * (yj * (qj * qj'))) /
        ((qi' * qj' * (l + yk + r + yj)) * qj / ((yj * (qj * qj')) * qi'))) =
    1 + (qk' * qj * r) * (qi' * qj' * (l + yk + r + yj)) / ((qi' * qk' * (l + yk)) * (yj * (qj * qj'))) := by
  field_simp; ring

/-- **(5.4).**  The recursion for the segments (i,k) and (k,j) of (i,j). -/
theorem children (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h l ≠ 0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hB : Fu h Q (i+1) (k+1) ≠ 0) (hA : Fu h Q k j ≠ 0) :
    h k * Fu h Q (i+1) j = Fu h Q (i+1) (k+1) * Fu h Q k j * (1 - xi h Q i k j) ∧
    aL h Q i k j * aR h Q i k j = p h Q i j * xi h Q i k j ∧
    1 + aL h Q i k j = p h Q i k * (1 - xi h Q i k j) ∧
    1 + aR h Q i k j = p h Q k j * (1 - xi h Q i k j) ∧
    (Fu h Q i j ≠ 0 → Zl h Q i k * (1 + aL h Q i k j / Zl h Q i j) = 1 + aL h Q i k j) ∧
    (Fu h Q (i+1) (j+1) ≠ 0 → Wr h Q k j * (1 + aR h Q i k j / Wr h Q i j) = 1 + aR h Q i k j) := by
  have hY : ∀ m, Yr h Q m ≠ 0 := fun m => div_ne_zero (hh m) (mul_ne_zero (hQ m) (hQ (m+1)))
  set l := ∑ m ∈ Finset.Ico (i+1) k, Yr h Q m with hl
  set r := ∑ m ∈ Finset.Ico (k+1) j, Yr h Q m with hr
  have f1 : Fu h Q (i+1) (k+1) = Q (i+1) * Q (k+1) * (l + Yr h Q k) := by unfold Fu; rw [sum_last _ (show i+1 ≤ k from hik)]
  have f2 : Fu h Q k j = Q k * Q j * (Yr h Q k + r) := by unfold Fu; rw [sum_first _ hkj]
  have f3 : Fu h Q (i+1) k = Q (i+1) * Q k * l := rfl
  have f4 : Fu h Q (k+1) j = Q (k+1) * Q j * r := rfl
  have s1 : ∑ m ∈ Finset.Ico (i+1) j, Yr h Q m = l + Yr h Q k + r := by
    rw [← Finset.sum_Ico_consecutive _ (show i+1 ≤ k from hik) hkj.le, sum_first _ hkj, add_assoc]
  have f5 : Fu h Q i j = Q i * Q j * (Yr h Q i + l + Yr h Q k + r) := by
    unfold Fu; rw [sum_first _ (hik.trans hkj), s1]; ring
  have f6 : Fu h Q (i+1) (j+1) = Q (i+1) * Q (j+1) * (l + Yr h Q k + r + Yr h Q j) := by
    unfold Fu; rw [sum_last _ (show i+1 ≤ j from hik.trans hkj), s1]
  have f7 : Fu h Q (i+1) j = Q (i+1) * Q j * (l + Yr h Q k + r) := by unfold Fu; rw [s1]
  have f8 : Fu h Q i k = Q i * Q k * (Yr h Q i + l) := by unfold Fu; rw [sum_first _ hik]
  have f9 : Fu h Q (k+1) (j+1) = Q (k+1) * Q (j+1) * (r + Yr h Q j) := by unfold Fu; rw [sum_last _ (show k+1 ≤ j from hkj)]
  have hB1 : l + Yr h Q k ≠ 0 := fun e => hB (by rw [f1, e, mul_zero])
  have hA1 : Yr h Q k + r ≠ 0 := fun e => hA (by rw [f2, e, mul_zero])
  have e1 := h_eq (h := h) hQ i
  have e2 := h_eq (h := h) hQ k
  have e3 := h_eq (h := h) hQ j
  obtain ⟨g1, g2, g3, g4⟩ := children_alg (hQ i) (hQ (i+1)) (hQ k) (hQ (k+1)) (hQ j) (hQ (j+1)) (hY i) (hY k) (hY j) hB1 hA1
  refine ⟨?_, ?_, ?_, ?_, fun h5 => ?_, fun h6 => ?_⟩
  · unfold xi; rw [f1, f2, f3, f4, f7]; conv_lhs => rw [e2]
    exact g1
  · unfold aL aR p xi; rw [f1, f2, f3, f4, f5, f6]; rw [e1, e3]
    exact g2
  · unfold aL p xi; rw [f1, f2, f3, f4, f5, f8]; rw [e1, e2]
    exact g3
  · unfold aR p xi; rw [f1, f2, f3, f4, f6, f9]; rw [e2, e3]
    exact g4
  · have h5' : Yr h Q i + l + Yr h Q k + r ≠ 0 := fun e => h5 (by rw [f5, e, mul_zero])
    unfold aL Zl; rw [f2, f3, f5, f8]; rw [e1]
    exact Z_alg (hQ i) (hQ (i+1)) (hQ k) (hQ j) (hY i) hA1 h5'
  · have h6' : l + Yr h Q k + r + Yr h Q j ≠ 0 := fun e => h6 (by rw [f6, e, mul_zero])
    unfold aR Wr; rw [f1, f4, f6, f9]; rw [e3]
    exact W_alg (hQ (i+1)) (hQ (k+1)) (hQ j) (hQ (j+1)) (hY j) hB1 h6'

/-! ### Exponential orders -/

/-- [U]_L = (rL)⁻¹ log |U|. -/
def lg (N : ℝ) (U : ℂ) : ℝ := Real.log ‖U‖ / N

variable {N : ℕ → ℝ}

theorem lg_mul {N : ℝ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : lg N (u * v) = lg N u + lg N v := by
  unfold lg; rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv), add_div]

theorem lg_div {N : ℝ} {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0) : lg N (u / v) = lg N u - lg N v := by
  unfold lg; rw [norm_div, Real.log_div (norm_ne_zero_iff.2 hu) (norm_ne_zero_iff.2 hv), sub_div]

/-- A negative exponential order means convergence to zero. -/
theorem tendsto_zero {u : ℕ → ℂ} {c : ℝ} (hN : Tendsto N atTop atTop) (h : Tendsto (fun L => lg (N L) (u L)) atTop (𝓝 c))
    (hc : c < 0) : Tendsto u atTop (𝓝 0) := by
  have h1 : Tendsto (fun L => N L * lg (N L) (u L)) atTop atBot := hN.atTop_mul_neg hc h
  have h2 : Tendsto (fun L => Real.exp (N L * lg (N L) (u L))) atTop (𝓝 0) := Real.tendsto_exp_atBot.comp h1
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [hN.eventually_gt_atTop 0] with L hL
  have e : N L * lg (N L) (u L) = Real.log ‖u L‖ := by unfold lg; field_simp
  rw [e]
  exact Real.le_exp_log _

/-- If u → 0 then [1 + u] → 0. -/
theorem lg_one_add {u : ℕ → ℂ} (hN : Tendsto N atTop atTop) (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun L => lg (N L) (1 + u L)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L => ‖1 + u L‖) atTop (𝓝 1) := by
    have := (tendsto_const_nhds (x := (1:ℂ))).add h |>.norm
    simpa using this
  have h2 : Tendsto (fun L => Real.log ‖1 + u L‖) atTop (𝓝 0) := by
    have := ((Real.continuousAt_log one_ne_zero).tendsto).comp h1
    rwa [Real.log_one] at this
  exact h2.div_atTop hN

theorem one_add_ne {u : ℕ → ℂ} (h : Tendsto u atTop (𝓝 0)) : ∀ᶠ L in atTop, 1 + u L ≠ 0 := by
  have h1 : Tendsto (fun L => 1 + u L) atTop (𝓝 (1:ℂ)) := by simpa using (tendsto_const_nhds (x := (1:ℂ))).add h
  exact h1.eventually_ne one_ne_zero

/-- The comparison in Lemma 5.2.  Let Z'(1 + a/Z) = 1 + a with [a] → -G < 0, [Z] → E and [Z'] → -E'.  Then E' ≠ 0
implies E ≤ -G, with equality if E' < 0. -/
theorem branch {a Z Z' : ℕ → ℂ} {G E E' : ℝ} (hN : Tendsto N atTop atTop) (hG : 0 < G)
    (ha : Tendsto (fun L => lg (N L) (a L)) atTop (𝓝 (-G))) (hZ : Tendsto (fun L => lg (N L) (Z L)) atTop (𝓝 E))
    (hZ' : Tendsto (fun L => lg (N L) (Z' L)) atTop (𝓝 (-E'))) (a0 : ∀ᶠ L in atTop, a L ≠ 0) (Z0 : ∀ᶠ L in atTop, Z L ≠ 0)
    (id : ∀ᶠ L in atTop, Z' L * (1 + a L / Z L) = 1 + a L) :
    (E' ≠ 0 → E ≤ -G) ∧ (E' < 0 → E = -G) := by
  have h1 : Tendsto a atTop (𝓝 0) := tendsto_zero hN ha (neg_neg_of_pos hG)
  have hr : Tendsto (fun L => lg (N L) (a L / Z L)) atTop (𝓝 (-G - E)) := by
    refine (ha.sub hZ).congr' ?_
    filter_upwards [a0, Z0] with L h2 h3
    exact (lg_div h2 h3).symm
  -- E > -G forces E' = 0
  have c1 : -G < E → E' = 0 := by
    intro hE
    have h2 : Tendsto (fun L => a L / Z L) atTop (𝓝 0) := tendsto_zero hN hr (by linarith)
    have h3 : Tendsto (fun L => lg (N L) (Z' L)) atTop (𝓝 (0 - 0)) := by
      refine ((lg_one_add hN h1).sub (lg_one_add hN h2)).congr' ?_
      filter_upwards [id, one_add_ne h1, one_add_ne h2] with L h4 h5 h6
      rw [← lg_div h5 h6, ← h4, mul_div_cancel_right₀ _ h6]
    have := tendsto_nhds_unique hZ' h3
    linarith
  -- E < -G forces E' > 0
  have c2 : E < -G → E' = -G - E := by
    intro hE
    have hi : Tendsto (fun L => lg (N L) (Z L / a L)) atTop (𝓝 (E - -G)) := by
      refine (hZ.sub ha).congr' ?_
      filter_upwards [a0, Z0] with L h2 h3
      exact (lg_div h3 h2).symm
    have h2 : Tendsto (fun L => Z L / a L) atTop (𝓝 0) := tendsto_zero hN hi (by linarith)
    have h3 : Tendsto (fun L => lg (N L) (Z' L)) atTop (𝓝 (0 - ((-G - E) + 0))) := by
      refine ((lg_one_add hN h1).sub (hr.add (lg_one_add hN h2))).congr' ?_
      filter_upwards [id, one_add_ne h1, one_add_ne h2, a0, Z0] with L h4 h5 h6 h7 h8
      have h9 : 1 + a L / Z L = a L / Z L * (1 + Z L / a L) := by field_simp; ring
      have h10 : 1 + a L / Z L ≠ 0 := by rw [h9]; exact mul_ne_zero (div_ne_zero h7 h8) h6
      rw [← lg_mul (div_ne_zero h7 h8) h6, ← h9, ← lg_div h5 h10, ← h4, mul_div_cancel_right₀ _ h10]
    have := tendsto_nhds_unique hZ' h3
    linarith
  refine ⟨fun h => not_lt.1 fun h2 => h (c1 h2), fun h => ?_⟩
  rcases lt_trichotomy E (-G) with h2 | h2 | h2
  · have := c2 h2; linarith
  · exact h2
  · have := c1 h2; linarith

/-! ### Lemma 5.2 -/

/-- The recursion for the left segment needs no condition on B_ik. -/
theorem Z_child (hQ : ∀ l, Q l ≠ 0) (hh : ∀ l, h l ≠ 0) {i k j : ℕ} (hik : i < k) (hkj : k < j)
    (hA : Fu h Q k j ≠ 0) (h5 : Fu h Q i j ≠ 0) : Zl h Q i k * (1 + aL h Q i k j / Zl h Q i j) = 1 + aL h Q i k j := by
  have hY : ∀ m, Yr h Q m ≠ 0 := fun m => div_ne_zero (hh m) (mul_ne_zero (hQ m) (hQ (m+1)))
  set l := ∑ m ∈ Finset.Ico (i+1) k, Yr h Q m with hl
  set r := ∑ m ∈ Finset.Ico (k+1) j, Yr h Q m with hr
  have f2 : Fu h Q k j = Q k * Q j * (Yr h Q k + r) := by unfold Fu; rw [sum_first _ hkj]
  have f3 : Fu h Q (i+1) k = Q (i+1) * Q k * l := rfl
  have s1 : ∑ m ∈ Finset.Ico (i+1) j, Yr h Q m = l + Yr h Q k + r := by
    rw [← Finset.sum_Ico_consecutive _ (show i+1 ≤ k from hik) hkj.le, sum_first _ hkj, add_assoc]
  have f5 : Fu h Q i j = Q i * Q j * (Yr h Q i + l + Yr h Q k + r) := by
    unfold Fu; rw [sum_first _ (hik.trans hkj), s1]; ring
  have f8 : Fu h Q i k = Q i * Q k * (Yr h Q i + l) := by unfold Fu; rw [sum_first _ hik]
  have hA1 : Yr h Q k + r ≠ 0 := fun e => hA (by rw [f2, e, mul_zero])
  have h5' : Yr h Q i + l + Yr h Q k + r ≠ 0 := fun e => h5 (by rw [f5, e, mul_zero])
  have e1 := h_eq (h := h) hQ i
  unfold aL Zl; rw [f2, f3, f5, f8]; rw [e1]
  exact Z_alg (hQ i) (hQ (i+1)) (hQ k) (hQ j) (hY i) hA1 h5'

end XXZ.AnnalsGibbs.TBA.Seg

namespace XXZ.AnnalsGibbs.TBA.Axis.Heights
open Seg
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [LocallyCompactSpace X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant] {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

/-- I_n is odd in y. -/
theorem Momentum.odd {H : ℕ → X → ℝ} {I : ℕ → X → ℝ → ℝ} (hH : ∀ n, BM (H (n+1))) (hI : h.Momentum H I)
    (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x) {n : ℕ} (hn : 1 ≤ n) (x : X) {y : ℝ} (hy : |y| < h.t) : I n x (-y) = -I n x y := by
  rcases Nat.lt_or_ge n 2 with h1 | h1
  · obtain rfl : n = 1 := by omega
    rw [hI.one, hI.one, neg_zero]
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    have hc : ∀ f : X → ℝ, conv μ (h.Ki (-y)) f x = -conv μ (h.Ki y) f x := by
      intro f
      have e : h.Ki (-y) = fun u => -h.Ki y u := funext fun u => hK y u
      rw [e]
      change ∫ u, (-h.Ki y u) * f (x - u) ∂μ = -∫ u, h.Ki y u * f (x - u) ∂μ
      simp only [neg_mul, integral_neg]
    rw [Momentum.eq h hH hI m x (by rwa [abs_neg]), Momentum.eq h hH hI m x hy, hc, hc]
    ring

/-- The limits (3.15) and (5.2) at (x,y) for a segment of n+2 edges at the heights y + (2l-n-1)t, 0 ≤ l ≤ n+1, and
its two subsegments (0,n) and (1,n):
(rL)⁻¹ log|h_l| → 𝓗, (rL)⁻¹ log|Q_l| - κ_L → V at height y + (2l-n-2)t, and
(rL)⁻¹ log|F_ij| → 𝓗_i + I_{j-i}, evaluated at the offset of the midpoint of (i,j). -/
def SegLimits (V : X → ℝ → ℝ) (I : ℕ → X → ℝ → ℝ) (n : ℕ) (x : X) (y : ℝ) : Prop :=
  ∃ (N κ : ℕ → ℝ) (e q : ℕ → ℕ → ℂ), Tendsto N atTop atTop ∧ (∀ L l, e L l ≠ 0) ∧ (∀ L l, q L l ≠ 0) ∧
    (∀ l : ℕ, l ≤ n + 1 → Tendsto (fun L => lg (N L) (e L l)) atTop (𝓝 (h.U x (y + (2*(l:ℝ) - (n+1)) * h.t)))) ∧
    (∀ l : ℕ, 1 ≤ l → l ≤ n + 1 →
      Tendsto (fun L => lg (N L) (q L l) - κ L) atTop (𝓝 (V x (y + (2*(l:ℝ) - (n+2)) * h.t)))) ∧
    ∀ i j : ℕ, (i = 0 ∧ j = n + 1) ∨ (i = 0 ∧ j = n) ∨ (i = 1 ∧ j = n) → (∀ᶠ L in atTop, Fu (e L) (q L) i j ≠ 0) ∧
      Tendsto (fun L => lg (N L) (Fu (e L) (q L) i j)) atTop
        (𝓝 (h.U x (y + (2*(i:ℝ) - (n+1)) * h.t) + I (j - i) x (y + ((i:ℝ) + j - (n+1)) * h.t)))

/-- **Lemma 5.2 from (3.15) and (5.2).** -/
theorem propagate_of_limits {H : ℕ → X → ℝ} {I : ℕ → X → ℝ → ℝ} {V : X → ℝ → ℝ} (hH : ∀ n, BM (H (n+1)))
    (hp : ∀ n x, 0 < H (n+1) x) (hI : h.Momentum H I) (hK : ∀ y x, h.Ki (-y) x = -h.Ki y x)
    (hU : ∀ x u, h.U x (-u) = h.U x u) (hV : ∀ x u, V x (-u) = V x u) {x : X} {y : ℝ} (h0 : 0 < y) (hy : y < h.t)
    (hL : ∀ n, 2 ≤ n → h.SegLimits V I n x y) : h.Propagates V I x y := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨N, κ, e, q, hN, he, hq, le, lq, lF⟩ := hL (m+2) hn
  have hG : 0 < h.G I (m+2) x y := h.G_pos hH hp hI m x h0 hy
  obtain ⟨n1, l1⟩ := lF 0 (m+2+1) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n2, l2⟩ := lF 0 (m+2) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨n3, l3⟩ := lF 1 (m+2) (Or.inr (Or.inr ⟨rfl, rfl⟩))
  have e0 := le 0 (by omega)
  have en := le (m+2) (by omega)
  have q1 := lq 1 le_rfl (by omega)
  have qn := lq (m+2) (by omega) (by omega)
  have qj := lq (m+2+1) (by omega) le_rfl
  have hodd : I (m+2) x (y - h.t) = -I (m+2) x (h.t - y) := by
    rw [← Momentum.odd h hH hI hK (by omega) x (show |h.t - y| < h.t by rw [abs_lt]; constructor <;> linarith)]
    congr 1; ring
  have hc2 : ((m + 2 : ℕ) : ℝ) = (m:ℝ) + 2 := by push_cast; ring
  have hc3 : ((m + 2 + 1 : ℕ) : ℝ) = (m:ℝ) + 3 := by push_cast; ring
  have hc1 : ((m + 2 - 1 : ℕ) : ℝ) = (m:ℝ) + 1 := by rw [show m + 2 - 1 = m + 1 by omega]; push_cast; ring
  refine branch (N := N) (a := fun L => aL (e L) (q L) 0 (m+2) (m+2+1)) (Z := fun L => Zl (e L) (q L) 0 (m+2+1))
    (Z' := fun L => Zl (e L) (q L) 0 (m+2)) (E := h.E V I (m+2) x y) (E' := h.E V I (m+2-1) x (h.t - y)) hN hG ?_ ?_ ?_ ?_ ?_ ?_
  · -- [a_L] → -G_n(y)
    have h4 := ((l3.add l1).sub en).sub e0
    have hv : -h.G I (m+2) x y = h.U x (y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) + I (m+2-1) x (y + (((1:ℕ):ℝ) + ((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) +
        (h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) + I (m+2+1-0) x (y + (((0:ℕ):ℝ) + ((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t)) -
        h.U x (y + (2*((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) - h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) := by
      have a1 : y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = -((((m+2:ℕ):ℝ) - 1) * h.t - y) := by push_cast; ring
      have a2 : y + (((1:ℕ):ℝ) + ((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = y := by push_cast; ring
      have a3 : y + (((0:ℕ):ℝ) + ((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = y := by push_cast; ring
      have a4 : y + (2*((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = (((m+2:ℕ):ℝ) - 1) * h.t + y := by push_cast; ring
      rw [a1, a2, a3, a4, hU, Nat.sub_zero]
      unfold G; ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [n1, n3] with L h1 h3
    unfold aL
    rw [Fu_succ (hq L), lg_div (mul_ne_zero h3 h1) (mul_ne_zero (he L _) (he L _)), lg_mul h3 h1, lg_mul (he L _) (he L _)]
    ring
  · -- [Z_ij] → E_n(y)
    have h4 := ((l1.add q1).sub e0).sub qj
    have hv : h.E V I (m+2) x y = h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) + I (m+2+1-0) x (y + (((0:ℕ):ℝ) + ((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) +
        V x (y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t) - h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) -
        V x (y + (2*((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t) := by
      have a1 : y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t = -(((m+2:ℕ):ℝ) * h.t - y) := by push_cast; ring
      have a3 : y + (((0:ℕ):ℝ) + ((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = y := by push_cast; ring
      have a4 : y + (2*((m+2+1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t = ((m+2:ℕ):ℝ) * h.t + y := by push_cast; ring
      rw [a1, a3, a4, hV, Nat.sub_zero]
      unfold E; ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [n1] with L h1
    unfold Zl
    rw [lg_div (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _)), lg_mul h1 (hq L _), lg_mul (he L _) (hq L _)]
    ring
  · -- [Z_ik] → -E_{n-1}(t-y)
    have h4 := ((l2.add q1).sub e0).sub qn
    have hv : -h.E V I (m+2-1) x (h.t - y) = h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) + I (m+2-0) x (y + (((0:ℕ):ℝ) + ((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) +
        V x (y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t) - h.U x (y + (2*((0:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t) -
        V x (y + (2*((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t) := by
      have a1 : y + (2*((1:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t = -(((m+1:ℕ):ℝ) * h.t + (h.t - y)) := by push_cast; ring
      have a3 : y + (((0:ℕ):ℝ) + ((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+1)) * h.t = y - h.t := by push_cast; ring
      have a4 : y + (2*((m+2:ℕ):ℝ) - (((m+2:ℕ):ℝ)+2)) * h.t = ((m+1:ℕ):ℝ) * h.t - (h.t - y) := by push_cast; ring
      rw [a1, a3, a4, hV, Nat.sub_zero, hodd]
      unfold E
      rw [show m + 2 - 1 = m + 1 by omega, show m + 1 + 1 = m + 2 by omega]
      ring
    rw [hv]
    refine h4.congr' ?_
    filter_upwards [n2] with L h1
    unfold Zl
    rw [lg_div (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _)), lg_mul h1 (hq L _), lg_mul (he L _) (hq L _)]
    ring
  · filter_upwards [n1, n3] with L h1 h3
    unfold aL
    rw [Fu_succ (hq L)]
    exact div_ne_zero (mul_ne_zero h3 h1) (mul_ne_zero (he L _) (he L _))
  · filter_upwards [n1] with L h1
    exact div_ne_zero (mul_ne_zero h1 (hq L _)) (mul_ne_zero (he L _) (hq L _))
  · filter_upwards [n1] with L h1
    exact Z_child (hq L) (he L) (by omega) (by omega) (by rw [Fu_succ (hq L)]; exact he L _) h1

#print axioms Seg.finite_identity
#print axioms Seg.children
#print axioms Seg.branch
#print axioms propagate_of_limits

end XXZ.AnnalsGibbs.TBA.Axis.Heights
