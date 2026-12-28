import AnnalsGibbs.ClaudeTBASegm

/-!
Exponential orders at a strict triple i < k < j of (5.4) (09_segments.tex, Section 5.1).  Put A_ij = F_ij,
B_ij = F_{i+1,j+1}, C_ij = F_{i+1,j} and [U] = lim (1/N) log|U|.  The hypotheses are the exponents of the edges h_i, h_k, h_j
and [A] = H_left + I, [B] = H_right - I for the segments (i,j), (i,k), (k,j), so that [p] = 0 for the three segments.
Each of C_ik, C_kj vanishes for large L (length one) or has an exponent.  Then
* [a_L] ≤ 0 and [a_R] ≤ 0, whenever C_ik resp. C_kj does not vanish (`Tri.left_nonpos`, `Tri.right_nonpos`),
* if both are negative, C_ij ≠ 0 for large L and [C_ij] = [B_ik] + [A_kj] - H_k (`Tri.lim_C`),
* [Z_ij] ≥ 0 implies [Z_ik] = 0 and [Z_ij] ≤ 0 implies [Z_kj] = 0 (`Tri.left_E`, `Tri.right_E`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Seg

/-! ### Exponents -/

/-- U_L ≠ 0 for large L and [U]_L → c. -/
def Lm (N : ℕ → ℝ) (U : ℕ → ℂ) (c : ℝ) : Prop :=
  (∀ᶠ L in atTop, U L ≠ 0) ∧ Tendsto (fun L => lg (N L) (U L)) atTop (𝓝 c)

section Lm
variable {N : ℕ → ℝ} {u v : ℕ → ℂ} {a b c : ℝ}

theorem Lm.congr (hu : Lm N u a) (h : ∀ᶠ L in atTop, u L = v L) : Lm N v a := by
  refine ⟨?_, hu.2.congr' ?_⟩
  · filter_upwards [hu.1, h] with L h1 h2
    rwa [← h2]
  · filter_upwards [h] with L h2
    rw [h2]

theorem Lm.mul (hu : Lm N u a) (hv : Lm N v b) : Lm N (fun L => u L * v L) (a + b) := by
  refine ⟨?_, (hu.2.add hv.2).congr' ?_⟩
  · filter_upwards [hu.1, hv.1] with L h1 h2 using mul_ne_zero h1 h2
  · filter_upwards [hu.1, hv.1] with L h1 h2 using (lg_mul h1 h2).symm

theorem Lm.div (hu : Lm N u a) (hv : Lm N v b) : Lm N (fun L => u L / v L) (a - b) := by
  refine ⟨?_, (hu.2.sub hv.2).congr' ?_⟩
  · filter_upwards [hu.1, hv.1] with L h1 h2 using div_ne_zero h1 h2
  · filter_upwards [hu.1, hv.1] with L h1 h2 using (lg_div h1 h2).symm

theorem Lm.neg (hu : Lm N u a) : Lm N (fun L => -u L) a :=
  ⟨hu.1.mono fun _ h => neg_ne_zero.2 h, hu.2.congr fun L => by unfold lg; rw [norm_neg]⟩

theorem Lm.uniq (hu : Lm N u a) (hv : Lm N u b) : a = b := tendsto_nhds_unique hu.2 hv.2

theorem lm_one : Lm N (fun _ => 1) 0 :=
  ⟨Eventually.of_forall fun _ => one_ne_zero, by simp only [lg, norm_one, Real.log_one, zero_div]; exact tendsto_const_nhds⟩

theorem lm_one_add (hN : Tendsto N atTop atTop) (h : Tendsto u atTop (𝓝 0)) : Lm N (fun L => 1 + u L) 0 :=
  ⟨one_add_ne h, lg_one_add hN h⟩

/-- If [u] > 0 then [1 + u] = [u]. -/
theorem Lm.one_add (hN : Tendsto N atTop atTop) (hu : Lm N u a) (ha : 0 < a) : Lm N (fun L => 1 + u L) a := by
  have h1 : Lm N (fun L => 1 / u L) (0 - a) := lm_one.div hu
  have h2 := hu.mul (lm_one_add hN (tendsto_zero hN h1.2 (by linarith)))
  rw [add_zero] at h2
  refine h2.congr ?_
  filter_upwards [hu.1] with L h3
  rw [mul_add, mul_one, mul_one_div_cancel h3, add_comm]

/-- If [1 + u] > 0 then [u] = [1 + u]. -/
theorem Lm.of_one_add (hN : Tendsto N atTop atTop) (hu : Lm N u a) (h : Lm N (fun L => 1 + u L) b) (hb : 0 < b) : a = b :=
  hu.uniq ((h.neg.one_add hN hb).neg.congr (Eventually.of_forall fun L => by ring))

/-- Let 1 + a = p(1-ξ), 1 + a' = p'(1-ξ) and a a' = p''ξ with [p] = [p'] = [p''] = 0.  Then [a] ≤ 0.  Otherwise
[1-ξ] = [1+a] = [a] > 0 and [a'] = [1+a'] = [1-ξ], so [ξ] = 2[a] would differ from [1-ξ].  The case ξ = 0 is simpler. -/
theorem order_nonpos {z z' p p' p'' ξ : ℕ → ℂ} {y y' : ℝ} (hN : Tendsto N atTop atTop) (hz : Lm N z y)
    (hz' : (∀ᶠ L in atTop, ξ L = 0) ∨ Lm N z' y') (hp : Lm N p 0) (hp' : Lm N p' 0) (hp'' : Lm N p'' 0)
    (h1 : ∀ᶠ L in atTop, 1 + z L = p L * (1 - ξ L)) (h2 : ∀ᶠ L in atTop, 1 + z' L = p' L * (1 - ξ L))
    (h3 : ∀ᶠ L in atTop, z L * z' L = p'' L * ξ L) : y ≤ 0 := by
  by_contra hy
  rw [not_le] at hy
  have h5 : Lm N (fun L => 1 - ξ L) y := by
    have h4 := (hz.one_add hN hy).div hp
    rw [sub_zero] at h4
    refine h4.congr ?_
    filter_upwards [h1, hp.1] with L h6 h7
    rw [h6, mul_div_cancel_left₀ _ h7]
  rcases hz' with h0 | hz'
  · have h6 : (0:ℝ) = y := lm_one.uniq (h5.congr (by filter_upwards [h0] with L h7; rw [h7, sub_zero]))
    linarith
  · have h6 : y' = y := by
      refine hz'.of_one_add hN ?_ hy
      have h7 := hp'.mul h5
      rw [zero_add] at h7
      exact h7.congr (by filter_upwards [h2] with L h8 using h8.symm)
    have h7 : Lm N (fun L => -ξ L) (y + y') := by
      have h8 := ((hz.mul hz').div hp'').neg
      rw [sub_zero] at h8
      refine h8.congr ?_
      filter_upwards [h3, hp''.1] with L h9 h10
      rw [h9, mul_div_cancel_left₀ _ h10]
    have h8 := h7.of_one_add hN (h5.congr (Eventually.of_forall fun L => by ring)) hy
    linarith

/-- a vanishes for large L or [a] < 0. -/
def Sma (N : ℕ → ℝ) (a : ℕ → ℂ) (y : ℝ) : Prop := (∀ᶠ L in atTop, a L = 0) ∨ (Lm N a y ∧ y < 0)

theorem Sma.zero (hN : Tendsto N atTop atTop) (h : Sma N u a) : Tendsto u atTop (𝓝 0) := by
  rcases h with h | h
  · exact tendsto_const_nhds.congr' (by filter_upwards [h] with L h1 using h1.symm)
  · exact tendsto_zero hN h.1.2 h.2

/-- Let Z'(1 + a/Z) = 1 + a with a = 0 or [a] < 0.  If [Z] ≥ 0 then [Z'] = 0. -/
theorem child_zero {z Z Z' : ℕ → ℂ} {y E E' : ℝ} (hN : Tendsto N atTop atTop) (hz : Sma N z y) (hZ : Lm N Z E)
    (hZ' : Lm N Z' E') (id : ∀ᶠ L in atTop, Z' L * (1 + z L / Z L) = 1 + z L) (hE : 0 ≤ E) : E' = 0 := by
  have h1 : Sma N (fun L => z L / Z L) (y - E) := by
    rcases hz with h | h
    · exact Or.inl (by filter_upwards [h] with L h2; rw [h2, zero_div])
    · exact Or.inr ⟨h.1.div hZ, by linarith [h.2]⟩
  have h2 := lm_one_add hN (h1.zero hN)
  have h3 := (lm_one_add hN (hz.zero hN)).div h2
  rw [sub_zero] at h3
  refine hZ'.uniq (h3.congr ?_)
  filter_upwards [id, h2.1] with L h4 h5
  rw [← h4, mul_div_cancel_right₀ _ h5]

/-- The exponent of F q/(g q') when the exponents of q and q' exist after subtraction of κ_L. -/
theorem lm_ratio {F g q q' : ℕ → ℂ} {κ : ℕ → ℝ} {H J v v' : ℝ} (hF : Lm N F (H + J)) (hg : Lm N g H) (h1 : ∀ L, q L ≠ 0)
    (h2 : ∀ L, q' L ≠ 0) (l1 : Tendsto (fun L => lg (N L) (q L) - κ L) atTop (𝓝 v))
    (l2 : Tendsto (fun L => lg (N L) (q' L) - κ L) atTop (𝓝 v')) :
    Lm N (fun L => F L * q L / (g L * q' L)) (J - (v' - v)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [hF.1, hg.1] with L h3 h4 using div_ne_zero (mul_ne_zero h3 (h1 L)) (mul_ne_zero h4 (h2 L))
  · have h3 := ((hF.2.add l1).sub hg.2).sub l2
    rw [show H + J + v - H - v' = J - (v' - v) by ring] at h3
    refine h3.congr' ?_
    filter_upwards [hF.1, hg.1] with L h4 h5
    rw [lg_div (mul_ne_zero h4 (h1 L)) (mul_ne_zero h5 (h2 L)), lg_mul h4 (h1 L), lg_mul h5 (h2 L)]
    ring

end Lm

/-! ### The strict triple -/

/-- The limits at i < k < j: Hi, Hk, Hj are the exponents of the three edges and I, I1, I2 the values of the functions I
at the segments (i,j), (i,k), (k,j). -/
structure Tri (N : ℕ → ℝ) (h Q : ℕ → ℕ → ℂ) (i k j : ℕ) (Hi Hk Hj I I1 I2 : ℝ) : Prop where
  hN : Tendsto N atTop atTop
  hh : ∀ L l, h L l ≠ 0
  hQ : ∀ L l, Q L l ≠ 0
  ik : i < k
  kj : k < j
  ei : Tendsto (fun L => lg (N L) (h L i)) atTop (𝓝 Hi)
  ek : Tendsto (fun L => lg (N L) (h L k)) atTop (𝓝 Hk)
  ej : Tendsto (fun L => lg (N L) (h L j)) atTop (𝓝 Hj)
  A : Lm N (fun L => Fu (h L) (Q L) i j) (Hi + I)
  B : Lm N (fun L => Fu (h L) (Q L) (i+1) (j+1)) (Hj - I)
  A1 : Lm N (fun L => Fu (h L) (Q L) i k) (Hi + I1)
  B1 : Lm N (fun L => Fu (h L) (Q L) (i+1) (k+1)) (Hk - I1)
  A2 : Lm N (fun L => Fu (h L) (Q L) k j) (Hk + I2)
  B2 : Lm N (fun L => Fu (h L) (Q L) (k+1) (j+1)) (Hj - I2)

namespace Tri
variable {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {i k j : ℕ} {Hi Hk Hj I I1 I2 G1 G2 : ℝ} (t : Tri N h Q i k j Hi Hk Hj I I1 I2)
include t

theorem li : Lm N (fun L => h L i) Hi := ⟨Eventually.of_forall fun L => t.hh L i, t.ei⟩
theorem lk : Lm N (fun L => h L k) Hk := ⟨Eventually.of_forall fun L => t.hh L k, t.ek⟩
theorem lj : Lm N (fun L => h L j) Hj := ⟨Eventually.of_forall fun L => t.hh L j, t.ej⟩

/-- [p] = 0 for the three segments. -/
theorem p0 : Lm N (fun L => p (h L) (Q L) i j) 0 := by
  have h1 := (t.A.mul t.B).div (t.li.mul t.lj)
  rwa [show Hi + I + (Hj - I) - (Hi + Hj) = 0 by ring] at h1
theorem p1 : Lm N (fun L => p (h L) (Q L) i k) 0 := by
  have h1 := (t.A1.mul t.B1).div (t.li.mul t.lk)
  rwa [show Hi + I1 + (Hk - I1) - (Hi + Hk) = 0 by ring] at h1
theorem p2 : Lm N (fun L => p (h L) (Q L) k j) 0 := by
  have h1 := (t.A2.mul t.B2).div (t.lk.mul t.lj)
  rwa [show Hk + I2 + (Hj - I2) - (Hk + Hj) = 0 by ring] at h1

/-- [a_L] = [C_ik] + I - H_k - I2. -/
theorem lim_aL (c1 : Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1) :
    Lm N (fun L => aL (h L) (Q L) i k j) (G1 + I - Hk - I2) := by
  have h1 := (c1.mul t.A).div (t.A2.mul t.li)
  rwa [show G1 + (Hi + I) - (Hk + I2 + Hi) = G1 + I - Hk - I2 by ring] at h1

/-- [a_R] = [C_kj] - I - H_k + I1. -/
theorem lim_aR (c2 : Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2) :
    Lm N (fun L => aR (h L) (Q L) i k j) (G2 - I - Hk + I1) := by
  have h1 := (c2.mul t.B).div (t.B1.mul t.lj)
  rwa [show G2 + (Hj - I) - (Hk - I1 + Hj) = G2 - I - Hk + I1 by ring] at h1

/-- The identities (5.4) hold for large L. -/
theorem ids : ∀ᶠ L in atTop,
    h L k * Fu (h L) (Q L) (i+1) j =
      Fu (h L) (Q L) (i+1) (k+1) * Fu (h L) (Q L) k j * (1 - xi (h L) (Q L) i k j) ∧
    aL (h L) (Q L) i k j * aR (h L) (Q L) i k j = p (h L) (Q L) i j * xi (h L) (Q L) i k j ∧
    1 + aL (h L) (Q L) i k j = p (h L) (Q L) i k * (1 - xi (h L) (Q L) i k j) ∧
    1 + aR (h L) (Q L) i k j = p (h L) (Q L) k j * (1 - xi (h L) (Q L) i k j) ∧
    Zl (h L) (Q L) i k * (1 + aL (h L) (Q L) i k j / Zl (h L) (Q L) i j) = 1 + aL (h L) (Q L) i k j ∧
    Wr (h L) (Q L) k j * (1 + aR (h L) (Q L) i k j / Wr (h L) (Q L) i j) = 1 + aR (h L) (Q L) i k j := by
  filter_upwards [t.A.1, t.B.1, t.B1.1, t.A2.1] with L h1 h2 h3 h4
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := children (t.hQ L) (t.hh L) t.ik t.kj h3 h4
  exact ⟨g1, g2, g3, g4, g5 h1, g6 h2⟩

theorem xi_left (c1 : ∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) : ∀ᶠ L in atTop, xi (h L) (Q L) i k j = 0 := by
  filter_upwards [c1] with L h1
  unfold xi; rw [h1, zero_mul, zero_div]

theorem xi_right (c2 : ∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) : ∀ᶠ L in atTop, xi (h L) (Q L) i k j = 0 := by
  filter_upwards [c2] with L h1
  unfold xi; rw [h1, mul_zero, zero_div]

/-- [a_L] ≤ 0 if C_ik ≠ 0. -/
theorem left_nonpos (c1 : Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1)
    (c2 : (∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) ∨ Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2) :
    G1 + I - Hk - I2 ≤ 0 :=
  order_nonpos t.hN (t.lim_aL c1) (c2.imp t.xi_right t.lim_aR) t.p1 t.p2 t.p0
    (t.ids.mono fun _ g => g.2.2.1) (t.ids.mono fun _ g => g.2.2.2.1) (t.ids.mono fun _ g => g.2.1)

/-- [a_R] ≤ 0 if C_kj ≠ 0. -/
theorem right_nonpos (c1 : (∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) ∨ Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1)
    (c2 : Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2) : G2 - I - Hk + I1 ≤ 0 :=
  order_nonpos t.hN (t.lim_aR c2) (c1.imp t.xi_left t.lim_aL) t.p2 t.p1 t.p0
    (t.ids.mono fun _ g => g.2.2.2.1) (t.ids.mono fun _ g => g.2.2.1)
    (t.ids.mono fun _ g => by rw [mul_comm]; exact g.2.1)

theorem sma_L (c1 : (∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) ∨
    (Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1 ∧ G1 + I - Hk - I2 < 0)) :
    Sma N (fun L => aL (h L) (Q L) i k j) (G1 + I - Hk - I2) :=
  c1.imp (fun h1 => h1.mono fun L h2 => by beta_reduce; unfold aL; rw [h2, zero_mul, zero_div])
    fun h1 => ⟨t.lim_aL h1.1, h1.2⟩

theorem sma_R (c2 : (∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) ∨
    (Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2 ∧ G2 - I - Hk + I1 < 0)) :
    Sma N (fun L => aR (h L) (Q L) i k j) (G2 - I - Hk + I1) :=
  c2.imp (fun h1 => h1.mono fun L h2 => by beta_reduce; unfold aR; rw [h2, zero_mul, zero_div])
    fun h1 => ⟨t.lim_aR h1.1, h1.2⟩

/-- If C_ik, C_kj ≠ 0 then [ξ] = [a_L] + [a_R].  Otherwise ξ = 0. -/
theorem sma_xi (c1 : (∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1 ∧ G1 + I - Hk - I2 < 0))
    (c2 : (∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2 ∧ G2 - I - Hk + I1 < 0)) :
    Sma N (fun L => xi (h L) (Q L) i k j) (G1 + I - Hk - I2 + (G2 - I - Hk + I1)) := by
  rcases c1 with c1 | c1
  · exact Or.inl (t.xi_left c1)
  rcases c2 with c2 | c2
  · exact Or.inl (t.xi_right c2)
  refine Or.inr ⟨?_, by linarith [c1.2, c2.2]⟩
  have h2 := ((t.lim_aL c1.1).mul (t.lim_aR c2.1)).div t.p0
  rw [sub_zero] at h2
  refine h2.congr ?_
  filter_upwards [t.ids, t.p0.1] with L g h3
  rw [g.2.1, mul_div_cancel_left₀ _ h3]

/-- If [a_L] < 0 and [a_R] < 0, where C_ik, C_kj ≠ 0, then C_ij ≠ 0 and [C_ij] = [B_ik] + [A_kj] - H_k. -/
theorem lim_C (c1 : (∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1 ∧ G1 + I - Hk - I2 < 0))
    (c2 : (∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2 ∧ G2 - I - Hk + I1 < 0)) :
    Lm N (fun L => Fu (h L) (Q L) (i+1) j) (Hk - I1 + I2) := by
  have h1 : Tendsto (fun L => -xi (h L) (Q L) i k j) atTop (𝓝 0) := by
    have h3 := ((t.sma_xi c1 c2).zero t.hN).neg
    rwa [neg_zero] at h3
  have h2 := ((t.B1.mul t.A2).mul (lm_one_add t.hN h1)).div t.lk
  rw [show Hk - I1 + (Hk + I2) + 0 - Hk = Hk - I1 + I2 by ring] at h2
  refine h2.congr ?_
  filter_upwards [t.ids] with L g
  rw [← sub_eq_add_neg, ← g.1, mul_div_cancel_left₀ _ (t.hh L k)]

variable {κ : ℕ → ℝ} {v1 vk vk' vj : ℝ}

/-- [Z_ij] ≥ 0 implies [Z_ik] = 0. -/
theorem left_E (c1 : (∀ᶠ L in atTop, Fu (h L) (Q L) (i+1) k = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1 ∧ G1 + I - Hk - I2 < 0))
    (q1 : Tendsto (fun L => lg (N L) (Q L (i+1)) - κ L) atTop (𝓝 v1))
    (q2 : Tendsto (fun L => lg (N L) (Q L k) - κ L) atTop (𝓝 vk))
    (q3 : Tendsto (fun L => lg (N L) (Q L j) - κ L) atTop (𝓝 vj)) (hE : 0 ≤ I - (vj - v1)) : I1 - (vk - v1) = 0 :=
  child_zero t.hN (t.sma_L c1) (lm_ratio t.A t.li (fun L => t.hQ L _) (fun L => t.hQ L _) q1 q3)
    (lm_ratio t.A1 t.li (fun L => t.hQ L _) (fun L => t.hQ L _) q1 q2) (t.ids.mono fun _ g => g.2.2.2.2.1) hE

/-- [Z_ij] ≤ 0 implies [Z_kj] = 0. -/
theorem right_E (c2 : (∀ᶠ L in atTop, Fu (h L) (Q L) (k+1) j = 0) ∨
      (Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2 ∧ G2 - I - Hk + I1 < 0))
    (q1 : Tendsto (fun L => lg (N L) (Q L (i+1)) - κ L) atTop (𝓝 v1))
    (q2 : Tendsto (fun L => lg (N L) (Q L (k+1)) - κ L) atTop (𝓝 vk'))
    (q3 : Tendsto (fun L => lg (N L) (Q L j) - κ L) atTop (𝓝 vj)) (hE : I - (vj - v1) ≤ 0) : I2 - (vj - vk') = 0 := by
  have hB := t.B
  have hB2 := t.B2
  rw [sub_eq_add_neg] at hB hB2
  have h1 := child_zero t.hN (t.sma_R c2) (lm_ratio hB t.lj (fun L => t.hQ L _) (fun L => t.hQ L _) q3 q1)
    (lm_ratio hB2 t.lj (fun L => t.hQ L _) (fun L => t.hQ L _) q3 q2) (t.ids.mono fun _ g => g.2.2.2.2.2) (by linarith)
  linarith

end Tri

#print axioms Tri.left_nonpos
#print axioms Tri.right_nonpos
#print axioms Tri.sma_xi
#print axioms Tri.lim_C
#print axioms Tri.left_E
#print axioms Tri.right_E
end XXZ.AnnalsGibbs.TBA.Seg
end
