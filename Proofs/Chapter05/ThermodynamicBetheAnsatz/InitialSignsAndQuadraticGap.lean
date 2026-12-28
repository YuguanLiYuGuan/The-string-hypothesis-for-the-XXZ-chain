import AnnalsGibbs.ClaudeTBAOrd

/-!
Lemma 5.1 and the exponents of the factors C in (5.4) (09_segments.tex, 47-60 and 97-141).

For a strict segment (i,j) with interior maximum k let ξ = C_ik C_kj/(B_ik A_kj).  If ξ → 0, then (5.4) gives
[C_ij] = [B_ik] + [A_kj] - H_k.  So an induction on the length determines all exponents of C from (3.15), starting with C = 0 at
length one, if ξ → 0 at every step.

* Along one sequence of samples (3.15) determines the number [ξ] ≤ 0.  If it is not zero, then ξ → 0 (`SeqAB.lim_C`).
* This condition cannot be dropped.  The quadratic equation for ξ has a second root near 1, and then C_ij need not have an
  exponent, although (3.15) holds for all strict segments and p_ij = 1 + O(e^{-N}) (`no_selection`).
* The paper selects the root near 0 along a path from b = z = 0.  There [ξ] < 0 (`start_lt`, `start_neg`).  Since the roots 0
  and 1 are simple, [ξ] lies in (-∞,-γ] ∪ {0} (`quad_gap`).  It is continuous along the path, so it stays in (-∞,-γ]
  (`PathAB.lim_C`).  This gives Lemma 5.1 along sequences of samples (`PathAB.xi_small`), and with it the conditions on C_ik and
  C_kj under which `Tri.lim_C`, `Tri.left_E` and `Tri.right_E` are stated (`PathAB.sides`).  The hypotheses `PathAB` can be
  satisfied at a segment whose two parts both have length two (`path_example`).

For Δ < 1 the file `ClaudeTBADet.lean` proves the selection without a path, from (3.15) and the equations of Section 4
(`Ang.Gap_all`).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Finset
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Seg

/-! ### Strict segments -/

/-- 09_segments.tex, 47-49: (i,j) is strict if both end values exceed every interior value. -/
def StrictSeg (H : ℕ → ℝ) (i j : ℕ) : Prop := i < j ∧ ∀ l, i < l → l < j → H l < H i ∧ H l < H j

/-- k is the only interior maximum of (i,j). -/
def MaxAt (H : ℕ → ℝ) (i k j : ℕ) : Prop := i < k ∧ k < j ∧ ∀ l, i < l → l < j → l ≠ k → H l < H k

section Strict
variable {H : ℕ → ℝ} {i k k' j : ℕ}

theorem StrictSeg.succ (H : ℕ → ℝ) (i : ℕ) : StrictSeg H i (i+1) := ⟨by omega, fun l h1 h2 => by omega⟩

/-- The two parts of a strict segment at its interior maximum are strict. -/
theorem StrictSeg.left (hs : StrictSeg H i j) (hk : MaxAt H i k j) : StrictSeg H i k :=
  ⟨hk.1, fun l h1 h2 => ⟨(hs.2 l h1 (h2.trans hk.2.1)).1, hk.2.2 l h1 (h2.trans hk.2.1) h2.ne⟩⟩

theorem StrictSeg.right (hs : StrictSeg H i j) (hk : MaxAt H i k j) : StrictSeg H k j :=
  ⟨hk.2.1, fun l h1 h2 => ⟨hk.2.2 l (hk.1.trans h1) h2 h1.ne', (hs.2 l (hk.1.trans h1) h2).2⟩⟩

theorem MaxAt.uniq (h1 : MaxAt H i k j) (h2 : MaxAt H i k' j) : k = k' := by
  by_contra h
  exact lt_asymm (h1.2.2 k' h2.1 h2.2.1 (Ne.symm h)) (h2.2.2 k h1.1 h1.2.1 h)

/-- Without ties a segment of length at least two has exactly one interior maximum. -/
theorem exists_maxAt (hij : i + 1 < j) (hi : Set.InjOn H (Set.Ioo i j)) : ∃ k, MaxAt H i k j := by
  obtain ⟨k, hk, h1⟩ := Finset.exists_max_image (Finset.Ioo i j) H ⟨i+1, by rw [Finset.mem_Ioo]; omega⟩
  rw [Finset.mem_Ioo] at hk
  refine ⟨k, hk.1, hk.2, fun l h2 h3 h4 => lt_of_le_of_ne (h1 l (Finset.mem_Ioo.2 ⟨h2, h3⟩)) fun h5 => h4 ?_⟩
  exact hi ⟨h2, h3⟩ hk h5
end Strict

/-! ### One step -/

namespace Tri
variable {N : ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {i k j : ℕ} {Hi Hk Hj I I1 I2 G1 G2 : ℝ} (t : Tri N h Q i k j Hi Hk Hj I I1 I2)
include t

/-- [ξ] = ([C_ik] - [B_ik]) + ([C_kj] - [A_kj]). -/
theorem lim_xi (c1 : Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1) (c2 : Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2) :
    Lm N (fun L => xi (h L) (Q L) i k j) (G1 - (Hk - I1) + (G2 - (Hk + I2))) := by
  have h1 := (c1.mul c2).div (t.B1.mul t.A2)
  rwa [show G1 + G2 - (Hk - I1 + (Hk + I2)) = G1 - (Hk - I1) + (G2 - (Hk + I2)) by ring] at h1

/-- [ξ] ≤ 0. -/
theorem xi_nonpos (c1 : Lm N (fun L => Fu (h L) (Q L) (i+1) k) G1) (c2 : Lm N (fun L => Fu (h L) (Q L) (k+1) j) G2) :
    G1 - (Hk - I1) + (G2 - (Hk + I2)) ≤ 0 := by
  have h1 := t.left_nonpos c1 (Or.inr c2)
  have h2 := t.right_nonpos (Or.inr c1) c2
  linarith

/-- If ξ → 0, then C_ij ≠ 0 for large L and [C_ij] = [B_ik] + [A_kj] - H_k. -/
theorem lim_C_of_xi (hx : Tendsto (fun L => xi (h L) (Q L) i k j) atTop (𝓝 0)) :
    Lm N (fun L => Fu (h L) (Q L) (i+1) j) (Hk - I1 + I2) := by
  have h1 : Tendsto (fun L => -xi (h L) (Q L) i k j) atTop (𝓝 0) := by simpa using hx.neg
  have h2 := ((t.B1.mul t.A2).mul (lm_one_add t.hN h1)).div t.lk
  rw [show Hk - I1 + (Hk + I2) + 0 - Hk = Hk - I1 + I2 by ring] at h2
  refine h2.congr ?_
  filter_upwards [t.ids] with L g
  rw [← sub_eq_add_neg, ← g.1, mul_div_cancel_left₀ _ (t.hh L k)]
end Tri

/-! ### The induction along one sequence of samples -/

/-- (3.15) along one sequence of samples for the strict segments inside [i₀,j₀]: the edges h_l have the exponents H_l, and
A_ij = F_ij and B_ij = F_{i+1,j+1} have the exponents H_i + I_ij and H_j - I_ij. -/
structure SeqAB (N : ℕ → ℝ) (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (h Q : ℕ → ℕ → ℂ) (i₀ j₀ : ℕ) : Prop where
  hN : Tendsto N atTop atTop
  hh : ∀ L l, h L l ≠ 0
  hQ : ∀ L l, Q L l ≠ 0
  edge : ∀ l, i₀ ≤ l → l ≤ j₀ → Tendsto (fun L => lg (N L) (h L l)) atTop (𝓝 (H l))
  A : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → Lm N (fun L => Fu (h L) (Q L) i j) (H i + I i j)
  B : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → Lm N (fun L => Fu (h L) (Q L) (i+1) (j+1)) (H j - I i j)

/-- The exponent H_k - I_ik + I_kj = [B_ik] + [A_kj] - H_k of C_ij at the interior maximum k. -/
def cE (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (i k j : ℕ) : ℝ := H k - I i k + I k j

/-- The exponent of ξ = C_ik C_kj/(B_ik A_kj) at the interior maximum k of (i,j), if u and v are the interior maxima of (i,k) and
(k,j). -/
def xE (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (i u k v j : ℕ) : ℝ := cE H I i u k - (H k - I i k) + (cE H I k v j - (H k + I k j))

section One
variable {N : ℕ → ℝ} {H : ℕ → ℝ} {I : ℕ → ℕ → ℝ} {h Q : ℕ → ℕ → ℂ} {i₀ j₀ i k j : ℕ}

theorem SeqAB.tri (d : SeqAB N H I h Q i₀ j₀) (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j) (hk : MaxAt H i k j) :
    Tri N h Q i k j (H i) (H k) (H j) (I i j) (I i k) (I k j) where
  hN := d.hN
  hh := d.hh
  hQ := d.hQ
  ik := hk.1
  kj := hk.2.1
  ei := d.edge i hi (hs.1.le.trans hj)
  ek := d.edge k (hi.trans hk.1.le) (hk.2.1.le.trans hj)
  ej := d.edge j (hi.trans hs.1.le) hj
  A := d.A i j hi hj hs
  B := d.B i j hi hj hs
  A1 := d.A i k hi (hk.2.1.le.trans hj) (hs.left hk)
  B1 := d.B i k hi (hk.2.1.le.trans hj) (hs.left hk)
  A2 := d.A k j (hi.trans hk.1.le) hj (hs.right hk)
  B2 := d.B k j (hi.trans hk.1.le) hj (hs.right hk)

/-- The step of the induction: let C_ik and C_kj have the exponents `cE` unless their segments have length one.  Then ξ = 0, or ξ
has the exponent `xE` ≤ 0. -/
theorem SeqAB.step (d : SeqAB N H I h Q i₀ j₀)
    (hT : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j)
    (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j) (hk : MaxAt H i k j)
    (c1 : ∀ u, MaxAt H i u k → Lm N (fun L => Fu (h L) (Q L) (i+1) k) (cE H I i u k))
    (c2 : ∀ v, MaxAt H k v j → Lm N (fun L => Fu (h L) (Q L) (k+1) j) (cE H I k v j)) :
    (∀ L, xi (h L) (Q L) i k j = 0) ∨ ∃ u v, MaxAt H i u k ∧ MaxAt H k v j ∧
      Lm N (fun L => xi (h L) (Q L) i k j) (xE H I i u k v j) ∧ xE H I i u k v j ≤ 0 := by
  have t := d.tri hi hj hs hk
  rcases (show i + 1 ≤ k from hk.1).eq_or_lt with e1 | e1
  · refine Or.inl fun L => ?_
    unfold xi
    rw [← e1, Fu_self, zero_mul, zero_div]
  rcases (show k + 1 ≤ j from hk.2.1).eq_or_lt with e2 | e2
  · refine Or.inl fun L => ?_
    unfold xi
    rw [← e2, Fu_self, mul_zero, zero_div]
  obtain ⟨u, hu⟩ := hT i k hi (hk.2.1.le.trans hj) (hs.left hk) e1
  obtain ⟨v, hv⟩ := hT k j (hi.trans hk.1.le) hj (hs.right hk) e2
  exact Or.inr ⟨u, v, hu, hv, t.lim_xi (c1 u hu) (c2 v hv), t.xi_nonpos (c1 u hu) (c2 v hv)⟩

/-- 09_segments.tex, 131-135, along one sequence of samples.  Let (3.15) hold for the strict segments inside [i₀,j₀] and let there
be no ties.  If the number [ξ], which (3.15) determines, is not zero at the strict segments whose two parts both have length at
least two, then at every strict segment of length at least two ξ → 0, C_ij ≠ 0 for large L, and
[C_ij] = [B_ik] + [A_kj] - H_k. -/
theorem SeqAB.lim_C (d : SeqAB N H I h Q i₀ j₀)
    (hT : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j)
    (hX : ∀ i u k v j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j → MaxAt H i u k → MaxAt H k v j → xE H I i u k v j ≠ 0) :
    ∀ i k j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j →
      Tendsto (fun L => xi (h L) (Q L) i k j) atTop (𝓝 0) ∧ Lm N (fun L => Fu (h L) (Q L) (i+1) j) (cE H I i k j) := by
  suffices H1 : ∀ D i k j, j - i ≤ D → i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j →
      Tendsto (fun L => xi (h L) (Q L) i k j) atTop (𝓝 0) ∧ Lm N (fun L => Fu (h L) (Q L) (i+1) j) (cE H I i k j) from
    fun i k j => H1 (j - i) i k j le_rfl
  intro D
  induction D with
  | zero => intro i k j h0 _ _ hs _; exact absurd hs.1 (by omega)
  | succ D ih =>
    intro i k j h0 hi hj hs hk
    have h1 := hk.1
    have h2 := hk.2.1
    have t := d.tri hi hj hs hk
    have h3 : Tendsto (fun L => xi (h L) (Q L) i k j) atTop (𝓝 0) := by
      rcases d.step hT hi hj hs hk (fun u hu => (ih i u k (by omega) hi (h2.le.trans hj) (hs.left hk) hu).2)
        (fun v hv => (ih k v j (by omega) (hi.trans h1.le) hj (hs.right hk) hv).2) with e | ⟨u, v, hu, hv, h4, h5⟩
      · simp only [e]; exact tendsto_const_nhds
      · exact tendsto_zero d.hN h4.2 (lt_of_le_of_ne h5 (hX i u k v j hi hj hs hk hu hv))
    exact ⟨h3, t.lim_C_of_xi h3⟩
end One

/-! ### The values at the origin -/

/-- c_D' = (D-1)/(2D). -/
def cD (D : ℕ) : ℝ := ((D:ℝ) - 1) / (2 * D)

theorem cD_eq {D : ℕ} (hD : 0 < D) : cD D = 1/2 - 1 / (2 * D) := by
  have h1 : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold cD; field_simp

theorem cD_lt {D : ℕ} (hD : 0 < D) : cD D < 1/2 := by
  have h1 : (0:ℝ) < D := by exact_mod_cast hD
  rw [cD_eq hD]
  have : 0 < 1 / (2 * (D:ℝ)) := by positivity
  linarith

theorem cD_mono {D D' : ℕ} (hD : 0 < D) (h : D < D') : cD D < cD D' := by
  have h1 : (0:ℝ) < D := by exact_mod_cast hD
  have h2 : (D:ℝ) < D' := by exact_mod_cast h
  rw [cD_eq hD, cD_eq (hD.trans h)]
  have : 1 / (2 * (D':ℝ)) < 1 / (2 * (D:ℝ)) := one_div_lt_one_div_of_lt (by positivity) (by linarith)
  linarith

/-- 09_segments.tex, 114-130: at b = z = 0, where I_ij = c'_{j-i}(H_j - H_i), the exponent of C_ij is smaller than those of A_ij
and B_ij.  The first difference is (1-c'_D-c'_u)(H_i-H_k) + (c'_D-c'_v)(H_j-H_k) with D = j-i, u = k-i, v = j-k. -/
theorem start_lt {H : ℕ → ℝ} {I : ℕ → ℕ → ℝ} {i k j : ℕ} (hs : StrictSeg H i j) (hk : MaxAt H i k j)
    (h1 : I i j = cD (j-i) * (H j - H i)) (h2 : I i k = cD (k-i) * (H k - H i)) (h3 : I k j = cD (j-k) * (H j - H k)) :
    cE H I i k j < H i + I i j ∧ cE H I i k j < H j - I i j := by
  have e1 := hk.1
  have e2 := hk.2.1
  obtain ⟨g1, g2⟩ := hs.2 k e1 e2
  have a1 := cD_lt (show 0 < j - i by omega)
  have a2 := cD_lt (show 0 < k - i by omega)
  have a3 := cD_lt (show 0 < j - k by omega)
  have a4 := cD_mono (show 0 < j - k by omega) (show j - k < j - i by omega)
  have a5 := cD_mono (show 0 < k - i by omega) (show k - i < j - i by omega)
  unfold cE
  rw [h1, h2, h3]
  constructor
  · have b1 := mul_pos (show 0 < 1 - cD (j-i) - cD (k-i) by linarith) (sub_pos.2 g1)
    have b2 := mul_pos (sub_pos.2 a4) (sub_pos.2 g2)
    linarith
  · have b1 := mul_pos (show 0 < 1 - cD (j-i) - cD (j-k) by linarith) (sub_pos.2 g2)
    have b2 := mul_pos (sub_pos.2 a5) (sub_pos.2 g1)
    linarith

/-- 09_segments.tex, 124-125: at b = z = 0 the number [ξ] is negative. -/
theorem start_neg {H : ℕ → ℝ} {I : ℕ → ℕ → ℝ} {i u k v j : ℕ} (hs : StrictSeg H i j) (hk : MaxAt H i k j) (hu : MaxAt H i u k)
    (hv : MaxAt H k v j) (h : ∀ a b, i ≤ a → b ≤ j → StrictSeg H a b → I a b = cD (b-a) * (H b - H a)) :
    xE H I i u k v j < 0 := by
  have e1 := hk.1
  have e2 := hk.2.1
  have e3 := hu.1
  have e4 := hu.2.1
  have e5 := hv.1
  have e6 := hv.2.1
  have s1 := hs.left hk
  have s2 := hs.right hk
  have h1 := (start_lt s1 hu (h i k le_rfl e2.le s1) (h i u le_rfl (by omega) (s1.left hu))
    (h u k (by omega) e2.le (s1.right hu))).2
  have h2 := (start_lt s2 hv (h k j e1.le le_rfl s2) (h k v e1.le (by omega) (s2.left hv))
    (h v j (by omega) le_rfl (s2.right hv))).1
  unfold xE
  linarith

/-! ### The gap between the two roots -/

section Gap
variable {N : ℕ → ℝ} {ξ : ℕ → ℂ} {x y γ : ℝ}

theorem exp_small (hN : Tendsto N atTop atTop) (hγ : 0 < γ) (K : ℝ) :
    Tendsto (fun L => K * Real.exp (-(γ * N L))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L => -(γ * N L)) atTop atBot := tendsto_neg_atTop_atBot.comp (hN.const_mul_atTop hγ)
  simpa using (Real.tendsto_exp_atBot.comp h1).const_mul K

theorem Lm.ge_exp (hN : Tendsto N atTop atTop) (hx : Lm N ξ x) (h : y < x) : ∀ᶠ L in atTop, Real.exp (y * N L) ≤ ‖ξ L‖ := by
  filter_upwards [hx.1, hx.2.eventually_const_lt h, hN.eventually_gt_atTop 0] with L h1 h2 h3
  unfold lg at h2
  rw [lt_div_iff₀ h3] at h2
  rw [← Real.le_log_iff_exp_le (norm_pos_iff.2 h1)]
  exact h2.le

theorem Lm.le_exp (hN : Tendsto N atTop atTop) (hx : Lm N ξ x) (h : x < y) : ∀ᶠ L in atTop, ‖ξ L‖ ≤ Real.exp (y * N L) := by
  filter_upwards [hx.1, hx.2.eventually_lt_const h, hN.eventually_gt_atTop 0] with L h1 h2 h3
  unfold lg at h2
  rw [div_lt_iff₀ h3] at h2
  rw [← Real.log_le_iff_le_exp (norm_pos_iff.2 h1)]
  exact h2.le

/-- p = 1 + O(e^{-γN}), the form of Proposition 3.2 along a sequence of samples. -/
def NearOne (N : ℕ → ℝ) (γ : ℝ) (p : ℕ → ℂ) : Prop := ∃ K : ℝ, ∀ᶠ L in atTop, ‖p L - 1‖ ≤ K * Real.exp (-(γ * N L))

theorem NearOne.one {p : ℕ → ℂ} (hN : Tendsto N atTop atTop) (hγ : 0 < γ) (h : NearOne N γ p) : Tendsto p atTop (𝓝 1) := by
  obtain ⟨K, hK⟩ := h
  have h1 := squeeze_zero_norm' hK (exp_small hN hγ K)
  simpa using h1.add_const 1

/-- 09_segments.tex, 107-111 and 137-139: let [p_ik(1-ξ)-1][p_kj(1-ξ)-1] = p_ij ξ with three factors p = 1 + O(e^{-γN}).  The
roots 0 and 1 of the limiting equation are simple, so a number [ξ] ≤ 0 lies in (-∞,-γ] ∪ {0}. -/
theorem quad_gap {p₀ p₁ p₂ : ℕ → ℂ} (hN : Tendsto N atTop atTop) (hγ : 0 < γ) (h0 : NearOne N γ p₀) (h1 : NearOne N γ p₁)
    (h2 : NearOne N γ p₂) (hx : Lm N ξ x) (hx0 : x ≤ 0)
    (q : ∀ᶠ L in atTop, (p₁ L * (1 - ξ L) - 1) * (p₂ L * (1 - ξ L) - 1) = p₀ L * ξ L) : x ≤ -γ ∨ x = 0 := by
  by_contra hc
  rw [not_or, not_le] at hc
  have hx1 : x < 0 := lt_of_le_of_ne hx0 hc.2
  have hz : Tendsto ξ atTop (𝓝 0) := tendsto_zero hN hx.2 hx1
  -- (p-1)/ξ → 0
  have key : ∀ p : ℕ → ℂ, NearOne N γ p → Tendsto (fun L => (p L * (1 - ξ L) - 1) / ξ L) atTop (𝓝 (-1)) := by
    rintro p ⟨K, hK⟩
    have h3 : Tendsto (fun L => (p L - 1) / ξ L) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (exp_small hN (show 0 < (γ + x)/2 by linarith [hc.1]) K)
      filter_upwards [hK, hx.ge_exp hN (show (x - γ)/2 < x by linarith [hc.1])] with L h4 h5
      have h6 := Real.exp_pos ((x - γ)/2 * N L)
      have h7 : 0 < ‖ξ L‖ := h6.trans_le h5
      have h8 : 0 ≤ K * Real.exp (-(γ * N L)) := (norm_nonneg _).trans h4
      rw [norm_div]
      calc ‖p L - 1‖ / ‖ξ L‖ ≤ K * Real.exp (-(γ * N L)) / Real.exp ((x - γ)/2 * N L) := div_le_div₀ h8 h4 h6 h5
        _ = K * Real.exp (-((γ + x)/2 * N L)) := by
          rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring
    have h9 := (h3.mul (tendsto_const_nhds (x := (1:ℂ)) |>.sub hz)).sub_const 1
    rw [zero_mul, zero_sub] at h9
    refine h9.congr' ?_
    filter_upwards [hx.1] with L h4
    field_simp
    ring
  have h3 := ((key p₁ h1).mul (key p₂ h2)).mul hz
  rw [mul_zero] at h3
  have h4 : Tendsto p₀ atTop (𝓝 0) := by
    refine h3.congr' ?_
    filter_upwards [q, hx.1] with L h5 h6
    field_simp
    linear_combination h5
  exact zero_ne_one (tendsto_nhds_unique h4 (h0.one hN hγ))
end Gap

/-! ### The selection along a path -/

section Path
variable {Θ : Type*} [TopologicalSpace Θ] [PreconnectedSpace Θ] {S : Set Θ}

/-- A continuous function with values in (-∞,-γ] ∪ {0} on a dense set, negative at one point, is at most -γ everywhere. -/
theorem select_neg (hS : Dense S) {X : Θ → ℝ} (hX : Continuous X) {γ : ℝ} (hγ : 0 < γ) (h1 : ∀ θ ∈ S, X θ ≤ -γ ∨ X θ = 0) {θ₀ : Θ}
    (h0 : X θ₀ < 0) (θ : Θ) : X θ ≤ -γ := by
  have c1 : IsClosed {θ | X θ ≤ -γ ∨ X θ = 0} :=
    (isClosed_le hX continuous_const).union (isClosed_eq hX continuous_const)
  have h2 : ∀ θ, X θ ≤ -γ ∨ X θ = 0 := fun θ =>
    closure_minimal (show S ⊆ {θ | X θ ≤ -γ ∨ X θ = 0} from h1) c1 (hS θ)
  have e : {θ | X θ ≤ -γ} = {θ | X θ < 0} := by
    ext θ
    exact ⟨fun h => lt_of_le_of_lt h (neg_neg_of_pos hγ), fun h => (h2 θ).resolve_right (ne_of_lt h)⟩
  have c2 : IsClopen {θ | X θ ≤ -γ} := ⟨isClosed_le hX continuous_const, by rw [e]; exact isOpen_lt hX continuous_const⟩
  have h3 := c2.eq_univ ⟨θ₀, (h2 θ₀).resolve_right h0.ne⟩
  exact (Set.eq_univ_iff_forall.1 h3) θ

/-- The data of 09_segments.tex, 112-140, at a fixed observation point: a connected space Θ of parameters (b,z), and for each θ in
a dense subset S a sequence of samples.  A dense subset is enough: (3.15) holds at almost every observation point for each θ,
hence at almost every point for all θ in a countable set. -/
structure PathAB (S : Set Θ) (H : ℕ → ℝ) (I : Θ → ℕ → ℕ → ℝ) (N : Θ → ℕ → ℝ) (h Q : Θ → ℕ → ℕ → ℂ) (i₀ j₀ : ℕ) (γ : ℝ)
    (θ₀ : Θ) : Prop where
  dense : Dense S
  /-- (3.15) for the strict segments inside [i₀,j₀]. -/
  seq : ∀ θ ∈ S, SeqAB (N θ) H (I θ) (h θ) (Q θ) i₀ j₀
  /-- There are no ties. -/
  top : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j
  /-- The limits in (3.15) are continuous along the path. -/
  cont : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → Continuous fun θ => I θ i j
  pos : 0 < γ
  /-- Proposition 3.2 with a common exponent γ: p_ij = 1 + O(e^{-γN}). -/
  near : ∀ θ ∈ S, ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → NearOne (N θ) γ fun L => p (h θ L) (Q θ L) i j
  /-- The values at the origin b = z = 0: [A_ij] = (1-c_D')H_i + c_D' H_j with D = j-i. -/
  start : ∀ i j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → I θ₀ i j = cD (j-i) * (H j - H i)

variable {H : ℕ → ℝ} {I : Θ → ℕ → ℕ → ℝ} {N : Θ → ℕ → ℝ} {h Q : Θ → ℕ → ℕ → ℂ} {i₀ j₀ : ℕ} {γ : ℝ} {θ₀ : Θ}

/-- 09_segments.tex, 131-140: the induction on the length along the path.  At every strict segment and for every θ ∈ S, ξ = 0 or
[ξ] ≤ -γ, and C_ij has the exponent [B_ik] + [A_kj] - H_k. -/
theorem PathAB.lim_C (d : PathAB S H I N h Q i₀ j₀ γ θ₀) :
    ∀ i k j, i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j → ∀ θ ∈ S,
      ((∀ L, xi (h θ L) (Q θ L) i k j = 0) ∨ ∃ y ≤ -γ, Lm (N θ) (fun L => xi (h θ L) (Q θ L) i k j) y) ∧
      Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (i+1) j) (cE H (I θ) i k j) := by
  suffices H1 : ∀ D i k j, j - i ≤ D → i₀ ≤ i → j ≤ j₀ → StrictSeg H i j → MaxAt H i k j → ∀ θ ∈ S,
      ((∀ L, xi (h θ L) (Q θ L) i k j = 0) ∨ ∃ y ≤ -γ, Lm (N θ) (fun L => xi (h θ L) (Q θ L) i k j) y) ∧
      Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (i+1) j) (cE H (I θ) i k j) from fun i k j => H1 (j - i) i k j le_rfl
  intro D
  induction D with
  | zero => intro i k j h0 _ _ hs _; exact absurd hs.1 (by omega)
  | succ D ih =>
    intro i k j hD hi hj hs hk
    have e1 := hk.1
    have e2 := hk.2.1
    have s1 := hs.left hk
    have s2 := hs.right hk
    have h3 : ∀ θ ∈ S, (∀ L, xi (h θ L) (Q θ L) i k j = 0) ∨ ∃ y ≤ -γ, Lm (N θ) (fun L => xi (h θ L) (Q θ L) i k j) y := by
      have g1 := fun θ (hθ : θ ∈ S) => (d.seq θ hθ).step d.top hi hj hs hk
        (fun u hu => (ih i u k (by omega) hi (e2.le.trans hj) s1 hu θ hθ).2)
        (fun v hv => (ih k v j (by omega) (hi.trans e1.le) hj s2 hv θ hθ).2)
      by_cases hc : ∃ u v, MaxAt H i u k ∧ MaxAt H k v j
      · obtain ⟨u, v, hu, hv⟩ := hc
        have e3 := hu.1
        have e4 := hu.2.1
        have e5 := hv.1
        have e6 := hv.2.1
        have g3 : ∀ θ ∈ S, Lm (N θ) (fun L => xi (h θ L) (Q θ L) i k j) (xE H (I θ) i u k v j) ∧ xE H (I θ) i u k v j ≤ 0 :=
          fun θ hθ => by
            have t := (d.seq θ hθ).tri hi hj hs hk
            have c1 := (ih i u k (by omega) hi (e2.le.trans hj) s1 hu θ hθ).2
            have c2 := (ih k v j (by omega) (hi.trans e1.le) hj s2 hv θ hθ).2
            exact ⟨t.lim_xi c1 c2, t.xi_nonpos c1 c2⟩
        have g4 : ∀ θ ∈ S, xE H (I θ) i u k v j ≤ -γ ∨ xE H (I θ) i u k v j = 0 := fun θ hθ => by
          have t := (d.seq θ hθ).tri hi hj hs hk
          refine quad_gap (d.seq θ hθ).hN d.pos (d.near θ hθ i j hi hj hs) (d.near θ hθ i k hi (e2.le.trans hj) s1)
            (d.near θ hθ k j (hi.trans e1.le) hj s2) (g3 θ hθ).1 (g3 θ hθ).2 ?_
          filter_upwards [t.ids] with L g
          rw [← g.2.2.1, ← g.2.2.2.1, ← g.2.1]; ring
        have g5 : Continuous fun θ => xE H (I θ) i u k v j := by
          have k1 := d.cont i u hi (by omega) (s1.left hu)
          have k2 := d.cont u k (by omega) (by omega) (s1.right hu)
          have k3 := d.cont i k hi (by omega) s1
          have k4 := d.cont k v (by omega) (by omega) (s2.left hv)
          have k5 := d.cont v j (by omega) hj (s2.right hv)
          have k6 := d.cont k j (by omega) hj s2
          unfold xE cE
          fun_prop
        have g6 : xE H (I θ₀) i u k v j < 0 := start_neg hs hk hu hv fun a b ha hb => d.start a b (hi.trans ha) (hb.trans hj)
        exact fun θ hθ => Or.inr ⟨_, select_neg d.dense g5 d.pos g4 g6 θ, (g3 θ hθ).1⟩
      · intro θ hθ
        rcases g1 θ hθ with a | ⟨u, v, hu, hv, -⟩
        · exact Or.inl a
        · exact absurd ⟨u, v, hu, hv⟩ hc
    intro θ hθ
    refine ⟨h3 θ hθ, ((d.seq θ hθ).tri hi hj hs hk).lim_C_of_xi ?_⟩
    rcases h3 θ hθ with a | ⟨y, hy, a⟩
    · simp only [a]; exact tendsto_const_nhds
    · exact tendsto_zero (d.seq θ hθ).hN a.2 (by linarith [d.pos])

/-- An upper bound for the exponent from a bound on the modulus. -/
theorem Lm.le_of_exp {N : ℕ → ℝ} {a : ℕ → ℂ} {y γ : ℝ} (hN : Tendsto N atTop atTop) (ha : Lm N a y)
    (h : ∀ᶠ L in atTop, ‖a L‖ ≤ Real.exp (-(γ * N L))) : y ≤ -γ := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨L, h1, h2, h3⟩ := (h.and ((ha.ge_exp hN (show (y - γ)/2 < y by linarith)).and (hN.eventually_gt_atTop 0))).exists
  have h4 := Real.exp_le_exp.1 (h2.trans h1)
  nlinarith

/-- **Lemma 5.1** along sequences of samples (09_segments.tex, 97-141): |ξ| + |a_L| + |a_R| ≤ e^{-γ'N} for large L at every strict
segment and every θ ∈ S, for every γ' < γ. -/
theorem PathAB.xi_small (d : PathAB S H I N h Q i₀ j₀ γ θ₀) {i k j : ℕ} (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j)
    (hk : MaxAt H i k j) {θ : Θ} (hθ : θ ∈ S) {γ' : ℝ} (h1 : 0 < γ') (h2 : γ' < γ) :
    ∀ᶠ L in atTop, ‖xi (h θ L) (Q θ L) i k j‖ + ‖aL (h θ L) (Q θ L) i k j‖ + ‖aR (h θ L) (Q θ L) i k j‖ ≤
      Real.exp (-(γ' * N θ L)) := by
  have hN := (d.seq θ hθ).hN
  have t := (d.seq θ hθ).tri hi hj hs hk
  have h3 := (d.lim_C i k j hi hj hs hk θ hθ).1
  obtain ⟨K₁, hK₁⟩ := d.near θ hθ i k hi (hk.2.1.le.trans hj) (hs.left hk)
  obtain ⟨K₂, hK₂⟩ := d.near θ hθ k j (hi.trans hk.1.le) hj (hs.right hk)
  -- the bound for ξ at the intermediate rate
  have h4 : ∀ᶠ L in atTop, ‖xi (h θ L) (Q θ L) i k j‖ ≤ Real.exp (-((γ + γ')/2 * N θ L)) := by
    rcases h3 with a | ⟨y, hy, a⟩
    · exact Eventually.of_forall fun L => by rw [a, norm_zero]; exact (Real.exp_pos _).le
    · filter_upwards [a.le_exp hN (show y < -((γ + γ')/2) by linarith)] with L g
      rwa [neg_mul] at g
  have h5 := (exp_small hN (show 0 < (γ - γ')/2 by linarith) (3 + 2 * |K₁| + 2 * |K₂|)).eventually_le_const one_pos
  filter_upwards [t.ids, h4, hK₁, hK₂, h5, hN.eventually_gt_atTop 0] with L g g1 g2 g3 g4 g5
  set x := xi (h θ L) (Q θ L) i k j
  set e := Real.exp (-((γ + γ')/2 * N θ L)) with he
  have e1 : e ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have e2 : Real.exp (-(γ * N θ L)) ≤ e := Real.exp_le_exp.2 (by nlinarith)
  have e3 : 0 < e := Real.exp_pos _
  have key : ∀ (K : ℝ) (a q : ℂ), ‖q - 1‖ ≤ K * Real.exp (-(γ * N θ L)) → 1 + a = q * (1 - x) → ‖a‖ ≤ (2 * |K| + 1) * e := by
    intro K a q f1 f2
    have f3 : a = (q - 1) * (1 - x) - x := by linear_combination f2
    have f4 : ‖q - 1‖ ≤ |K| * e := f1.trans (mul_le_mul (le_abs_self K) e2 (Real.exp_pos _).le (abs_nonneg K))
    have f5 : ‖1 - x‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖a‖ ≤ ‖q - 1‖ * ‖1 - x‖ + ‖x‖ := by rw [f3, ← norm_mul]; exact norm_sub_le _ _
      _ ≤ |K| * e * 2 + e := add_le_add (mul_le_mul f4 f5 (norm_nonneg _) (by positivity)) g1
      _ = (2 * |K| + 1) * e := by ring
  have f1 := key K₁ _ _ g2 g.2.2.1
  have f2 := key K₂ _ _ g3 g.2.2.2.1
  have f3 : Real.exp (-(γ' * N θ L)) = e * Real.exp ((γ - γ')/2 * N θ L) := by rw [he, ← Real.exp_add]; congr 1; ring
  have f4 : 3 + 2 * |K₁| + 2 * |K₂| ≤ Real.exp ((γ - γ')/2 * N θ L) := by
    have := mul_le_mul_of_nonneg_right g4 (Real.exp_pos ((γ - γ')/2 * N θ L)).le
    rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at this
  rw [f3]
  calc _ ≤ e + (2 * |K₁| + 1) * e + (2 * |K₂| + 1) * e := add_le_add (add_le_add g1 f1) f2
    _ = e * (3 + 2 * |K₁| + 2 * |K₂|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left f4 e3.le

/-- The conditions on C_ik and C_kj under which `Tri.lim_C`, `Tri.left_E` and `Tri.right_E` are stated hold at every strict
segment and every θ ∈ S: C_ik = 0 for large L or [a_L] < 0, and C_kj = 0 for large L or [a_R] < 0. -/
theorem PathAB.sides (d : PathAB S H I N h Q i₀ j₀ γ θ₀) {i k j : ℕ} (hi : i₀ ≤ i) (hj : j ≤ j₀) (hs : StrictSeg H i j)
    (hk : MaxAt H i k j) {θ : Θ} (hθ : θ ∈ S) : ∃ G₁ G₂ : ℝ,
    ((∀ᶠ L in atTop, Fu (h θ L) (Q θ L) (i+1) k = 0) ∨
      (Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (i+1) k) G₁ ∧ G₁ + I θ i j - H k - I θ k j < 0)) ∧
    ((∀ᶠ L in atTop, Fu (h θ L) (Q θ L) (k+1) j = 0) ∨
      (Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (k+1) j) G₂ ∧ G₂ - I θ i j - H k + I θ i k < 0)) := by
  have hN := (d.seq θ hθ).hN
  have t := (d.seq θ hθ).tri hi hj hs hk
  have h1 := d.xi_small hi hj hs hk hθ (half_pos d.pos) (half_lt_self d.pos)
  have h2 := d.pos
  have c1 : ∃ G₁ : ℝ, (∀ᶠ L in atTop, Fu (h θ L) (Q θ L) (i+1) k = 0) ∨
      (Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (i+1) k) G₁ ∧ G₁ + I θ i j - H k - I θ k j < 0) := by
    rcases (show i + 1 ≤ k from hk.1).eq_or_lt with e | e
    · exact ⟨0, Or.inl (Eventually.of_forall fun L => by rw [← e, Fu_self])⟩
    · obtain ⟨u, hu⟩ := d.top i k hi (hk.2.1.le.trans hj) (hs.left hk) e
      have g1 := (d.lim_C i u k hi (hk.2.1.le.trans hj) (hs.left hk) hu θ hθ).2
      have g2 := (t.lim_aL g1).le_of_exp hN (h1.mono fun L g => le_trans (by
        linarith [norm_nonneg (xi (h θ L) (Q θ L) i k j), norm_nonneg (aR (h θ L) (Q θ L) i k j)]) g)
      exact ⟨_, Or.inr ⟨g1, by linarith⟩⟩
  have c2 : ∃ G₂ : ℝ, (∀ᶠ L in atTop, Fu (h θ L) (Q θ L) (k+1) j = 0) ∨
      (Lm (N θ) (fun L => Fu (h θ L) (Q θ L) (k+1) j) G₂ ∧ G₂ - I θ i j - H k + I θ i k < 0) := by
    rcases (show k + 1 ≤ j from hk.2.1).eq_or_lt with e | e
    · exact ⟨0, Or.inl (Eventually.of_forall fun L => by rw [← e, Fu_self])⟩
    · obtain ⟨v, hv⟩ := d.top k j (hi.trans hk.1.le) hj (hs.right hk) e
      have g1 := (d.lim_C k v j (hi.trans hk.1.le) hj (hs.right hk) hv θ hθ).2
      have g2 := (t.lim_aR g1).le_of_exp hN (h1.mono fun L g => le_trans (by
        linarith [norm_nonneg (xi (h θ L) (Q θ L) i k j), norm_nonneg (aL (h θ L) (Q θ L) i k j)]) g)
      exact ⟨_, Or.inr ⟨g1, by linarith⟩⟩
  obtain ⟨G₁, c1⟩ := c1
  obtain ⟨G₂, c2⟩ := c2
  exact ⟨G₁, G₂, c1, c2⟩
end Path

/-! ### What (3.15) along one sequence does not give -/

namespace Alternating

/-- 0 for even L and e^{-L} for odd L. -/
def ε (L : ℕ) : ℝ := if Even L then 0 else Real.exp (-(L:ℝ))
/-- The exponents of Q_0, …, Q_5. -/
def q : ℕ → ℝ | 0 => 0 | 1 => 2 | 2 => -2 | 3 => 3 | 4 => -3 | 5 => 5 | _ => 0
/-- Y_l = 1 except Y_2 = -2 + ε. -/
def Y (L l : ℕ) : ℝ := if l = 2 then -2 + ε L else 1
def Q (L l : ℕ) : ℂ := (Real.exp (q l * L) : ℝ)
def h (L l : ℕ) : ℂ := (Y L l : ℝ) * Q L l * Q L (l+1)
def H (l : ℕ) : ℝ := q l + q (l+1)
def I : ℕ → ℕ → ℝ | 0, 2 => -4 | 2, 4 => -6 | 0, 4 => -5 | _, _ => 0

theorem ε_nonneg (L : ℕ) : 0 ≤ ε L := by unfold ε; split_ifs; exacts [le_rfl, (Real.exp_pos _).le]
theorem ε_le (L : ℕ) : ε L ≤ Real.exp (-(L:ℝ)) := by unfold ε; split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
theorem ε_le_one (L : ℕ) : ε L ≤ 1 := (ε_le L).trans (Real.exp_le_one_iff.2 (by simp))

theorem Y_ne (L l : ℕ) : Y L l ≠ 0 := by
  unfold Y
  split_ifs
  · have := ε_le_one L; intro h; linarith
  · exact one_ne_zero

theorem Q_ne (L l : ℕ) : Q L l ≠ 0 := by unfold Q; exact_mod_cast (Real.exp_pos _).ne'

theorem Fu_eq (L i j : ℕ) : Fu (h L) (Q L) i j = ((∑ l ∈ Finset.Ico i j, Y L l) * Real.exp ((q i + q j) * L) : ℝ) := by
  unfold Fu
  have h1 : ∀ l, Yr (h L) (Q L) l = (Y L l : ℝ) := fun l => by
    unfold Yr h
    rw [mul_assoc, mul_div_assoc, div_self (mul_ne_zero (Q_ne L l) (Q_ne L (l+1))), mul_one]
  simp only [h1]
  unfold Q
  rw [add_mul, Real.exp_add]
  push_cast
  ring

theorem ε_lim : Tendsto ε atTop (𝓝 0) :=
  squeeze_zero ε_nonneg ε_le (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)

/-- a_L e^{cL} has the exponent c if a_L converges to a nonzero number. -/
theorem lm_exp {a : ℕ → ℝ} {a₀ c : ℝ} (ha : Tendsto a atTop (𝓝 a₀)) (h0 : a₀ ≠ 0) :
    Lm (fun L => (L:ℝ)) (fun L => ((a L * Real.exp (c * L) : ℝ) : ℂ)) c := by
  refine ⟨?_, ?_⟩
  · filter_upwards [ha.eventually_ne h0] with L h1
    exact_mod_cast mul_ne_zero h1 (Real.exp_pos _).ne'
  · have h1 : Tendsto (fun L : ℕ => Real.log |a L| / (L:ℝ) + c) atTop (𝓝 (0 + c)) :=
      ((ha.abs.log (abs_ne_zero.2 h0)).div_atTop tendsto_natCast_atTop_atTop).add_const c
    rw [zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [ha.eventually_ne h0, eventually_gt_atTop 0] with L h2 h3
    have h4 : (L:ℝ) ≠ 0 := by exact_mod_cast h3.ne'
    unfold lg
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      Real.log_mul (abs_ne_zero.2 h2) (Real.exp_pos _).ne', Real.log_exp]
    field_simp

theorem lm_F {i j : ℕ} {s c : ℝ} (hs : Tendsto (fun L => ∑ l ∈ Finset.Ico i j, Y L l) atTop (𝓝 s)) (h0 : s ≠ 0)
    (hc : q i + q j = c) :
    Lm (fun L => (L:ℝ)) (fun L => Fu (h L) (Q L) i j) c := by
  simp only [Fu_eq, hc]
  exact lm_exp hs h0

theorem p_eq (L i j : ℕ) : p (h L) (Q L) i j =
    ((∑ l ∈ Finset.Ico i j, Y L l) * (∑ l ∈ Finset.Ico (i+1) (j+1), Y L l) / (Y L i * Y L j) : ℝ) := by
  have h1 : ∀ l, h L l = ((Y L l * Real.exp ((q l + q (l+1)) * L) : ℝ) : ℂ) := fun l => by
    unfold h Q
    rw [add_mul, Real.exp_add]; push_cast; ring
  unfold p
  rw [Fu_eq, Fu_eq, h1, h1, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_div]
  congr 1
  have h2 : Real.exp ((q i + q j) * L) * Real.exp ((q (i+1) + q (j+1)) * L) =
      Real.exp ((q i + q (i+1)) * L) * Real.exp ((q j + q (j+1)) * L) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_mul_mul_comm, h2, mul_mul_mul_comm (Y L i), mul_div_mul_right _ _ (mul_pos (Real.exp_pos _) (Real.exp_pos _)).ne']

theorem H_val : H 0 = 2 ∧ H 1 = 0 ∧ H 2 = 1 ∧ H 3 = 0 ∧ H 4 = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [H, q] <;> norm_num

theorem strict_cases {i j : ℕ} (hj : j ≤ 4) (hs : StrictSeg H i j) :
    j = i + 1 ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 4) ∨ (i = 0 ∧ j = 4) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H_val
  have h1 := hs.1
  have h2 := hs.2 2
  by_contra hc
  have h3 : (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 3) ∨ (i = 1 ∧ j = 4) := by omega
  rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have := (h2 (by omega) (by omega)).2; rw [v2, v3] at this; linarith
  · have := (h2 (by omega) (by omega)).1; rw [v2, v1] at this; linarith
  · have := (h2 (by omega) (by omega)).1; rw [v2, v1] at this; linarith

theorem sums (L : ℕ) : (∑ l ∈ Finset.Ico 0 2, Y L l) = 2 ∧ (∑ l ∈ Finset.Ico 1 3, Y L l) = -1 + ε L ∧
    (∑ l ∈ Finset.Ico 2 4, Y L l) = -1 + ε L ∧ (∑ l ∈ Finset.Ico 3 5, Y L l) = 2 ∧ (∑ l ∈ Finset.Ico 0 4, Y L l) = 1 + ε L ∧
    (∑ l ∈ Finset.Ico 1 5, Y L l) = 1 + ε L ∧ (∑ l ∈ Finset.Ico 1 4, Y L l) = ε L := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Finset.sum_Ico_succ_top, Finset.sum_range_succ, Y] <;> ring

theorem seq : SeqAB (fun L => (L:ℝ)) H I h Q 0 4 := by
  have hh : ∀ L l, h L l ≠ 0 := fun L l => mul_ne_zero (mul_ne_zero (by exact_mod_cast Y_ne L l) (Q_ne L l)) (Q_ne L (l+1))
  have hY : ∀ l, ∃ y : ℝ, y ≠ 0 ∧ Tendsto (fun L => Y L l) atTop (𝓝 y) := fun l => by
    by_cases hl : l = 2
    · refine ⟨-2, by norm_num, ?_⟩
      have := ε_lim.const_add (-2)
      rw [add_zero] at this
      simpa only [Y, hl, ite_true] using this
    · exact ⟨1, one_ne_zero, by simp only [Y, hl, ite_false]; exact tendsto_const_nhds⟩
  have h1 : ∀ l, Lm (fun L => (L:ℝ)) (fun L => Fu (h L) (Q L) l (l+1)) (H l) := fun l => by
    obtain ⟨y, hy, hy'⟩ := hY l
    exact lm_F (by simpa using hy') hy rfl
  have e1 : Tendsto (fun L => -1 + ε L) atTop (𝓝 (-1)) := by simpa using ε_lim.const_add (-1)
  have e2 : Tendsto (fun L => 1 + ε L) atTop (𝓝 1) := by simpa using ε_lim.const_add 1
  have I1 : ∀ l, I l (l+1) = 0 := fun l => by
    unfold I
    split <;> first | rfl | omega
  refine ⟨tendsto_natCast_atTop_atTop, hh, Q_ne, fun l _ _ => ?_, fun i j _ hj hs => ?_, fun i j _ hj hs => ?_⟩
  · have := (h1 l).2
    simpa only [Fu_succ (Q_ne _)] using this
  · rcases strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [I1, add_zero]; exact h1 i
    · exact lm_F (by simp only [(sums _).1]; exact tendsto_const_nhds) two_ne_zero (by simp only [H, I, q]; norm_num)
    · exact lm_F (by simp only [(sums _).2.2.1]; exact e1) (by norm_num) (by simp only [H, I, q]; norm_num)
    · exact lm_F (by simp only [(sums _).2.2.2.2.1]; exact e2) one_ne_zero (by simp only [H, I, q]; norm_num)
  · rcases strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [I1, sub_zero]; exact h1 (i+1)
    · exact lm_F (i := 1) (j := 3) (by simp only [(sums _).2.1]; exact e1) (by norm_num) (by simp only [H, I, q]; norm_num)
    · exact lm_F (i := 3) (j := 5) (by simp only [(sums _).2.2.2.1]; exact tendsto_const_nhds) two_ne_zero
        (by simp only [H, I, q]; norm_num)
    · exact lm_F (i := 1) (j := 5) (by simp only [(sums _).2.2.2.2.2.1]; exact e2) one_ne_zero
        (by simp only [H, I, q]; norm_num)

theorem near {i j : ℕ} (hj : j ≤ 4) (hs : StrictSeg H i j) : NearOne (fun L => (L:ℝ)) 1 fun L => p (h L) (Q L) i j := by
  refine ⟨3, Eventually.of_forall fun L => ?_⟩
  have e0 := ε_nonneg L
  have e1 := ε_le_one L
  have e2 := ε_le L
  change ‖p (h L) (Q L) i j - 1‖ ≤ 3 * Real.exp (-(1 * (L:ℝ)))
  rw [one_mul, p_eq, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have h2 : -2 + ε L ≠ 0 := by linarith
  have h3 : |2 * (-1 + ε L) / (-2 + ε L) - 1| ≤ 3 * Real.exp (-(L:ℝ)) := by
    rw [show 2 * (-1 + ε L) / (-2 + ε L) - 1 = ε L / (-2 + ε L) by field_simp; ring, abs_div, abs_of_nonneg e0,
      abs_of_neg (show -2 + ε L < 0 by linarith), div_le_iff₀ (by linarith)]
    have := Real.exp_pos (-(L:ℝ))
    nlinarith
  rcases strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h4 := mul_ne_zero (Y_ne L i) (Y_ne L (i+1))
    simp only [Nat.Ico_succ_singleton, Finset.sum_singleton]
    rw [div_self h4]; simp [(Real.exp_pos _).le]
  · have : Y L 0 * Y L 2 = -2 + ε L := by simp [Y]
    simp only [Nat.zero_add, Nat.reduceAdd, (sums L).1, (sums L).2.1, this]; exact h3
  · have : Y L 2 * Y L 4 = -2 + ε L := by simp [Y]
    simp only [Nat.reduceAdd, (sums L).2.2.1, (sums L).2.2.2.1, this]
    rw [mul_comm]; exact h3
  · have : Y L 0 * Y L 4 = 1 := by simp [Y]
    simp only [Nat.zero_add, Nat.reduceAdd, (sums L).2.2.2.2.1, (sums L).2.2.2.2.2.1, this]
    rw [show (1 + ε L) * (1 + ε L) / 1 - 1 = ε L * (2 + ε L) by ring, abs_of_nonneg (by positivity)]
    nlinarith

theorem top {i j : ℕ} (hj : j ≤ 4) (hs : StrictSeg H i j) (hij : i + 1 < j) : ∃ k, MaxAt H i k j := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := H_val
  rcases strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · omega
  · exact ⟨1, by omega, by omega, fun l h1 h2 h3 => by omega⟩
  · exact ⟨3, by omega, by omega, fun l h1 h2 h3 => by omega⟩
  · refine ⟨2, by omega, by omega, fun l h1 h2 h3 => ?_⟩
    obtain rfl | rfl : l = 1 ∨ l = 3 := by omega
    · rw [v1, v2]; exact one_pos
    · rw [v3, v2]; exact one_pos
end Alternating

/-- (3.15) along one sequence of samples does not determine the factors C, even with p_ij = 1 + O(e^{-N}).  There are nonzero
numbers h_l, Q_l and exponents without ties such that (3.15) holds for all strict segments inside [0,4], the segment (0,4) is
strict, its number [ξ] is zero, and C_04 neither vanishes for large L nor has an exponent.  In the example Y_l = 1 except
Y_2 = -2 + ε with ε = 0 for even L and ε = e^{-L} for odd L, and ξ = (1-ε)⁻² → 1 at the interior maximum 2. -/
theorem no_selection : ∃ (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (h Q : ℕ → ℕ → ℂ), SeqAB (fun L => (L:ℝ)) H I h Q 0 4 ∧
    (∀ i j, j ≤ 4 → StrictSeg H i j → i + 1 < j → ∃ k, MaxAt H i k j) ∧
    (∀ i j, j ≤ 4 → StrictSeg H i j → NearOne (fun L => (L:ℝ)) 1 fun L => p (h L) (Q L) i j) ∧ StrictSeg H 0 4 ∧
    xE H I 0 1 2 3 4 = 0 ∧
    ¬ ((∀ᶠ L in atTop, Fu (h L) (Q L) 1 4 = 0) ∨ ∃ c, Lm (fun L => (L:ℝ)) (fun L => Fu (h L) (Q L) 1 4) c) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Alternating.H_val
  have e : ∀ L, Fu (Alternating.h L) (Alternating.Q L) 1 4 = 0 ↔ Even L := fun L => by
    rw [Alternating.Fu_eq, (Alternating.sums L).2.2.2.2.2.2, Complex.ofReal_eq_zero, mul_eq_zero,
      or_iff_left (Real.exp_pos _).ne']
    unfold Alternating.ε
    split_ifs with h
    · simp [h]
    · simp [h, (Real.exp_pos _).ne']
  refine ⟨Alternating.H, Alternating.I, Alternating.h, Alternating.Q, Alternating.seq,
    fun i j hj hs h1 => Alternating.top hj hs h1, fun i j hj hs => Alternating.near hj hs,
    ⟨by omega, fun l h1 h2 => ?_⟩, by simp only [xE, cE, Alternating.H, Alternating.I, Alternating.q]; norm_num, ?_⟩
  · obtain rfl | rfl | rfl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    · rw [v1, v0, v4]; norm_num
    · rw [v2, v0, v4]; norm_num
    · rw [v3, v0, v4]; norm_num
  · rintro (h | ⟨c, h⟩)
    · obtain ⟨M, hM⟩ := eventually_atTop.1 h
      have := (e (2*M+1)).1 (hM _ (by omega))
      exact absurd this (by simp)
    · obtain ⟨M, hM⟩ := eventually_atTop.1 h.1
      exact hM (2*M) (by omega) ((e (2*M)).2 (by simp))

/-! ### The hypotheses along the path can be satisfied -/

namespace Origin

/-- e^{L/4}. -/
def x (L : ℕ) : ℝ := Real.exp (1/4 * L)
/-- h_l = e^{H_l L} with the exponents (2,0,1,0,2). -/
def h (L : ℕ) : ℕ → ℂ | 0 => (x L ^ 8 : ℝ) | 2 => (x L ^ 4 : ℝ) | 4 => (x L ^ 8 : ℝ) | _ => 1
/-- Q_2 = Q_3 = e^{-L/4}, and Q_l = 1 otherwise. -/
def Q (L : ℕ) : ℕ → ℂ | 2 => ((x L)⁻¹ : ℝ) | 3 => ((x L)⁻¹ : ℝ) | _ => 1
/-- The limits at b = z = 0. -/
def I (i j : ℕ) : ℝ := cD (j-i) * (Alternating.H j - Alternating.H i)

theorem x_pos (L : ℕ) : 0 < x L := Real.exp_pos _
theorem inv_le (L : ℕ) : (x L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_exp (by positivity))
theorem x_pow (L n : ℕ) : x L ^ n = Real.exp ((n/4 : ℝ) * L) := by
  unfold x; rw [← Real.exp_nat_mul]; congr 1; ring

theorem inv_lim : Tendsto (fun L => (x L)⁻¹) atTop (𝓝 0) :=
  (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 1/4))).inv_tendsto_atTop

theorem h_ne (L l : ℕ) : h L l ≠ 0 := by
  have := (x_pos L).ne'
  unfold h; split <;> first | exact one_ne_zero | exact_mod_cast pow_ne_zero _ this
theorem Q_ne (L l : ℕ) : Q L l ≠ 0 := by
  have := (x_pos L).ne'
  unfold Q; split <;> first | exact one_ne_zero | exact_mod_cast inv_ne_zero this

theorem F_val (L : ℕ) :
    Fu (h L) (Q L) 0 2 = ((1 + (x L)⁻¹ ^ 7) * x L ^ 7 : ℝ) ∧ Fu (h L) (Q L) 1 3 = ((1 + (x L)⁻¹ ^ 5) * x L ^ 5 : ℝ) ∧
    Fu (h L) (Q L) 2 4 = ((1 + (x L)⁻¹ ^ 5) * x L ^ 5 : ℝ) ∧ Fu (h L) (Q L) 3 5 = ((1 + (x L)⁻¹ ^ 7) * x L ^ 7 : ℝ) ∧
    Fu (h L) (Q L) 0 4 = ((1 + ((x L)⁻¹ ^ 2 + 2 * (x L)⁻¹ ^ 7)) * x L ^ 8 : ℝ) ∧
    Fu (h L) (Q L) 1 5 = ((1 + ((x L)⁻¹ ^ 2 + 2 * (x L)⁻¹ ^ 7)) * x L ^ 8 : ℝ) := by
  have h0 : (x L : ℂ) ≠ 0 := by exact_mod_cast (x_pos L).ne'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [Fu, Yr, Finset.sum_Ico_succ_top, Finset.Ico_self, Finset.sum_empty, h, Q, Nat.reduceLeDiff, Nat.reduceAdd,
      zero_add, le_refl, Finset.sum_range_succ, Finset.range_zero, Nat.Ico_zero_eq_range]
    push_cast
    field_simp
  all_goals ring

/-- a_L x^n has the exponent n/4 if a_L → 1. -/
theorem lm_pow {a : ℕ → ℝ} {F : ℕ → ℂ} {n : ℕ} {c : ℝ} (ha : Tendsto a atTop (𝓝 1))
    (hF : ∀ L, F L = ((a L * x L ^ n : ℝ) : ℂ)) (hc : (n:ℝ)/4 = c) : Lm (fun L => (L:ℝ)) F c := by
  subst hc
  refine (Alternating.lm_exp (c := (n:ℝ)/4) ha one_ne_zero).congr (Eventually.of_forall fun L => ?_)
  rw [hF, x_pow]

theorem h_lm {l : ℕ} (hl : l ≤ 4) : Lm (fun L => (L:ℝ)) (fun L => h L l) (Alternating.H l) := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Alternating.H_val
  have h1 : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  interval_cases l
  · exact lm_pow (n := 8) h1 (fun L => by simp [h]) (by rw [v0]; norm_num)
  · exact lm_pow (n := 0) h1 (fun L => by simp [h]) (by rw [v1]; norm_num)
  · exact lm_pow (n := 4) h1 (fun L => by simp [h]) (by rw [v2]; norm_num)
  · exact lm_pow (n := 0) h1 (fun L => by simp [h]) (by rw [v3]; norm_num)
  · exact lm_pow (n := 8) h1 (fun L => by simp [h]) (by rw [v4]; norm_num)

theorem seq : SeqAB (fun L => (L:ℝ)) Alternating.H I h Q 0 4 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Alternating.H_val
  have e : ∀ n : ℕ, n ≠ 0 → Tendsto (fun L => 1 + (x L)⁻¹ ^ n) atTop (𝓝 1) := fun n hn => by
    simpa [hn] using (inv_lim.pow n).const_add 1
  have e' : Tendsto (fun L => 1 + ((x L)⁻¹ ^ 2 + 2 * (x L)⁻¹ ^ 7)) atTop (𝓝 1) := by
    simpa using ((inv_lim.pow 2).add ((inv_lim.pow 7).const_mul 2)).const_add 1
  have I1 : ∀ l, I l (l+1) = 0 := fun l => by simp [I, cD]
  refine ⟨tendsto_natCast_atTop_atTop, h_ne, Q_ne, fun l _ hl => (h_lm hl).2, fun i j _ hj hs => ?_, fun i j _ hj hs => ?_⟩
  · rcases Alternating.strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [I1, add_zero]; simp only [Fu_succ (Q_ne _)]; exact h_lm (by omega)
    · exact lm_pow (e 7 (by norm_num)) (fun L => (F_val L).1) (by simp only [I, cD, v0, v2]; norm_num)
    · exact lm_pow (e 5 (by norm_num)) (fun L => (F_val L).2.2.1) (by simp only [I, cD, v2, v4]; norm_num)
    · exact lm_pow e' (fun L => (F_val L).2.2.2.2.1) (by simp only [I, cD, v0, v4]; norm_num)
  · rcases Alternating.strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [I1, sub_zero]; simp only [Fu_succ (Q_ne _)]; exact h_lm hj
    · exact lm_pow (e 5 (by norm_num)) (fun L => (F_val L).2.1) (by simp only [I, cD, v0, v2]; norm_num)
    · exact lm_pow (e 7 (by norm_num)) (fun L => (F_val L).2.2.2.1) (by simp only [I, cD, v2, v4]; norm_num)
    · exact lm_pow e' (fun L => (F_val L).2.2.2.2.2) (by simp only [I, cD, v0, v4]; norm_num)

theorem p_val (L : ℕ) : p (h L) (Q L) 0 2 = (((1 + (x L)⁻¹ ^ 7) * (1 + (x L)⁻¹ ^ 5) : ℝ) : ℂ) ∧
    p (h L) (Q L) 2 4 = (((1 + (x L)⁻¹ ^ 7) * (1 + (x L)⁻¹ ^ 5) : ℝ) : ℂ) ∧
    p (h L) (Q L) 0 4 = (((1 + ((x L)⁻¹ ^ 2 + 2 * (x L)⁻¹ ^ 7)) ^ 2 : ℝ) : ℂ) := by
  have h0 : (x L : ℂ) ≠ 0 := by exact_mod_cast (x_pos L).ne'
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := F_val L
  refine ⟨?_, ?_, ?_⟩ <;> unfold p
  · rw [f1, f2]; simp only [h]; push_cast; field_simp
  · rw [f3, f4]; simp only [h]; push_cast; field_simp
  · rw [f5, f6]; simp only [h]; push_cast; field_simp

theorem near {i j : ℕ} (hj : j ≤ 4) (hs : StrictSeg Alternating.H i j) :
    NearOne (fun L => (L:ℝ)) (1/4) fun L => p (h L) (Q L) i j := by
  refine ⟨15, Eventually.of_forall fun L => ?_⟩
  change ‖p (h L) (Q L) i j - 1‖ ≤ 15 * Real.exp (-(1/4 * (L:ℝ)))
  rw [Real.exp_neg, show Real.exp (1/4 * (L:ℝ)) = x L from rfl]
  obtain ⟨p1, p2, p3⟩ := p_val L
  have s0 : 0 < (x L)⁻¹ := inv_pos.2 (x_pos L)
  have s1 := inv_le L
  set s := (x L)⁻¹
  have q2 := pow_le_of_le_one s0.le s1 (two_ne_zero)
  have q5 := pow_le_of_le_one s0.le s1 (show 5 ≠ 0 by norm_num)
  have q7 := pow_le_of_le_one s0.le s1 (show 7 ≠ 0 by norm_num)
  have r2 := pow_pos s0 2
  have r5 := pow_pos s0 5
  have r7 := pow_pos s0 7
  have k1 : ‖(((1 + s ^ 7) * (1 + s ^ 5) : ℝ) : ℂ) - 1‖ ≤ 15 * s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    nlinarith
  have k2 : ‖(((1 + (s ^ 2 + 2 * s ^ 7)) ^ 2 : ℝ) : ℂ) - 1‖ ≤ 15 * s := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by nlinarith)]
    nlinarith
  rcases Alternating.strict_cases hj hs with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · unfold p
    rw [Fu_succ (Q_ne L), Fu_succ (Q_ne L), div_self (mul_ne_zero (h_ne _ _) (h_ne _ _)), sub_self, norm_zero]
    positivity
  · rw [p1]; exact k1
  · rw [p2]; exact k1
  · rw [p3]; exact k2
end Origin

/-- The hypotheses `PathAB` can be satisfied at a strict segment whose two parts both have length two: H = (2,0,1,0,2),
h_l = e^{H_l L}, Q = (1,1,e^{-L/4},e^{-L/4},1,1), with the limits of b = z = 0 at every parameter. -/
theorem path_example {Θ : Type*} [TopologicalSpace Θ] {S : Set Θ} (hS : Dense S) (θ₀ : Θ) :
    ∃ (H : ℕ → ℝ) (I : ℕ → ℕ → ℝ) (h Q : ℕ → ℕ → ℂ),
      PathAB S H (fun _ => I) (fun _ L => (L:ℝ)) (fun _ => h) (fun _ => Q) 0 4 (1/4) θ₀ ∧ StrictSeg H 0 4 ∧ MaxAt H 0 2 4 := by
  obtain ⟨v0, v1, v2, v3, v4⟩ := Alternating.H_val
  refine ⟨Alternating.H, Origin.I, Origin.h, Origin.Q, ⟨hS, fun _ _ => Origin.seq, fun i j _ hj hs h1 => Alternating.top hj hs h1,
    fun _ _ _ _ _ => continuous_const, by norm_num, fun _ _ i j _ hj hs => Origin.near hj hs, fun _ _ _ _ _ => rfl⟩,
    ⟨by omega, fun l h1 h2 => ?_⟩, by omega, by omega, fun l h1 h2 h3 => ?_⟩
  · obtain rfl | rfl | rfl : l = 1 ∨ l = 2 ∨ l = 3 := by omega
    · rw [v1, v0, v4]; norm_num
    · rw [v2, v0, v4]; norm_num
    · rw [v3, v0, v4]; norm_num
  · obtain rfl | rfl : l = 1 ∨ l = 3 := by omega
    · rw [v1, v2]; exact one_pos
    · rw [v3, v2]; exact one_pos

#print axioms SeqAB.lim_C
#print axioms start_lt
#print axioms quad_gap
#print axioms PathAB.lim_C
#print axioms PathAB.xi_small
#print axioms PathAB.sides
#print axioms no_selection
#print axioms path_example
end XXZ.AnnalsGibbs.TBA.Seg
end
