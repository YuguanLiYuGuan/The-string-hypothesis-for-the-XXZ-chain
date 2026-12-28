import AnnalsGibbs.ClaudeTBAGapB4
import AnnalsGibbs.ClaudeTBAGapB10

/-!
The strict contraction in (L²)^{J_*} of the proof of Lemma 4.5 (08_easyplane.tex:117-121): with Y = h - h⁰ the solutions of (4.22)
are the fixed points of Y ↦ (I + λA)⁻¹(Y - λ(B - 𝒦)Y + λg), g = 4πb sin a e₁ s_α, and this map contracts strictly for
0 < λ < 2c₀/‖B - 𝒦‖².
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal NNReal Classical ComplexConjugate

namespace XXZ.AnnalsGibbs.TBA.Plane
variable {α z : ℝ} {J : ℕ} {Y Y' g : ℕ → ℝ → ℝ}

/-- Σ_{1≤j≤J} ‖Y_j‖₂². -/
def sqs (J : ℕ) (Y : ℕ → ℝ → ℝ) : ℝ := ∑ j ∈ Finset.range J, ∫ x, Y (j+1) x ^ 2

theorem sqs_nonneg (J : ℕ) (Y : ℕ → ℝ → ℝ) : 0 ≤ sqs J Y :=
  Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _

/-- (B - 𝒦)Y with B = diag(1/m_j). -/
def BK (α : ℝ) (J : ℕ) (Y : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ := Y j x / mr α j - KP α J Y j x

/-- Σ_{1≤j≤J} ⟨Y_j, ((B - 𝒦)Y)_j⟩. -/
def pBK (α : ℝ) (J : ℕ) (Y : ℕ → ℝ → ℝ) : ℝ := ∑ j ∈ Finset.range J, ∫ x, Y (j+1) x * BK α J Y (j+1) x

theorem formB_cx (α : ℝ) (J : ℕ) (Y : ℕ → ℝ → ℝ) : (formB α J (cx Y)).re = pBK α J Y := by
  unfold formB pBK
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ x, conj (cx Y (j+1) x) * (((1 / mr α (j+1) : ℝ) : ℂ) * cx Y (j+1) x - KPc α J (cx Y) (j+1) x) =
      ((Y (j+1) x * BK α J Y (j+1) x : ℝ) : ℂ) := fun x => by
    have h1 : KPc α J (cx Y) (j+1) x = ((KP α J Y (j+1) x : ℝ) : ℂ) := by
      apply Complex.ext
      · rfl
      · change KP α J (fun _ _ => 0) (j+1) x = 0
        unfold KP conv; simp
    rw [h1]; unfold cx BK; rw [Complex.conj_ofReal]; push_cast; ring
  rw [integral_congr_ae (Eventually.of_forall e), integral_complex_ofReal, Complex.ofReal_re]

/-- **The form B - 𝒦 dominates c₀‖Y‖² with c₀ = 1/(2J²)** (08_easyplane.tex:113), for real Y. -/
theorem pBK_ge (h : Complete α J) (hY : ∀ j, MemLp (Y j) 2) : 1 / (2 * (J:ℝ) ^ 2) * sqs J Y ≤ pBK α J Y := by
  have h1 := form_coercive h (Y := cx Y) fun j => (hY j).ofReal
  rw [formB_cx] at h1
  simp only [nrm_cx_sq] at h1
  exact h1

/-! ### The norm of B - 𝒦 -/

theorem sq_of_eLpNorm {f : ℝ → ℝ} (hf : MemLp f 2) {C : ℝ} (hC : 0 ≤ C) (h : eLpNorm f 2 volume ≤ ENNReal.ofReal C) :
    ∫ x, f x ^ 2 ≤ C ^ 2 := by
  have h1 := nrm_cx_sq (fun _ => f) 0
  have h2 := nrm_eq (f := cx (fun _ => f) 0) hf.ofReal
  have h3 : eLpNorm (cx (fun _ => f) 0) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hf.ofReal.aestronglyMeasurable hf.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)
  rw [h3] at h2
  have h4 : nrm (cx (fun _ => f) 0) ≤ C := by
    rw [h2]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (ENNReal.toReal_ofReal hC).le
  rw [← h1]
  exact pow_le_pow_left₀ (nrm_nonneg _) h4 2

theorem eLpNorm_of_sq {f : ℝ → ℝ} (hf : MemLp f 2) : eLpNorm f 2 volume = ENNReal.ofReal (√(∫ x, f x ^ 2)) := by
  have h2 := nrm_eq (f := cx (fun _ => f) 0) hf.ofReal
  have h3 : eLpNorm (cx (fun _ => f) 0) 2 volume = eLpNorm f 2 volume :=
    eLpNorm_congr_norm_ae hf.ofReal.aestronglyMeasurable hf.aestronglyMeasurable
      (Eventually.of_forall fun x => Complex.norm_real _)
  rw [h3, nrm_cx] at h2
  rw [h2, ENNReal.ofReal_toReal hf.eLpNorm_ne_top]

theorem row_le_sqs (J : ℕ) (Y : ℕ → ℝ → ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) : ∫ x, Y j x ^ 2 ≤ sqs J Y := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  exact Finset.single_le_sum (f := fun i => ∫ x, Y (i+1) x ^ 2) (fun _ _ => integral_nonneg fun _ => sq_nonneg _)
    (Finset.mem_range.2 (by omega))

/-- 𝒦 maps (L²)^J to itself with a bound that depends on the table only. -/
theorem KP_L2 (h : Complete α J) : ∃ A : ℝ, 0 < A ∧ ∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) → ∀ j, 1 ≤ j → j ≤ J →
    MemLp (KP α J Y j) 2 ∧ ∫ x, KP α J Y j x ^ 2 ≤ A ^ 2 * sqs J Y := by
  obtain ⟨A, hA1, hA⟩ := kernels_uniform_bound h
  refine ⟨3 * A, by linarith, fun Y hY j h1 h2 => ?_⟩
  have : Fact ((1:ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  have hs := sqs_nonneg J Y
  obtain ⟨w, hw, hn⟩ := KP_lift (lpRep_lt (p := 2) (by norm_num)) h hA1 hA (F := Y) (M := ENNReal.ofReal (√(sqs J Y)))
    ENNReal.ofReal_ne_top (fun i a b => by
      rw [eLpNorm_of_sq (hY i)]; exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (row_le_sqs J Y a b))) h1 h2
  have h3 := (lpRep_lt (p := 2) (by norm_num)).norm w
  rw [show ((repP (p := 2) (by norm_num)).fn w : ℝ → ℝ) = KP α J Y j from funext hw] at h3
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _)] at hn
  have h4 : MemLp (KP α J Y j) 2 := h3.trans_lt ENNReal.ofReal_lt_top
  refine ⟨h4, (sq_of_eLpNorm h4 (C := 3 * (A * √(sqs J Y))) (by positivity) (h3.trans (ENNReal.ofReal_le_ofReal hn))).trans
    (le_of_eq ?_)⟩
  rw [mul_pow, mul_pow, Real.sq_sqrt hs]; ring

theorem BK_mem (h : Complete α J) (hY : ∀ j, MemLp (Y j) 2) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ J) : MemLp (BK α J Y j) 2 := by
  obtain ⟨A, -, hA⟩ := KP_L2 h
  exact ((hY j).mul_const (mr α j)⁻¹).sub (hA Y hY j h1 h2).1

/-- **B - 𝒦 is bounded on (L²)^J.** -/
theorem BK_bound (h : Complete α J) : ∃ M : ℝ, 0 < M ∧ ∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) →
    sqs J (BK α J Y) ≤ M ^ 2 * sqs J Y := by
  obtain ⟨A, hA0, hA⟩ := KP_L2 h
  refine ⟨√(2 + 2 * J * A ^ 2), Real.sqrt_pos.2 (by positivity), fun Y hY => ?_⟩
  rw [Real.sq_sqrt (by positivity)]
  have h1 : ∀ j ∈ Finset.range J, ∫ x, BK α J Y (j+1) x ^ 2 ≤ 2 * (∫ x, Y (j+1) x ^ 2) + 2 * (A ^ 2 * sqs J Y) := fun j hj => by
    have hj' : j + 1 ≤ J := Finset.mem_range.1 hj
    obtain ⟨a, b⟩ := hA Y hY (j+1) (by omega) hj'
    have i1 := (hY (j+1)).integrable_sq
    have i2 := a.integrable_sq
    calc ∫ x, BK α J Y (j+1) x ^ 2 ≤ ∫ x, (2 * Y (j+1) x ^ 2 + 2 * KP α J Y (j+1) x ^ 2) := by
          refine integral_mono (BK_mem h hY (by omega) hj').integrable_sq ((i1.const_mul 2).add (i2.const_mul 2)) fun x => ?_
          have h3 : |Y (j+1) x / mr α (j+1)| ≤ |Y (j+1) x| := by
            rw [abs_div]
            refine div_le_self (abs_nonneg _) ?_
            unfold mr; split_ifs <;> norm_num
          have h4 := sq_le_sq.2 h3
          change (Y (j+1) x / mr α (j+1) - KP α J Y (j+1) x) ^ 2 ≤ 2 * Y (j+1) x ^ 2 + 2 * KP α J Y (j+1) x ^ 2
          nlinarith [sq_nonneg (Y (j+1) x / mr α (j+1) + KP α J Y (j+1) x)]
      _ = 2 * (∫ x, Y (j+1) x ^ 2) + 2 * ∫ x, KP α J Y (j+1) x ^ 2 := by
          rw [integral_add (i1.const_mul 2) (i2.const_mul 2), integral_const_mul, integral_const_mul]
      _ ≤ _ := by linarith
  calc sqs J (BK α J Y) ≤ ∑ j ∈ Finset.range J, (2 * (∫ x, Y (j+1) x ^ 2) + 2 * (A ^ 2 * sqs J Y)) := Finset.sum_le_sum h1
    _ = (2 + 2 * J * A ^ 2) * sqs J Y := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        change 2 * sqs J Y + _ = _
        ring

/-! ### The map -/

/-- (I + λA)⁻¹(Y - λ(B - 𝒦)Y + λg). -/
def Phi (α z : ℝ) (J : ℕ) (lam : ℝ) (g Y : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  res α z j lam (Y j x - lam * BK α J Y j x + lam * g j x)

theorem res_abs (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (h0 : 0 < lam) (s : ℝ) : |res α z j lam s| ≤ |s| := by
  have h1 := res_nonexp α z hj h0 s 0
  rwa [(res_spec α z hj h0 0).2.2, sub_zero, sub_zero] at h1

theorem continuous_res (α z : ℝ) {j : ℕ} (hj : 1 ≤ j) {lam : ℝ} (h0 : 0 < lam) : Continuous (res α z j lam) :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun s s' => by
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul]; exact res_nonexp α z hj h0 s s').continuous

theorem Phi_mem (h : Complete α J) (hg : ∀ j, MemLp (g j) 2) (hY : ∀ j, MemLp (Y j) 2) {lam : ℝ} (h0 : 0 < lam) {j : ℕ}
    (h1 : 1 ≤ j) (h2 : j ≤ J) : MemLp (Phi α z J lam g Y j) 2 := by
  have h3 : MemLp (fun x => Y j x - lam * BK α J Y j x + lam * g j x) 2 :=
    ((hY j).sub ((BK_mem h hY h1 h2).const_mul lam)).add ((hg j).const_mul lam)
  exact h3.mono ((continuous_res α z h1 h0).comp_aestronglyMeasurable h3.aestronglyMeasurable)
    (Eventually.of_forall fun x => res_abs α z h1 h0 _)

/-- **The strict contraction in L²** (08_easyplane.tex:118-121): if c₀‖Y‖² ≤ ⟨Y, (B - 𝒦)Y⟩ and ‖(B - 𝒦)Y‖ ≤ M‖Y‖ on (L²)^J, then
for 0 < λ < 2c₀/M² the map Y ↦ (I + λA)⁻¹(Y - λ(B - 𝒦)Y + λg) contracts the norm of (L²)^J by a factor below one. -/
theorem Phi_contracts (h : Complete α J) {c₀ M lam : ℝ}
    (hc : ∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) → c₀ * sqs J Y ≤ pBK α J Y)
    (hM : ∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) → sqs J (BK α J Y) ≤ M ^ 2 * sqs J Y) (h0 : 0 < lam) (h1 : lam < 2 * c₀ / M ^ 2) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ (z : ℝ) (g Y Y' : ℕ → ℝ → ℝ), (∀ j, MemLp (g j) 2) → (∀ j, MemLp (Y j) 2) →
      (∀ j, MemLp (Y' j) 2) → sqs J (fun j x => Phi α z J lam g Y j x - Phi α z J lam g Y' j x) ≤
        q * sqs J fun j x => Y j x - Y' j x := by
  have hM0 : 0 < M ^ 2 := by
    rcases (sq_nonneg M).lt_or_eq with h2 | h2
    · exact h2
    · rw [← h2, div_zero] at h1; linarith
  have h2 : lam * M ^ 2 < 2 * c₀ := (lt_div_iff₀ hM0).1 h1
  refine ⟨max 0 (1 - lam * (2 * c₀ - lam * M ^ 2)), le_max_left _ _,
    max_lt one_pos (by nlinarith [mul_pos h0 (sub_pos.2 h2)]), fun z g Y Y' hg hY hY' => ?_⟩
  set W : ℕ → ℝ → ℝ := fun j x => Y j x - Y' j x with hW
  have hWm : ∀ j, MemLp (W j) 2 := fun j => (hY j).sub (hY' j)
  have hLL : ∀ {F : ℕ → ℝ → ℝ}, (∀ j, MemLp (F j) 2) → ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ (J:ℕ∞) → LL (F i) :=
    fun hF i _ _ => LL.of_memLp (by norm_num) (hF i)
  have key : ∀ j ∈ Finset.range J, ∫ x, (Phi α z J lam g Y (j+1) x - Phi α z J lam g Y' (j+1) x) ^ 2 ≤
      (∫ x, W (j+1) x ^ 2) - 2 * lam * (∫ x, W (j+1) x * BK α J W (j+1) x) + lam ^ 2 * ∫ x, BK α J W (j+1) x ^ 2 :=
    fun j hj => by
      have a1 : 1 ≤ j + 1 := by omega
      have a2 : j + 1 ≤ J := Finset.mem_range.1 hj
      have b := BK_mem h hWm a1 a2
      have i1 := (hWm (j+1)).integrable_sq
      have i2 : Integrable fun x => W (j+1) x * BK α J W (j+1) x := (hWm (j+1)).integrable_mul b
      have i3 := b.integrable_sq
      calc ∫ x, (Phi α z J lam g Y (j+1) x - Phi α z J lam g Y' (j+1) x) ^ 2 ≤
            ∫ x, (W (j+1) x ^ 2 - 2 * lam * (W (j+1) x * BK α J W (j+1) x) + lam ^ 2 * BK α J W (j+1) x ^ 2) := by
            refine integral_mono (((Phi_mem h hg hY h0 a1 a2).sub (Phi_mem h hg hY' h0 a1 a2)).integrable_sq)
              ((i1.sub (i2.const_mul (2 * lam))).add (i3.const_mul (lam ^ 2))) fun x => ?_
            have e := KP_sub_LL h.isLen (hLL hY) (hLL hY') a1 (by exact_mod_cast a2) x
            have e2 : (Y (j+1) x - lam * BK α J Y (j+1) x + lam * g (j+1) x) -
                (Y' (j+1) x - lam * BK α J Y' (j+1) x + lam * g (j+1) x) = W (j+1) x - lam * BK α J W (j+1) x := by
              have e3 : BK α J W (j+1) x = BK α J Y (j+1) x - BK α J Y' (j+1) x := by
                unfold BK
                change (Y (j+1) x - Y' (j+1) x) / mr α (j+1) - KP α J (fun k y => Y k y - Y' k y) (j+1) x = _
                rw [e]; ring
              rw [e3]; change _ = (Y (j+1) x - Y' (j+1) x) - _; ring
            have h3 := sq_le_sq.2 (res_nonexp α z a1 h0 (Y (j+1) x - lam * BK α J Y (j+1) x + lam * g (j+1) x)
              (Y' (j+1) x - lam * BK α J Y' (j+1) x + lam * g (j+1) x))
            rw [e2] at h3
            refine h3.trans (le_of_eq ?_)
            ring
        _ = _ := by
            have i12 : Integrable fun x => W (j+1) x ^ 2 - 2 * lam * (W (j+1) x * BK α J W (j+1) x) :=
              i1.sub (i2.const_mul (2 * lam))
            rw [integral_add i12 (i3.const_mul (lam ^ 2)),
              integral_sub i1 (i2.const_mul (2 * lam)), integral_const_mul, integral_const_mul]
  have h3 : sqs J (fun j x => Phi α z J lam g Y j x - Phi α z J lam g Y' j x) ≤
      sqs J W - 2 * lam * pBK α J W + lam ^ 2 * sqs J (BK α J W) := by
    refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  have h4 := mul_le_mul_of_nonneg_left (hc W hWm) (show 0 ≤ 2 * lam by linarith)
  have h5 := mul_le_mul_of_nonneg_left (hM W hWm) (sq_nonneg lam)
  have h6 := mul_le_mul_of_nonneg_right (le_max_right 0 (1 - lam * (2 * c₀ - lam * M ^ 2))) (sqs_nonneg J W)
  have h7 : (1 - lam * (2 * c₀ - lam * M ^ 2)) * sqs J W =
      sqs J W - 2 * lam * (c₀ * sqs J W) + lam ^ 2 * (M ^ 2 * sqs J W) := by ring
  linarith

/-- The hypotheses of the contraction hold with c₀ = 1/(2J²) and some M. -/
theorem contraction_constants (h : Complete α J) : ∃ c₀ M : ℝ, 0 < c₀ ∧ 0 < M ∧
    (∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) → c₀ * sqs J Y ≤ pBK α J Y) ∧
      ∀ Y : ℕ → ℝ → ℝ, (∀ j, MemLp (Y j) 2) → sqs J (BK α J Y) ≤ M ^ 2 * sqs J Y := by
  obtain ⟨M, h1, h2⟩ := BK_bound h
  have hJ : (0:ℝ) < J := by exact_mod_cast h.one_le
  exact ⟨1 / (2 * (J:ℝ) ^ 2), M, by positivity, h1, fun Y hY => pBK_ge h hY, h2⟩

/-- **The fixed points of the map are the solutions of (4.22)** (08_easyplane.tex:114-119): with Y_j = h_j(l_j) - h_j⁰ in the rows
of the table, Y is fixed at the point x of row j exactly if l_j - l_j⁰ = g_j + (𝒦Y)_j there. -/
theorem Phi_fixed {lam : ℝ} (h0 : 0 < lam) {l : ℕ → ℝ → ℝ} {j : ℕ} (hj : 1 ≤ j) (x : ℝ)
    (hY : Y j x = hP α z j (l j x) - (row α j).refH z) :
    Phi α z J lam g Y j x = Y j x ↔ l j x - lP0 α z j = g j x + KP α J Y j x := by
  have h1 := Aj_hP α z hj (l j x)
  rw [← hY] at h1
  have h2 : -(row α j).refH z < Y j x := by rw [hY]; linarith [(hP_gt α z j (l j x)).1]
  set s := Y j x - lam * BK α J Y j x + lam * g j x with hs
  have h3 : Y j x + lam * Aj α z j (Y j x) = s ↔ l j x - lP0 α z j = g j x + KP α J Y j x := by
    have e : (Y j x + lam * Aj α z j (Y j x)) - s = lam * ((l j x - lP0 α z j) - (g j x + KP α J Y j x)) := by
      rw [h1, hs]; unfold BK; ring
    rw [← sub_eq_zero, e, mul_eq_zero, or_iff_right h0.ne', sub_eq_zero]
  rw [← h3]
  obtain ⟨⟨-, h4⟩, h5, -⟩ := res_spec α z hj h0 s
  constructor
  · intro h6
    change res α z j lam s = Y j x at h6
    rw [h6] at h4; exact h4
  · intro h6; exact (h5 _ h2 h6).symm

#print axioms pBK_ge
#print axioms BK_bound
#print axioms Phi_contracts
#print axioms contraction_constants
#print axioms Phi_fixed
end XXZ.AnnalsGibbs.TBA.Plane
end
