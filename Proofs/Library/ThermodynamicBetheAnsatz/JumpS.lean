import AnnalsGibbs.ClaudeTBAJump
import AnnalsGibbs.ClaudeTBAScatD
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
The recursion (4.35) summed along an infinite table.  For the edge at the offset s from π let the first
closer edges on the two sides cut off the lengths u_r, v_r of row r.  The combination
sinh(k(s-πA_r)) X_u + sinh(k(s-πc_r)) X_v - sinh(k(s-π(A_r+c_r))) X_D of (5.28) equals
(sinh(k(π-s)) X_{D_1} + 2 Σ_{j<r} σ_j ρ̂_j sinh(k(s-πA_j))), and X_{D_1} = 2 Σ_j σ_j S_{A_j} ρ̂_j.
The sine coefficients of this function of s are 2k/(n²+k²) Σ_j σ_j ρ̂_j sin(nπA_j).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-- X_{D_1} = 2 Σ_j σ_j S_{A_j} ρ̂_j, from (7.5) for the first species. -/
theorem Competitor.first_row (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) (k : ℝ) :
    HasSum (fun j => (((row α (j+1)).σ * Sh (row α (j+1)).A k : ℝ) : ℂ) * ft (ρ (j+1)) k)
      (XD α k (Fh ⊤ T ρ τ k) 1 / 2) := by
  have hc := Ch_ne α k
  have cB : ∀ j, CI (BR α (j+1) 1) := fun j => ci_BR hL (by omega) le_top le_rfl le_top
  have iρ : ∀ j, Integrable (ρ (j+1)) := fun j => C.int_ρ (j+1) (by omega) le_top
  obtain ⟨a1, a2, -⟩ := C.summable_D hL le_rfl
  have iF : ∀ j, Integrable fun x : ℝ => Complex.exp (k * x * Complex.I) * (conv (BR α (j+1) 1) (ρ (j+1)) x : ℂ) :=
    fun j => ft_int (a1 j) k
  have h1 := hasSum_integral_of_summable_integral_norm iF (by
    refine a2.congr fun j => integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (k * x * Complex.I : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul])
  have h2 : ∀ᵐ x : ℝ, T 1 x = Tst α ⊤ (holes ⊤ T ρ τ) 1 x := C.eq 1 le_rfl le_top
  have h3 : ∫ x : ℝ, ∑' j, Complex.exp (k * x * Complex.I) * (conv (BR α (j+1) 1) (ρ (j+1)) x : ℂ) =
      ((Sh (1-α) k : ℝ) : ℂ) - ft (T 1) k := by
    have iT := C.int_T 1 le_rfl le_top
    have hy : |1 - α| < 1 := by rw [abs_lt]; constructor <;> linarith [hL.pos, hL.le_half]
    have iK := (ci_KK hy.le).int
    have e : ∀ᵐ x : ℝ, ∑' j, Complex.exp (k * x * Complex.I) * (conv (BR α (j+1) 1) (ρ (j+1)) x : ℂ) =
        Complex.exp (k * x * Complex.I) * ((KK (1-α) x - T 1 x : ℝ) : ℂ) := by
      filter_upwards [h2] with x hx
      have h4 := C.hasSum_D hL le_rfl le_top x
      have e1 : termD α ⊤ ρ τ 1 x = fun j => conv (BR α (j+1) 1) (ρ (j+1)) x := by
        unfold termD; rw [spc_top]
      rw [e1, ← hx, Species.a_eq] at h4
      have h5 : (Species.U 1).sg α * KK ((Species.U 1).wid α) x - (row α 1).σ * T 1 x = KK (1-α) x - T 1 x := by
        change 1 * KK (1-α) x - 1 * T 1 x = _; ring
      rw [h5] at h4
      have h6 : HasSum (fun j => ((conv (BR α (j+1) 1) (ρ (j+1)) x : ℝ) : ℂ)) ((KK (1-α) x - T 1 x : ℝ) : ℂ) := by
        exact_mod_cast h4
      exact (h6.mul_left _).tsum_eq
    rw [integral_congr_ae e]
    have h7 := integral_sub (ft_int iK k) (ft_int iT k)
    have h8 := ft_KK hy k
    unfold ft at h8 ⊢
    rw [h8] at h7
    rw [← h7]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    beta_reduce; push_cast; ring
  rw [h3] at h1
  have h4 : ∀ j, ∫ x : ℝ, Complex.exp (k * x * Complex.I) * (conv (BR α (j+1) 1) (ρ (j+1)) x : ℂ) =
      (((row α (j+1)).σ * Sh (row α (j+1)).A k : ℝ) : ℂ) * ft (ρ (j+1)) k * (2 * Ch α k) - if j = 0 then ft (ρ 1) k else 0 := by
    intro j
    have h5 : ft (conv (BR α (j+1) 1) (ρ (j+1))) k = ft (BR α (j+1) 1) k * ft (ρ (j+1)) k := ft_conv (cB j).int (iρ j) k
    have h6 := ft_BR hL (show 1 ≤ 1 by omega) le_top (show 1 ≤ j+1 by omega) le_top k
    have h7 : Mh α k (j+1) 1 = 2 * Ch α k * ((row α (j+1)).σ * Sh (row α (j+1)).A k) := by
      unfold Mh
      by_cases hj : j + 1 ≤ 1
      · have : j = 0 := by omega
        subst this
        rw [ite_eq_left hj, Gh_one]; rfl
      · rw [ite_eq_right hj, Gh_one]; rfl
    refine h5.trans ?_
    rw [h6, h7]
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left rfl, ite_eq_left rfl]
      have : (row α 1).σ = 1 := rfl
      simp only [zero_add, this]
      push_cast; ring
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
      push_cast; ring
  have h5 : HasSum (fun j : ℕ => if j = 0 then ft (ρ 1) k else 0) (ft (ρ 1) k) := hasSum_ite_eq 0 _
  have h6 := h1.add h5
  simp only [h4, sub_add_cancel] at h6
  have h7 : ((Sh (1-α) k : ℝ) : ℂ) - ft (T 1) k + ft (ρ 1) k = XD α k (Fh ⊤ T ρ τ k) 1 / 2 * (2 * Ch α k) := by
    have e1 : ft (holes ⊤ T ρ τ 1) k = ft (T 1) k - ft (ρ 1) k := by
      have e2 : holes ⊤ T ρ τ 1 = fun x => T 1 x - ρ 1 x := by
        funext x; unfold holes; rw [ite_eq_right (ENat.natCast_ne_top 1), add_zero]
      rw [e2]
      have h8 := integral_sub (ft_int (C.int_T 1 le_rfl le_top) k) (ft_int (C.int_ρ 1 le_rfl le_top) k)
      unfold ft
      rw [← h8]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      beta_reduce; push_cast; ring
    have e3 : XD α k (Fh ⊤ T ρ τ k) 1 = ((Ch (1-2*α) k : ℝ) : ℂ) * (((Sh α k : ℝ) : ℂ) / ((Ch α k : ℝ) : ℂ)) -
        ft (holes ⊤ T ρ τ 1) k / ((Ch α k : ℝ) : ℂ) + ((Sh (1-2*α) k : ℝ) : ℂ) := by
      have hR : Rb α k (Fh ⊤ T ρ τ k) 1 = Sh α k / Ch α k := by simp [Rb]
      have hd : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
      unfold XD fD
      rw [hR, hd, Fh_of _ _ _ _ _ le_rfl]
      change _ - ((1:ℝ):ℂ) * _ / ((Ch α k : ℝ):ℂ) + ((1:ℝ):ℂ) * _ = _
      push_cast; ring
    have e4 := Sh_addition (1-2*α) α k
    rw [show 1 - 2*α + α = 1 - α by ring] at e4
    rw [e3, e1, e4]
    push_cast
    field_simp
    ring
  rw [h7] at h6
  have h8 := h6.mul_right (2 * (Ch α k : ℂ))⁻¹
  have h9 : (2 * (Ch α k : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero hc
  rw [mul_assoc, mul_inv_cancel₀ h9, mul_one] at h8
  refine h8.congr_fun fun j => ?_
  rw [mul_assoc, mul_inv_cancel₀ h9, mul_one]

/-- The combination of the three X in (5.28) at row r, at the offset s. -/
def comb (α : ℝ) (F : ℕ → ℂ) (k s : ℝ) (r : ℕ) : ℂ :=
  Real.sinh (k * (s - π * (row α r).A)) * XU α k F r + Real.sinh (k * (s - π * (row α r).c)) * XV α k F r -
    Real.sinh (k * (s - π * ((row α r).A + (row α r).c))) * XD α k F r

/-- The combination of row r in terms of the densities of the earlier rows. -/
theorem Competitor.comb_eq {N : ℕ∞} (hL : IsLen α N) (C : Competitor α N T ρ τ) (k s : ℝ) : ∀ r : ℕ, ((r+1:ℕ):ℕ∞) ≤ N →
    comb α (Fh N T ρ τ k) k s (r+1) = Real.sinh (k * (π - s)) * XD α k (Fh N T ρ τ k) 1 +
      2 * ∑ j ∈ Finset.range r, (((row α (j+1)).σ * Real.sinh (k * (s - π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k
  | 0 => fun _ => by
    have h1 := X_one (α := α) k (Fh N T ρ τ k)
    unfold comb
    rw [zero_add, h1.1, h1.2, Finset.sum_range_zero]
    have e : (row α 1).A + (row α 1).c = 1 := by change 1 - α + α = 1; ring
    rw [e, show k * (s - π * 1) = -(k * (π - s)) by ring, Real.sinh_neg]
    push_cast; ring
  | r+1 => fun hN => by
    have hN' : ((r+1:ℕ):ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (r+1)) hN
    have ih := C.comb_eq hL k s r hN'.le
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ← ih]
    set F := Fh N T ρ τ k with hF
    have hj := C.jump_row hL k (show 1 ≤ r+1 by omega) hN'
    rw [← hF] at hj
    have hX := X_next (α := α) k F (show 1 ≤ r+1 by omega)
    have e : row α (r+1+1) = (row α (r+1)).next := rfl
    have h1 : comb α F k s (r+1+1) = Real.sinh (k * (s - π * (row α (r+1)).d)) * XD α k F (r+1) +
        Real.sinh (k * (s - π * (row α (r+1)).c)) * XV α k F (r+1) -
        Real.sinh (k * (s - π * (row α (r+1)).A)) * XD α k F (r+1+1) := by
      unfold comb
      by_cases hs : (row α (r+1)).d < (row α (r+1)).c
      · rw [ite_eq_left hs] at hX
        have hX1 := congrArg Prod.fst hX
        have hX2 := congrArg Prod.snd hX
        simp only at hX1 hX2
        rw [hX1, hX2, e, Step.next_sw _ hs]
        have e2 : (row α (r+1)).c + (row α (r+1)).d = (row α (r+1)).A := by unfold Step.d; ring
        simp only [e2]
        ring
      · rw [ite_eq_right hs] at hX
        have hX1 := congrArg Prod.fst hX
        have hX2 := congrArg Prod.snd hX
        simp only at hX1 hX2
        rw [hX1, hX2, e, Step.next_not _ hs]
        have e2 : (row α (r+1)).d + (row α (r+1)).c = (row α (r+1)).A := by unfold Step.d; ring
        simp only [e2]
    rw [h1]
    unfold comb
    have h2 : Real.sinh (k * (s - π * (row α (r+1)).d)) + Real.sinh (k * (s - π * ((row α (r+1)).A + (row α (r+1)).c))) =
        2 * Ch (row α (r+1)).c k * Real.sinh (k * (s - π * (row α (r+1)).A)) := by
      unfold Ch Step.d
      rw [show k * (s - π * ((row α (r+1)).A - (row α (r+1)).c)) = k * (s - π * (row α (r+1)).A) + π * (row α (r+1)).c * k by ring,
        show k * (s - π * ((row α (r+1)).A + (row α (r+1)).c)) = k * (s - π * (row α (r+1)).A) - π * (row α (r+1)).c * k by ring,
        Real.sinh_add, Real.sinh_sub]
      ring
    have h3 := congrArg (fun y : ℝ => (y : ℂ)) h2
    beta_reduce at h3
    push_cast at h3 hj ⊢
    linear_combination XD α k F (r+1) * h3 + Complex.sinh (k * (s - π * (row α (r+1)).A)) * hj

/-! ### Closed form and sine coefficients -/

theorem A_pred (α : ℝ) {r : ℕ} (h1 : 1 ≤ r) : (row α (r+1)).A + (row α (r+1)).c = (row α r).A := by
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  have e : row α (n+1+1) = (row α (n+1)).next := rfl
  rw [e]
  by_cases hs : (row α (n+1)).d < (row α (n+1)).c
  · rw [Step.next_sw _ hs]; change (row α (n+1)).c + (row α (n+1)).d = _; unfold Step.d; ring
  · rw [Step.next_not _ hs]; change (row α (n+1)).d + (row α (n+1)).c = _; unfold Step.d; ring

/-- The summand of row j+1: σ_j ρ̂_j sinh(k(s-πA_j)) for s < πA_j. -/
def tailT (α : ℝ) (ρ : ℕ → ℝ → ℝ) (k s : ℝ) (j : ℕ) : ℂ :=
  if s < π * (row α (j+1)).A then
    (((row α (j+1)).σ * Real.sinh (k * (s - π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k else 0

/-- sinh(k(π-s)) X_{D_1} + 2 Σ_{πA_j > s} σ_j ρ̂_j sinh(k(s-πA_j)). -/
def gS (α : ℝ) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (k s : ℝ) : ℂ :=
  Real.sinh (k * (π - s)) * XD α k (Fh ⊤ T ρ τ k) 1 + 2 * ∑' j, tailT α ρ k s j

theorem Competitor.comb_tail (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) (k : ℝ) {s : ℝ} {r : ℕ}
    (h1 : π * (row α (r+1)).A < s) (h2 : s < π * ((row α (r+1)).A + (row α (r+1)).c)) :
    comb α (Fh ⊤ T ρ τ k) k s (r+1) = gS α T ρ τ k s := by
  have hπ := Real.pi_pos
  rw [C.comb_eq hL k s r le_top]
  unfold gS
  congr 2
  rw [tsum_eq_sum (s := Finset.range r)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.1 hj
    unfold tailT
    rw [ite_eq_left]
    refine h2.trans_le (mul_le_mul_of_nonneg_left ?_ hπ.le)
    rw [A_pred α (show 1 ≤ r by omega)]
    rcases (show j + 1 ≤ r by omega).eq_or_lt with h3 | h3
    · rw [h3]
    · exact (hL.A_strict (by omega) h3 le_top).le
  · intro j hj
    have hj' : r ≤ j := by simpa using hj
    unfold tailT
    rw [ite_eq_right]
    rw [not_lt]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hπ.le) h1.le
    rcases hj'.eq_or_lt with h3 | h3
    · rw [h3]
    · exact (hL.A_strict (by omega) (show r + 1 < j + 1 by omega) le_top).le

theorem sine_int (n k B : ℝ) (h : n^2 + k^2 ≠ 0) :
    ∫ s in (0:ℝ)..B, Real.sin (n * s) * Real.sinh (k * (s - B)) =
      -((n * Real.sinh (k * B) - k * Real.sin (n * B)) / (n^2 + k^2)) := by
  have hd : ∀ s ∈ uIcc (0:ℝ) B, HasDerivAt (fun s => (k * Real.sin (n * s) * Real.cosh (k * (s - B)) -
      n * Real.cos (n * s) * Real.sinh (k * (s - B))) / (n^2 + k^2)) (Real.sin (n * s) * Real.sinh (k * (s - B))) s := by
    intro s _
    have a1 : HasDerivAt (fun s : ℝ => n * s) n s := by simpa using (hasDerivAt_id s).const_mul n
    have a2 : HasDerivAt (fun s : ℝ => k * (s - B)) k s := by simpa using ((hasDerivAt_id s).sub_const B).const_mul k
    have h1 := ((a1.sin.const_mul k).mul a2.cosh).sub ((a1.cos.const_mul n).mul a2.sinh)
    have h2 := h1.div_const (n^2 + k^2)
    refine h2.congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self, mul_zero, Real.sinh_zero, Real.cosh_zero, Real.sin_zero, Real.cos_zero, zero_sub, mul_neg,
    Real.sinh_neg]
  field_simp
  ring

/-- The sine coefficient of one row. -/
theorem tailT_int (α : ℝ) (ρ : ℕ → ℝ → ℝ) (n k : ℝ) (h : n^2 + k^2 ≠ 0) (j : ℕ) (h0 : 0 ≤ (row α (j+1)).A)
    (h1 : (row α (j+1)).A ≤ 1) :
    ∫ s in (0:ℝ)..π, (Real.sin (n * s) : ℂ) * tailT α ρ k s j =
      (((row α (j+1)).σ * -((n * Real.sinh (k * (π * (row α (j+1)).A)) - k * Real.sin (n * (π * (row α (j+1)).A))) /
        (n^2 + k^2)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
  have hπ := Real.pi_pos
  set A := (row α (j+1)).A with hA
  set σ := (row α (j+1)).σ with hσ
  have hAπ : π * A ≤ π := by nlinarith
  have hA0 : 0 ≤ π * A := by positivity
  rw [intervalIntegral.integral_of_le hπ.le]
  have e : ∀ s : ℝ, (Real.sin (n * s) : ℂ) * tailT α ρ k s j = (Iio (π * A)).indicator
      (fun s => ((Real.sin (n * s) * Real.sinh (k * (s - π * A)) : ℝ) : ℂ) * ((σ : ℂ) * ft (ρ (j+1)) k)) s := by
    intro s
    unfold tailT
    by_cases hs : s < π * A
    · rw [ite_eq_left hs, indicator_of_mem (show s ∈ Iio (π * A) from hs)]
      push_cast; ring
    · rw [ite_eq_right hs, indicator_of_notMem (show s ∉ Iio (π * A) from hs), mul_zero]
  rw [integral_congr_ae (Eventually.of_forall e), setIntegral_indicator measurableSet_Iio]
  have e2 : Ioc 0 π ∩ Iio (π * A) = Ioo 0 (π * A) := by
    ext s; simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨a, b.le.trans hAπ⟩, b⟩
  rw [e2, integral_mul_const, integral_complex_ofReal, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hA0, sine_int n k _ h]
  push_cast; ring

/-- The sine coefficients: ∫₀^π sin(ns) gS(k,s) ds = 2k/(n²+k²) Σ_j σ_j ρ̂_j sin(nπA_j). -/
theorem Competitor.gS_sine (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) (n : ℤ) {k : ℝ} (hk : k ≠ 0) :
    IntervalIntegrable (fun s => (Real.sin (n * s) : ℂ) * gS α T ρ τ k s) volume 0 π ∧
    ∃ S : ℂ, HasSum (fun j => (((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k) S ∧
      ∫ s in (0:ℝ)..π, (Real.sin (n * s) : ℂ) * gS α T ρ τ k s = ((2 * k / ((n:ℝ)^2 + k^2) : ℝ) : ℂ) * S := by
  have hπ := Real.pi_pos
  have hn2 : ((n:ℝ)^2 + k^2) ≠ 0 := by positivity
  have hA : ∀ j : ℕ, 0 ≤ (row α (j+1)).A ∧ (row α (j+1)).A ≤ 1 := fun j => by
    have hI := (hL.adm (show 1 ≤ j+1 by omega) le_top).inv (j+1) le_rfl
    exact ⟨(hI.c_pos.trans_le hI.c_le).le, (hL.A_lt (show 1 ≤ j+1 by omega) le_top).le⟩
  have hρ : ∀ j, ‖ft (ρ (j+1)) k‖ ≤ ∫ x, ρ (j+1) x := fun j => by
    rw [← C.abs_ρ (show 1 ≤ j+1 by omega) le_top]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    beta_reduce
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show (k * x * Complex.I : ℂ) = ((k * x : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hσ : ∀ j, |(row α (j+1)).σ| = 1 := fun j => by
    rcases sg_cases α (j+1) with h | h <;> rw [h] <;> norm_num
  have hs1 : Summable fun j => (((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
    refine Summable.of_norm_bounded (C.summable_mass hL) fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hρ j)
  -- the bound of the summands
  have hb : ∀ j, ∀ s ∈ Ioc (0:ℝ) π, ‖tailT α ρ k s j‖ ≤ Real.sinh (|k| * π) * ∫ x, ρ (j+1) x := by
    intro j s hs
    have hsh : 0 ≤ Real.sinh (|k| * π) := Real.sinh_nonneg_iff.2 (by positivity)
    have hm := (norm_nonneg _).trans (hρ j)
    unfold tailT
    split_ifs with h
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, hσ, one_mul, Real.abs_sinh]
      refine mul_le_mul (Real.sinh_le_sinh.2 ?_) (hρ j) (norm_nonneg _) hsh
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rw [abs_le]
      constructor <;> nlinarith [hs.1, (hA j).1, (hA j).2]
    · rw [norm_zero]; exact mul_nonneg hsh hm
  have hm : ∀ j, AEStronglyMeasurable (fun s => (Real.sin (n * s) : ℂ) * tailT α ρ k s j) (volume.restrict (Ioc 0 π)) := by
    intro j
    refine Measurable.aestronglyMeasurable ?_
    refine Measurable.mul (by fun_prop) ?_
    unfold tailT
    exact Measurable.ite measurableSet_Iio (Measurable.mul_const (by fun_prop) _) measurable_const
  have hb' : ∀ j, ∀ᵐ s ∂(volume.restrict (Ioc 0 π)), ‖(Real.sin (n * s) : ℂ) * tailT α ρ k s j‖ ≤ Real.sinh (|k| * π) * ∫ x, ρ (j+1) x := by
    intro j
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans (hb j s hs)
  have hi : ∀ j, Integrable (fun s => (Real.sin (n * s) : ℂ) * tailT α ρ k s j) (volume.restrict (Ioc 0 π)) := fun j =>
    (integrable_const _).mono' (hm j) (hb' j)
  have hsum := (C.summable_mass hL).mul_left (Real.sinh (|k| * π))
  have h2 := hasSum_integral_of_summable_integral_norm hi (by
    refine Summable.of_nonneg_of_le (fun j => integral_nonneg fun _ => norm_nonneg _) (fun j => ?_) (hsum.mul_right π)
    refine (integral_mono_ae (hi j).norm (integrable_const _) (hb' j)).trans (le_of_eq ?_)
    rw [integral_const, measureReal_def, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc,
      sub_zero, ENNReal.toReal_ofReal hπ.le, smul_eq_mul, mul_comm])
  have e3 : ∀ᵐ s ∂(volume.restrict (Ioc 0 π)), ∑' j, (Real.sin (n * s) : ℂ) * tailT α ρ k s j =
      (Real.sin (n * s) : ℂ) * ∑' j, tailT α ρ k s j := Eventually.of_forall fun s => tsum_mul_left
  have hi2 : Integrable (fun s => ∑' j, (Real.sin (n * s) : ℂ) * tailT α ρ k s j) (volume.restrict (Ioc 0 π)) := by
    refine (integrable_const (∑' j, Real.sinh (|k| * π) * ∫ x, ρ (j+1) x)).mono' ?_ ?_
    · exact AEStronglyMeasurable.tsum hm
    · filter_upwards [ae_all_iff.2 hb'] with s hs
      exact tsum_of_norm_bounded hsum.hasSum hs
  obtain ⟨X1, hX1⟩ : ∃ X1, X1 = XD α k (Fh ⊤ T ρ τ k) 1 := ⟨_, rfl⟩
  have i1 : IntervalIntegrable (fun s => (Real.sin (n * s) : ℂ) * ((Real.sinh (k * (π - s)) : ℂ) * X1)) volume 0 π :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have i2 : IntervalIntegrable (fun s => (Real.sin (n * s) : ℂ) * ∑' j, tailT α ρ k s j) volume 0 π := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hπ.le]
    exact hi2.congr e3
  have e4 : (fun s => (Real.sin (n * s) : ℂ) * gS α T ρ τ k s) = fun s =>
      (Real.sin (n * s) : ℂ) * ((Real.sinh (k * (π - s)) : ℂ) * X1) + 2 * ((Real.sin (n * s) : ℂ) * ∑' j, tailT α ρ k s j) := by
    funext s; unfold gS; rw [hX1]; ring
  refine ⟨by rw [e4]; exact i1.add (i2.const_mul 2), _, hs1.hasSum, ?_⟩
  rw [e4, intervalIntegral.integral_add i1 (i2.const_mul 2), intervalIntegral.integral_const_mul]
  have h3 : ∫ s in (0:ℝ)..π, (Real.sin (n * s) : ℂ) * ((Real.sinh (k * (π - s)) : ℂ) * X1) =
      ((n * Real.sinh (k * π) / ((n:ℝ)^2 + k^2) : ℝ) : ℂ) * X1 := by
    have e5 : ∀ s : ℝ, (Real.sin (n * s) : ℂ) * ((Real.sinh (k * (π - s)) : ℂ) * X1) =
        ((Real.sin (n * s) * Real.sinh (k * (s - π)) : ℝ) : ℂ) * -X1 := by
      intro s
      rw [show k * (s - π) = -(k * (π - s)) by ring, Real.sinh_neg]
      push_cast; ring
    simp only [e5]
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal, sine_int n k π hn2, Real.sin_int_mul_pi]
    push_cast; ring
  have h4 : ∫ s in (0:ℝ)..π, (Real.sin (n * s) : ℂ) * ∑' j, tailT α ρ k s j =
      ∑' j, (((row α (j+1)).σ * -((n * Real.sinh (k * (π * (row α (j+1)).A)) - k * Real.sin (n * (π * (row α (j+1)).A))) /
        ((n:ℝ)^2 + k^2)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
    rw [intervalIntegral.integral_of_le hπ.le, ← integral_congr_ae e3, ← h2.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [← intervalIntegral.integral_of_le hπ.le]
    exact tailT_int α ρ n k hn2 j (hA j).1 (hA j).2
  have h5 := C.first_row hL k
  have h6 := h5.mul_left ((n * Real.sinh (k * π) / ((n:ℝ)^2 + k^2) : ℝ) : ℂ)
  have h7 := (hs1.hasSum.mul_left ((k / ((n:ℝ)^2 + k^2) : ℝ) : ℂ)).sub h6
  have h8 : (fun j => ((k / ((n:ℝ)^2 + k^2) : ℝ) : ℂ) * ((((row α (j+1)).σ * Real.sin (n * (π * (row α (j+1)).A)) : ℝ) : ℂ) *
      ft (ρ (j+1)) k) - ((n * Real.sinh (k * π) / ((n:ℝ)^2 + k^2) : ℝ) : ℂ) *
        ((((row α (j+1)).σ * Sh (row α (j+1)).A k : ℝ) : ℂ) * ft (ρ (j+1)) k)) = fun j =>
      (((row α (j+1)).σ * -((n * Real.sinh (k * (π * (row α (j+1)).A)) - k * Real.sin (n * (π * (row α (j+1)).A))) /
        ((n:ℝ)^2 + k^2)) : ℝ) : ℂ) * ft (ρ (j+1)) k := by
    funext j
    have h9 := sinh_mul_Sh (row α (j+1)).A k
    have h10 : Real.sinh (k * (π * (row α (j+1)).A)) = Real.sinh (k * π) * Sh (row α (j+1)).A k := by
      rw [show k * (π * (row α (j+1)).A) = π * (row α (j+1)).A * k by ring, ← h9, mul_comm k π]
    rw [h10]
    push_cast; ring
  rw [h8] at h7
  rw [h3, h4, h7.tsum_eq, ← hX1]
  push_cast; ring

#print axioms Competitor.first_row
#print axioms Competitor.comb_eq
#print axioms Competitor.comb_tail
#print axioms Competitor.gS_sine
end XXZ.AnnalsGibbs.TBA.Plane
end
