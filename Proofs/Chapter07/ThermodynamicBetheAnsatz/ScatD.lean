import AnnalsGibbs.ClaudeTBACoup
import AnnalsGibbs.ClaudeTBAPlaneTop

/-!
Decay of the kernels B_ij for fixed i, (7.15), and the density equation (7.5) for competitors on
finite and infinite tables.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane
open Species

/-! ### Decay of the kernels -/

/-- The constant in cosh x + cos πy ≥ κ cosh x for |y| ≤ 1 - δ. -/
def gapc (δ : ℝ) : ℝ := 1 - |Real.cos (π*δ)|

theorem gapc_pos {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1) : 0 < gapc δ := by
  unfold gapc
  have hs : 0 < Real.sin (π*δ) := Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])
  have h2 := Real.sin_sq_add_cos_sq (π*δ)
  have h3 : |Real.cos (π*δ)| < 1 := by
    rw [abs_lt]; constructor <;> nlinarith [Real.neg_one_le_cos (π*δ), Real.cos_le_one (π*δ)]
  linarith

theorem gapc_le (δ x : ℝ) {y : ℝ} (h0 : 0 < δ) (h1 : δ < 1) (hy : |y| ≤ 1 - δ) :
    gapc δ * Real.cosh x ≤ Real.cosh x + Real.cos (π*y) := by
  have h2 : Real.cos (π*(1-δ)) ≤ Real.cos (π*|y|) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith [Real.pi_pos]
    · exact mul_le_mul_of_nonneg_left hy Real.pi_pos.le
  have h3 : Real.cos (π*|y|) = Real.cos (π*y) := by
    rcases abs_choice y with h | h <;> rw [h]
    rw [mul_neg, Real.cos_neg]
  have h4 : Real.cos (π*(1-δ)) = - Real.cos (π*δ) := by
    rw [show π*(1-δ) = π - π*δ by ring, Real.cos_pi_sub]
  rw [h3, h4] at h2
  have h5 := Real.one_le_cosh x
  have h6 := le_abs_self (Real.cos (π*δ))
  have h7 := abs_nonneg (Real.cos (π*δ))
  unfold gapc
  nlinarith

/-- Paired kernels at opposite vertices vanish linearly in A. -/
theorem KK_pair {A y δ : ℝ} (hA : 0 ≤ A) (h0 : 0 < δ) (h1 : δ < 1) (h : A + |y| ≤ 1 - δ) (x : ℝ) :
    |KK (A - y) x + KK (A + y) x| ≤ 2 / gapc δ ^ 2 * A * (Real.cosh x)⁻¹ := by
  have g0 := gapc_pos h0 h1
  have hC := Real.one_le_cosh x
  have hC0 : 0 < Real.cosh x := Real.cosh_pos x
  have a1 := gapc_le δ x (y := A - y) h0 h1 ((abs_sub A y).trans (by rwa [abs_of_nonneg hA]))
  have a2 := gapc_le δ x (y := A + y) h0 h1 ((abs_add_le A y).trans (by rwa [abs_of_nonneg hA]))
  have gC : 0 < gapc δ * Real.cosh x := mul_pos g0 hC0
  have p1 := gC.trans_le a1
  have p2 := gC.trans_le a2
  have e : KK (A - y) x + KK (A + y) x = Real.sin (π*A) *
      (Real.cosh x * Real.cos (π*y) + Real.cos (π*A)) /
        (π * ((Real.cosh x + Real.cos (π*(A-y))) * (Real.cosh x + Real.cos (π*(A+y))))) := by
    unfold KK
    have hπ := Real.pi_ne_zero
    rw [div_add_div _ _ (by positivity) (by positivity), div_eq_div_iff (by positivity) (by positivity)]
    have s1 : Real.sin (π*(A-y)) = Real.sin (π*A) * Real.cos (π*y) - Real.cos (π*A) * Real.sin (π*y) := by
      rw [show π*(A-y) = π*A - π*y by ring, Real.sin_sub]
    have s2 : Real.sin (π*(A+y)) = Real.sin (π*A) * Real.cos (π*y) + Real.cos (π*A) * Real.sin (π*y) := by
      rw [show π*(A+y) = π*A + π*y by ring, Real.sin_add]
    have c1 : Real.cos (π*(A-y)) = Real.cos (π*A) * Real.cos (π*y) + Real.sin (π*A) * Real.sin (π*y) := by
      rw [show π*(A-y) = π*A - π*y by ring, Real.cos_sub]
    have c2 : Real.cos (π*(A+y)) = Real.cos (π*A) * Real.cos (π*y) - Real.sin (π*A) * Real.sin (π*y) := by
      rw [show π*(A+y) = π*A + π*y by ring, Real.cos_add]
    have t1 := Real.sin_sq_add_cos_sq (π*y)
    rw [s1, s2, c1, c2]
    generalize Real.sin (π*A) = sA
    generalize Real.cos (π*A) = cA
    generalize Real.sin (π*y) = sy at t1 ⊢
    generalize Real.cos (π*y) = cy at t1 ⊢
    generalize Real.cosh x = C
    linear_combination (4*π^2*sA*cA) * ((C + (cA*cy+sA*sy)) * (C + (cA*cy-sA*sy))) * t1
  rw [e, abs_div, abs_mul]
  have hπA : 0 ≤ π*A := mul_nonneg Real.pi_pos.le hA
  have hs : |Real.sin (π*A)| ≤ π*A := by
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hπA
      (by nlinarith [Real.pi_pos, abs_nonneg y]))]
    exact Real.sin_le hπA
  have hn : |Real.cosh x * Real.cos (π*y) + Real.cos (π*A)| ≤ 2 * Real.cosh x := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hC0]
    have := Real.abs_cos_le_one (π*y)
    have := Real.abs_cos_le_one (π*A)
    nlinarith
  have hd : 0 < π * ((Real.cosh x + Real.cos (π*(A-y))) * (Real.cosh x + Real.cos (π*(A+y)))) := by
    positivity
  rw [abs_of_pos hd]
  calc |Real.sin (π*A)| * |Real.cosh x * Real.cos (π*y) + Real.cos (π*A)| /
        (π * ((Real.cosh x + Real.cos (π*(A-y))) * (Real.cosh x + Real.cos (π*(A+y)))))
      ≤ (π*A) * (2 * Real.cosh x) / (π * ((gapc δ * Real.cosh x) * (gapc δ * Real.cosh x))) := by
        gcongr
    _ = _ := by field_simp

variable {α : ℝ} {N : ℕ∞}

theorem trap_abs_le {h : ℕ → ℝ} {m : ℕ} {M : ℝ} (hM : ∀ l, l ≤ m → |h l| ≤ M) :
    |trap h m| ≤ 2 * m * M := by
  unfold trap
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ l ∈ Finset.range m, |h l + h (l+1)| ≤ 2 * M := fun l hl => by
    have := Finset.mem_range.1 hl
    exact (abs_add_le _ _).trans (by linarith [hM l (by omega), hM (l+1) (by omega)])
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

/-- (7.15) in pointwise form: for fixed i the kernels B_ij, j > i, are bounded by C_i A_j sech x. -/
theorem BR_decay (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, i < j → (j:ℕ∞) ≤ N → ∀ x, |BR α j i x| ≤ C * (row α j).A * (Real.cosh x)⁻¹ := by
  by_cases hN : (i:ℕ∞) < N
  · have hA := hL.A_succ hi hN
    have di := hL.dataU hi hN.le
    have dn := hL.dataU (show 1 ≤ i+1 by omega) (hL.succ_le hN)
    set δ := (row α i).A - (row α (i+1)).A with hδ
    have h0 : 0 < δ := sub_pos.2 hA
    have h1 : δ < 1 := by
      have a1 : 0 < (row α (i+1)).A := dn.wid_pos
      have a2 : (row α i).A < 1 := di.wid_lt
      linarith
    have g0 := gapc_pos h0 h1
    refine ⟨(row α i).u * (2 / gapc δ ^ 2), by positivity, fun j hj hjN x => ?_⟩
    have dj := hL.dataU (show 1 ≤ j by omega) hjN
    have hAj : (row α j).A ≤ (row α (i+1)).A := by
      rcases (show i + 1 ≤ j by omega).eq_or_lt with h | h
      · rw [h]
      · exact (hL.A_strict (show 1 ≤ i+1 by omega) h hjN).le
    have hA0 : 0 < (row α j).A := dj.wid_pos
    have hv : ∀ l, l ≤ (U i).len α → |(U i).lst α l| ≤ 1 - (row α i).A := by
      intro l hl
      have b1 : (U i).wid α < 1 := di.wid_lt
      rcases Nat.eq_zero_or_pos l with rfl | h4
      · rw [di.zero, abs_of_pos (by linarith)]; exact le_rfl
      · rcases hl.eq_or_lt with rfl | h5
        · rw [di.last, abs_neg, abs_of_pos (by linarith)]; exact le_rfl
        · exact (di.inside l h4 h5).le
    rw [BR_symm]
    change |B α (U i) (U j) x| ≤ _
    rw [B_eq di dj.len_pos, abs_mul, sg_abs, one_mul]
    set f : ℕ → ℝ := fun l => KK ((U j).wid α - (U i).lst α l) x with hf
    have e1 : trap f ((U i).len α) = trap (fun l => KK ((U j).wid α + (U i).lst α l) x) ((U i).len α) := by
      rw [← trap_reflect f]
      exact trap_congr fun l hl => by simp only [hf]; rw [di.sym l hl, sub_neg_eq_add]
    have e2 : 2 * trap f ((U i).len α) = trap (fun l => KK ((U j).wid α - (U i).lst α l) x +
        KK ((U j).wid α + (U i).lst α l) x) ((U i).len α) := by
      rw [trap_add, ← e1]; ring
    have h3 := trap_abs_le (h := fun l => KK ((U j).wid α - (U i).lst α l) x +
        KK ((U j).wid α + (U i).lst α l) x) (m := (U i).len α)
      (M := 2 / gapc δ ^ 2 * (row α j).A * (Real.cosh x)⁻¹) fun l hl =>
        KK_pair (δ := δ) hA0.le h0 h1 (by
          have := hv l hl
          change (row α j).A + |(U i).lst α l| ≤ 1 - δ
          rw [hδ]; linarith) x
    rw [← e2, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h3
    have h4 : ((U i).len α : ℝ) = (row α i).u := rfl
    rw [h4] at h3
    linarith
  · exact ⟨0, le_rfl, fun j hj hjN => absurd (lt_of_lt_of_le (by exact_mod_cast hj) hjN) hN⟩

/-! ### Estimates for convolutions -/

theorem conv_comm (f g : ℝ → ℝ) (x : ℝ) : conv f g x = conv g f x := by
  unfold conv
  rw [← integral_sub_left_eq_self (fun y => f (x - y) * g y) volume x]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change f (x - (x - y)) * g (x - y) = g (x - y) * f y
  rw [sub_sub_cancel, mul_comm]

/-- ‖f * g‖_∞ ≤ ‖f‖_∞ ‖g‖₁. -/
theorem conv_sup_le {f g : ℝ → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) (hg : Integrable g) (x : ℝ) :
    |conv f g x| ≤ M * ∫ y, |g y| := by
  have h := norm_integral_le_of_norm_le (f := fun y => f (x - y) * g y) (hg.abs.const_mul M)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _))
  rw [integral_const_mul, Real.norm_eq_abs] at h
  exact h

/-- ‖f * g‖₁ ≤ ‖f‖₁ ‖g‖₁. -/
theorem conv_L1_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (conv f g) ∧ ∫ x, |conv f g x| ≤ (∫ x, |f x|) * ∫ x, |g x| := by
  have e : ∀ (f g : ℝ → ℝ) (x : ℝ), conv f g x =
      convolution g f (ContinuousLinearMap.mul ℝ ℝ) volume x := fun f g x =>
    integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
  have i1 : Integrable (conv f g) := by
    rw [funext (e f g)]; exact hg.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf
  have i2 : Integrable (conv (fun x => |f x|) (fun x => |g x|)) := by
    rw [funext (e _ _)]; exact hg.abs.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf.abs
  refine ⟨i1, ?_⟩
  have h1 : ∫ x, conv (fun x => |f x|) (fun x => |g x|) x = (∫ x, |f x|) * ∫ x, |g x| := by
    rw [funext (e _ _), integral_convolution (ContinuousLinearMap.mul ℝ ℝ) hg.abs hf.abs,
      ContinuousLinearMap.mul_apply', mul_comm]
  rw [← h1]
  refine integral_mono i1.abs i2 fun x => ?_
  unfold conv
  refine (abs_integral_le_integral_abs).trans (le_of_eq ?_)
  exact integral_congr_ae (Eventually.of_forall fun y => abs_mul _ _)

theorem integrable_sech1 : Integrable fun x : ℝ => (Real.cosh x)⁻¹ := by
  simpa using integrable_sech (c := 1) one_ne_zero

theorem integral_sech1 : ∫ x : ℝ, (Real.cosh x)⁻¹ = π := by
  simpa using integral_sech (c := 1) one_pos

/-- The norms of B_ij for j > i: ‖B_ij‖_∞ ≤ C_i A_j and ‖B_ij‖₁ ≤ π C_i A_j. -/
theorem BR_norms (hL : IsLen α N) {i : ℕ} (hi : 1 ≤ i) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ j : ℕ, i < j → (j:ℕ∞) ≤ N → (∀ x, |BR α j i x| ≤ C * (row α j).A) ∧
      ∫ x, |BR α j i x| ≤ C * (row α j).A * π := by
  obtain ⟨C, h0, hC⟩ := BR_decay hL hi
  refine ⟨C, h0, fun j hj hjN => ?_⟩
  have hA : 0 < (row α j).A := (hL.dataU (show 1 ≤ j by omega) hjN).wid_pos
  constructor
  · intro x
    refine (hC j hj hjN x).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact inv_le_one_of_one_le₀ (Real.one_le_cosh x)
  · have hiN : (i:ℕ∞) ≤ N := le_trans (by exact_mod_cast hj.le) hjN
    rw [← integral_sech1, ← integral_const_mul]
    exact integral_mono (ci_BR hL (show 1 ≤ j by omega) hjN hi hiN).int.abs
      (integrable_sech1.const_mul _) (hC j hj hjN)

/-! ### The density equation (7.5) -/

/-- T_i from the nearest-neighbour equation, defined at every point. -/
def Tst (α : ℝ) (N : ℕ∞) (H : ℕ → ℝ → ℝ) (i : ℕ) (x : ℝ) : ℝ :=
  (if i = 1 then sP α x else 0) + KPt α N H i x

theorem conv_sub_right {f g g' : ℝ → ℝ} (hf : CI f) (hg : Integrable g) (hg' : Integrable g') (x : ℝ) :
    conv f (fun y => g y - g' y) x = conv f g x - conv f g' x := by
  obtain ⟨C, hC⟩ := hf.bdd
  have b : BM fun y => f (x - y) :=
    ⟨(hf.cont.comp (by fun_prop : Continuous fun y => x - y)).measurable, C, fun y => hC _⟩
  have i1 := mul_bdd_int hg b
  have i2 := mul_bdd_int hg' b
  unfold conv
  rw [show (∫ y, f (x-y) * g y) = ∫ y, g y * f (x-y) from
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _),
    show (∫ y, f (x-y) * g' y) = ∫ y, g' y * f (x-y) from
      integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _), ← integral_sub i1 i2]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

/-- The summands of (7.5) in the retained rows: B_ij * ρ_j, and in the terminal row also
B_{i,-} * ρ_- = - B_{i,+} * ρ_-. -/
def termD (α : ℝ) (N : ℕ∞) (ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (i : ℕ) (x : ℝ) : ℕ → ℝ :=
  spc N (fun l => conv (BR α l i) (ρ l) x) (fun l => -conv (BR α l i) τ x)

variable (hL : IsLen α N) (C : Competitor α N T ρ τ) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N)
include hL C hi hi2

theorem termD_eq {j : ℕ} (hj : ((j+1:ℕ):ℕ∞) ≤ N) (x : ℝ) : termD α N ρ τ i x j =
    conv (BR α (j+1) i) (fun y => T (j+1) y - holes N T ρ τ (j+1) y) x := by
  have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj hi hi2
  unfold termD spc
  rw [ite_eq_left hj]
  by_cases h : ((j+1:ℕ):ℕ∞) = N
  · have e : (fun y => T (j+1) y - holes N T ρ τ (j+1) y) = fun y => ρ (j+1) y - τ y :=
      funext fun y => by unfold holes; rw [ite_eq_left h]; ring
    rw [ite_eq_left h, ← sub_eq_add_neg, e,
      conv_sub_right cB (C.int_ρ (j+1) (by omega) hj) (C.int_τ (j+1) h)]
  · have e : (fun y => T (j+1) y - holes N T ρ τ (j+1) y) = ρ (j+1) :=
      funext fun y => by unfold holes; rw [ite_eq_right h]; ring
    rw [ite_eq_right h, add_zero, e]

/-- (7.5) on a truncation. -/
theorem prefix_D {t : ℕ} (ht : ((t+1:ℕ):ℕ∞) ≤ N) (hit : i ≤ t ∨ ((t+1:ℕ):ℕ∞) = N) (x : ℝ) :
    ∑ j ∈ Finset.range (t+1), termD α N ρ τ i x j =
      (U i).a α x - (row α i).σ * Tst α N (holes N T ρ τ) i x -
        if ((t+1:ℕ):ℕ∞) < N then bdy α (holes N T ρ τ) (col α N i x) (t+1+1) else 0 := by
  have hH : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (holes N T ρ τ j) := fun j a b => C.int_H a b
  have h1 := green_D hL hi hi2 hH ht hit x
  have h1N : ((1:ℕ):ℕ∞) ≤ N := le_trans (by exact_mod_cast hi) hi2
  have h2 : ∀ j ∈ Finset.range (t+1), termD α N ρ τ i x j =
      conv (BR α (j+1) i) (fun y => KPt α N (holes N T ρ τ) (j+1) y - holes N T ρ τ (j+1) y) x +
        if j = 0 then conv (BR α 1 i) (sP α) x else 0 := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have cB := ci_BR hL (show 1 ≤ j+1 by omega) hj' hi hi2
    have iK := KPt_int hL hH (show 1 ≤ j+1 by omega) hj'
    have iH := hH (j+1) (by omega) hj'
    rw [C.termD_eq hL hi hi2 hj', conv_sub_right cB (C.int_T (j+1) (by omega) hj') iH,
      conv_sub_right cB iK iH]
    have e : conv (BR α (j+1) i) (T (j+1)) x = conv (BR α (j+1) i) (fun y =>
        KPt α N (holes N T ρ τ) (j+1) y - (-(if j + 1 = 1 then sP α y else 0))) x := by
      refine conv_congr_ae ?_ x
      filter_upwards [C.eq (j+1) (by omega) hj'] with y hy
      rw [hy]; ring
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · have is : Integrable fun y => -(if 0 + 1 = 1 then sP α y else 0) := by
        simpa using (den_sP hL.pos).int
      rw [conv_sub_right cB iK is, ite_eq_left rfl]
      have : conv (BR α (0+1) i) (fun y => -(if 0 + 1 = 1 then sP α y else 0)) x =
          - conv (BR α 1 i) (sP α) x := by
        rw [show (fun y => -(if 0 + 1 = 1 then sP α y else 0)) = fun y => (-1) * sP α y from
          funext fun y => by simp, conv_mul_left]
        ring
      rw [this]; ring
    · have is : Integrable fun y => -(if j + 1 = 1 then sP α y else 0) := by
        simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), neg_zero]; exact integrable_zero _ _ _
      rw [conv_sub_right cB iK is, ite_eq_right h4.ne']
      have : conv (BR α (j+1) i) (fun y => -(if j + 1 = 1 then sP α y else 0)) x = 0 := by
        simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), neg_zero]
        unfold conv; simp
      rw [this]; ring
  rw [Finset.sum_congr rfl h2, Finset.sum_add_distrib, h1,
    Finset.sum_ite_eq' (Finset.range (t+1)) 0, ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t)),
    conv_comm, B_first hL hi hi2]
  unfold Tst
  by_cases h5 : i = 1
  · subst h5
    have h6 : (row α 1).σ = 1 := rfl
    rw [ite_eq_left rfl, h6]; ring
  · rw [ite_eq_right h5]; ring

end Competitor

/-! ### The full sums -/

theorem BR_bdd (hL : IsLen α N) {i j : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N) (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) : ∃ C, 0 ≤ C ∧ ∀ x, |BR α j i x| ≤ C := by
  obtain ⟨C, hC⟩ := (ci_BR hL h1 h2 hi hi2).bdd
  exact ⟨C, (abs_nonneg _).trans (hC 0), hC⟩

/-- Σ_j C_j r_j converges for summable r ≥ 0 if C_j is bounded for large j. -/
theorem summable_tail {f r : ℕ → ℝ} (hr : Summable r) {C : ℝ} {i : ℕ}
    (h : ∀ j, i ≤ j → |f j| ≤ C * r j) : Summable f :=
  Summable.of_norm_bounded_eventually_nat (hr.mul_left C)
    ((eventually_ge_atTop i).mono fun j hj => by rw [Real.norm_eq_abs]; exact h j hj)

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem summable_mass (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) :
    Summable fun j => ∫ x, ρ (j+1) x := by
  refine Summable.of_nonneg_of_le (fun j => C.ρ_nonneg (by omega) le_top) (fun j => ?_)
    (C.hasSum_nu hL).summable
  have h1 : (1:ℝ) ≤ (row α (j+1)).u := by exact_mod_cast u_pos α (j+1) (by omega)
  exact le_mul_of_one_le_left (C.ρ_nonneg (by omega) le_top) h1

theorem abs_ρ (C : Competitor α N T ρ τ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ∫ x, |ρ j x| = ∫ x, ρ j x := by
  refine integral_congr_ae ?_
  filter_upwards [C.ρ_mem j h1 h2] with x hx
  exact abs_of_nonneg hx.1

/-- (7.5): the sum over species converges to a_i - σ_i T_i at every point. -/
theorem hasSum_D (hL : IsLen α N) (C : Competitor α N T ρ τ) {i : ℕ} (hi : 1 ≤ i) (hi2 : (i:ℕ∞) ≤ N)
    (x : ℝ) : HasSum (termD α N ρ τ i x)
      ((U i).a α x - (row α i).σ * Tst α N (holes N T ρ τ) i x) := by
  induction N using ENat.recTopCoe with
  | top =>
    have h2 : termD α ⊤ ρ τ i x = fun j => conv (BR α (j+1) i) (ρ (j+1)) x := by
      unfold termD; rw [spc_top]
    obtain ⟨K, hK0, hK⟩ := BR_norms hL hi
    have hs : Summable (termD α ⊤ ρ τ i x) := by
      rw [h2]
      refine summable_tail (C.summable_mass hL) (C := K) (i := i) fun j hj => ?_
      rw [← C.abs_ρ (show 1 ≤ j+1 by omega) le_top]
      refine conv_sup_le (fun y => ((hK (j+1) (by omega) le_top).1 y).trans
        (mul_le_of_le_one_right hK0 ?_)) (C.int_ρ (j+1) (by omega) le_top) x
      exact (hL.A_lt (show 1 ≤ j+1 by omega) le_top).le
    haveI := hL.isInf.swf_neBot hL.pos hL.le_half
    have h3 : Tendsto (fun t => ∑ j ∈ Finset.range t, termD α ⊤ ρ τ i x j) (swf α)
        (𝓝 ((U i).a α x - (row α i).σ * Tst α ⊤ (holes ⊤ T ρ τ) i x)) := by
      have h4 : Tendsto (fun t => bdy α (holes ⊤ T ρ τ) (col α ⊤ i x) (t+1)) (swf α) (𝓝 0) := by
        obtain ⟨m1, m2⟩ := C.mass_tendsto hL
        have m3 := (m1.add m2).const_mul (K / 2)
        rw [add_zero, mul_zero] at m3
        refine squeeze_zero_norm' ?_ m3
        filter_upwards [swf_ge (i+1)] with t ht
        rw [Real.norm_eq_abs]
        have hb : ∀ j, i < j → ∀ y, |col α ⊤ i x j y| ≤ K := fun j hj y => by
          rw [col_apply hL hi le_top (show 1 ≤ j by omega) le_top]
          exact ((hK j hj le_top).1 _).trans
            (mul_le_of_le_one_right hK0 (hL.A_lt (show 1 ≤ j by omega) le_top).le)
        exact bdy_abs hL C (col α ⊤ i x) (show 1 ≤ t by omega) (ENat.natCast_lt_top t)
          (hb (t+1) (by omega)) (hb t (by omega))
      have h5 := h4.const_sub ((U i).a α x - (row α i).σ * Tst α ⊤ (holes ⊤ T ρ τ) i x)
      rw [sub_zero] at h5
      refine h5.congr' ?_
      filter_upwards [swf_ge (i+1)] with t ht
      obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
      rw [C.prefix_D hL hi le_top le_top (Or.inl (by omega)) x, ite_eq_left (ENat.natCast_lt_top _)]
    have h6 := hs.hasSum.tendsto_sum_nat.mono_left (swf_le (α := α))
    rw [← tendsto_nhds_unique h6 h3]
    exact hs.hasSum
  | coe J =>
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
    have h1 := C.prefix_D hL hi hi2 (t := t) le_rfl (Or.inr rfl) x
    rw [ite_eq_right (lt_irrefl _), sub_zero] at h1
    rw [← h1]
    refine hasSum_sum_of_ne_finset_zero fun j hj => spc_gt ?_
    have : t + 1 ≤ j := by simpa using hj
    exact_mod_cast Nat.lt_succ_of_le this

/-- The convergence is absolute in L¹ and in L^∞. -/
theorem summable_D (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) {i : ℕ} (hi : 1 ≤ i) :
    (∀ j, Integrable (conv (BR α (j+1) i) (ρ (j+1)))) ∧
    (Summable fun j => ∫ x, |conv (BR α (j+1) i) (ρ (j+1)) x|) ∧
    ∃ M : ℕ → ℝ, Summable M ∧ ∀ j x, |conv (BR α (j+1) i) (ρ (j+1)) x| ≤ M j := by
  obtain ⟨K, hK0, hK⟩ := BR_norms hL hi
  have cB : ∀ j, CI (BR α (j+1) i) := fun j => ci_BR hL (show 1 ≤ j+1 by omega) le_top hi le_top
  have iρ : ∀ j, Integrable (ρ (j+1)) := fun j => C.int_ρ (j+1) (by omega) le_top
  have hA : ∀ j, (row α (j+1)).A ≤ 1 := fun j => (hL.A_lt (show 1 ≤ j+1 by omega) le_top).le
  refine ⟨fun j => (conv_L1_le (cB j).int (iρ j)).1, ?_, ?_⟩
  · refine summable_tail (C.summable_mass hL) (C := K * π) (i := i) fun j hj => ?_
    rw [abs_of_nonneg (integral_nonneg fun x => abs_nonneg _), ← C.abs_ρ (show 1 ≤ j+1 by omega) le_top]
    refine (conv_L1_le (cB j).int (iρ j)).2.trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (integral_nonneg fun x => abs_nonneg _)
    refine ((hK (j+1) (by omega) le_top).2).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hK0 (hA j)) Real.pi_pos.le
  · choose D hD0 hD using fun j => BR_bdd hL hi le_top (show 1 ≤ j+1 by omega) (j := j+1) le_top
    refine ⟨fun j => (if i ≤ j then K else D j) * ∫ x, ρ (j+1) x, ?_, fun j x => ?_⟩
    · refine summable_tail (C.summable_mass hL) (C := K) (i := i) fun j hj => ?_
      rw [ite_eq_left hj, abs_of_nonneg (mul_nonneg hK0 (C.ρ_nonneg (by omega) le_top))]
    · change _ ≤ (if i ≤ j then K else D j) * ∫ x, ρ (j+1) x
      rw [← C.abs_ρ (show 1 ≤ j+1 by omega) le_top]
      refine conv_sup_le (fun y => ?_) (iρ j) x
      split_ifs with h
      · exact ((hK (j+1) (by omega) le_top).1 y).trans (mul_le_of_le_one_right hK0 (hA j))
      · exact hD j y

end Competitor

#print axioms Competitor.hasSum_D
#print axioms Competitor.summable_D
#print axioms BR_norms
#print axioms conv_L1_le
#print axioms Competitor.prefix_D
end XXZ.AnnalsGibbs.TBA.Plane
end
