import AnnalsGibbs.ClaudeTBAPlaneTable
import Mathlib.MeasureTheory.Function.L2Space

/-!
Convolutions of the kernels with functions in L¹ + L^∞, a class containing every L^p.  Such a
convolution is defined at every point, bounded and continuous.  Hence a solution of the equations
almost everywhere agrees almost everywhere with a solution at every point.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-- The kernel is controlled under translations. -/
def Dom (k : ℝ → ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ x y, k (x - y) ≤ Real.exp (K * |x|) * k (-y)

theorem cosh_shift (a b : ℝ) : Real.cosh b ≤ Real.exp |a| * Real.cosh (a + b) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp b ≤ Real.exp |a| * Real.exp (a + b) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [neg_abs_le a])
  have h2 : Real.exp (-b) ≤ Real.exp |a| * Real.exp (-(a + b)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [le_abs_self a])
  linarith

theorem dom_sP {c : ℝ} (hc : 0 < c) : Dom (sP c) := by
  refine ⟨1 / (2*c), by positivity, fun x y => ?_⟩
  unfold sP
  have h := cosh_shift (x / (2*c)) (-y / (2*c))
  have e : x / (2*c) + -y / (2*c) = (x - y) / (2*c) := by ring
  have e2 : |x / (2*c)| = 1 / (2*c) * |x| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2*c)]; ring
  rw [e, e2] at h
  have h1 := Real.cosh_pos ((x - y) / (2*c))
  have h2 := Real.cosh_pos (-y / (2*c))
  have h3 : (Real.cosh ((x-y) / (2*c)))⁻¹ ≤
      Real.exp (1 / (2*c) * |x|) * (Real.cosh (-y / (2*c)))⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ h1]
    calc (1:ℝ) = Real.cosh (-y / (2*c)) * (Real.cosh (-y / (2*c)))⁻¹ := (mul_inv_cancel₀ h2.ne').symm
      _ ≤ (Real.exp (1 / (2*c) * |x|) * Real.cosh ((x-y) / (2*c))) *
          (Real.cosh (-y / (2*c)))⁻¹ := by gcongr
      _ = _ := by ring
  calc _ ≤ 1 / (4 * π * c) * (Real.exp (1 / (2*c) * |x|) * (Real.cosh (-y / (2*c)))⁻¹) := by gcongr
    _ = _ := by ring

theorem Dom.mcv {k : ℝ → ℝ} (hk : Den k) (h : Dom k) (ν : Measure ℝ) [IsFiniteMeasure ν] :
    Dom (mcv ν k) := by
  obtain ⟨K, hK, h⟩ := h
  refine ⟨K, hK, fun x y => ?_⟩
  unfold Plane.mcv
  rw [← integral_const_mul]
  refine integral_mono (integrable_shift ν hk.toB _) ((integrable_shift ν hk.toB _).const_mul _)
    fun w => ?_
  have h1 := h x (y + w)
  have e1 : x - (y + w) = x - y - w := by ring
  have e2 : -(y + w) = -y - w := by ring
  rwa [e1, e2] at h1

theorem dom_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : Dom (dP c d) := by
  rw [dP_eq hc hd]
  exact (dom_sP (max_parts hc hd).1).mcv (den_sP (max_parts hc hd).1) _

/-- The class L¹ + L^∞. -/
def LL (F : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable F volume ∧ ∃ (C : ℝ) (g : ℝ → ℝ), Integrable g ∧ ∀ᵐ x, |F x| ≤ C + g x

theorem LL.of_two {F : ℝ → ℝ} (h : MemLp F 2) : LL F := by
  refine ⟨h.aestronglyMeasurable, 1, fun x => F x ^ 2, h.integrable_sq, Eventually.of_forall fun x => ?_⟩
  have h1 : 0 ≤ (|F x| - 1) ^ 2 := sq_nonneg _
  nlinarith [sq_abs (F x), abs_nonneg (F x)]

theorem LL.of_top {F : ℝ → ℝ} (h : MemLp F ⊤) : LL F := by
  refine ⟨h.aestronglyMeasurable, (eLpNorm F ⊤ volume).toReal, fun _ => 0, integrable_zero _ _ _, ?_⟩
  rw [eLpNorm_exponent_top h.aestronglyMeasurable]
  filter_upwards [ae_le_eLpNormEssSup (f := F) (μ := volume)] with x hx
  have h2 : eLpNormEssSup F volume ≠ ⊤ := by
    rw [← eLpNorm_exponent_top h.aestronglyMeasurable]; exact LT.lt.ne h
  have h1 := (ENNReal.toReal_le_toReal (by simp) h2).2 hx
  simpa using h1

theorem LL.of_one {F : ℝ → ℝ} (h : MemLp F 1) : LL F :=
  ⟨h.aestronglyMeasurable, 0, fun x => |F x|, (memLp_one_iff_integrable.1 h).abs, Eventually.of_forall fun x => by simp⟩

theorem LL.of_bdd (B : ℝ →ᵇ ℝ) : LL B :=
  ⟨(map_continuous B).aestronglyMeasurable, ‖B‖, fun _ => 0, integrable_zero _ _ _,
    Eventually.of_forall fun x => by simpa using B.norm_coe_le_norm x⟩

theorem LL.congr {F G : ℝ → ℝ} (h : LL F) (hG : F =ᵐ[volume] G) : LL G := by
  obtain ⟨h1, C, g, h2, h3⟩ := h
  refine ⟨h1.congr hG, C, g, h2, ?_⟩
  filter_upwards [h3, hG] with x h4 h5
  rwa [← h5]

/-- A function dominated by a constant plus a multiple of a function of the class. -/
theorem LL.of_le {F G : ℝ → ℝ} (h : LL F) (hG : AEStronglyMeasurable G volume) {A B : ℝ}
    (hB : 0 ≤ B) (hle : ∀ᵐ x, |G x| ≤ A + B * |F x|) : LL G := by
  obtain ⟨_, C, g, h2, h3⟩ := h
  refine ⟨hG, A + B * C, fun x => B * g x, h2.const_mul B, ?_⟩
  filter_upwards [h3, hle] with x h4 h5
  calc _ ≤ A + B * |F x| := h5
    _ ≤ A + B * (C + g x) := by gcongr
    _ = _ := by ring

theorem LL.add {F G : ℝ → ℝ} (h : LL F) (h' : LL G) : LL fun x => F x + G x := by
  obtain ⟨h1, C, g, h2, h3⟩ := h
  obtain ⟨h1', C', g', h2', h3'⟩ := h'
  refine ⟨h1.add h1', C + C', fun x => g x + g' x, h2.add h2', ?_⟩
  filter_upwards [h3, h3'] with x h4 h5
  exact (abs_add_le _ _).trans (by linarith)

section
variable {k F : ℝ → ℝ}

theorem LL.integrable (hk : Den k) (hF : LL F) (x : ℝ) : Integrable fun y => k (x - y) * F y := by
  obtain ⟨h1, C, g, h2, h3⟩ := hF
  obtain ⟨A, hA⟩ := hk.bdd
  have hs : Integrable fun y => k (x - y) := hk.int.comp_sub_left x
  have hm : Continuous fun y => k (x - y) := hk.cont.comp (by fun_prop)
  refine Integrable.mono' (g := fun y => k (x-y) * |C| + A * |g y|)
    ((hs.mul_const _).add (h2.abs.const_mul A)) (hm.aestronglyMeasurable.mul h1) ?_
  filter_upwards [h3] with y hy
  have h0 := hk.nonneg (x - y)
  rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
  calc _ ≤ k (x-y) * (|C| + |g y|) := by
        gcongr; exact hy.trans (add_le_add (le_abs_self _) (le_abs_self _))
    _ = k (x-y) * |C| + k (x-y) * |g y| := mul_add _ _ _
    _ ≤ _ := by gcongr; exact hA _

theorem LL.conv_continuous (hk : Den k) (hd : Dom k) (hF : LL F) : Continuous (conv k F) := by
  obtain ⟨K, hK, hd⟩ := hd
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  have hi := (hF.integrable hk 0).norm.const_mul (Real.exp (K * (|x₀| + 1)))
  refine continuousAt_of_dominated (bound := fun y => Real.exp (K * (|x₀| + 1)) * ‖k (0-y) * F y‖)
    (Eventually.of_forall fun x => (hF.integrable hk x).1) ?_ hi
    (Eventually.of_forall fun y => ?_)
  · filter_upwards [Metric.ball_mem_nhds x₀ one_pos] with x hx
    refine Eventually.of_forall fun y => ?_
    have h1 : |x| ≤ |x₀| + 1 := by
      have := abs_sub_abs_le_abs_sub x x₀
      rw [Metric.mem_ball, Real.dist_eq] at hx
      linarith
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (hk.nonneg _), Real.norm_of_nonneg (hk.nonneg _),
      ← mul_assoc, zero_sub]
    refine mul_le_mul_of_nonneg_right ((hd x y).trans ?_) (norm_nonneg _)
    have := hk.nonneg (-y)
    gcongr
  · exact ((hk.cont.comp (by fun_prop : Continuous fun x : ℝ => x - y)).mul
      continuous_const).continuousAt

theorem LL.conv_bdd (hk : Den k) (hF : LL F) : ∃ C, ∀ x, ‖conv k F x‖ ≤ C := by
  obtain ⟨h1, C, g, h2, h3⟩ := id hF
  obtain ⟨A, hA⟩ := hk.bdd
  have hA0 : 0 ≤ A := (hk.nonneg 0).trans (hA 0)
  refine ⟨(∫ y, k y) * |C| + A * ∫ y, |g y|, fun x => ?_⟩
  have hs : Integrable fun y => k (x - y) := hk.int.comp_sub_left x
  have hb : Integrable fun y => k (x-y) * |C| + A * |g y| :=
    (hs.mul_const _).add (h2.abs.const_mul A)
  refine (norm_integral_le_of_norm_le hb ?_).trans (le_of_eq ?_)
  · filter_upwards [h3] with y hy
    have h0 := hk.nonneg (x - y)
    rw [norm_mul, Real.norm_of_nonneg h0, Real.norm_eq_abs]
    calc _ ≤ k (x-y) * (|C| + |g y|) := by
          gcongr; exact hy.trans (add_le_add (le_abs_self _) (le_abs_self _))
      _ = k (x-y) * |C| + k (x-y) * |g y| := mul_add _ _ _
      _ ≤ _ := by gcongr; exact hA _
  · rw [integral_add (hs.mul_const _) (h2.abs.const_mul A), integral_mul_const, integral_const_mul,
      integral_sub_left_eq_self k volume x]

/-- The convolution is a bounded continuous function. -/
theorem LL.conv (hk : Den k) (hd : Dom k) (hF : LL F) :
    ∃ B : ℝ →ᵇ ℝ, ∀ x, Plane.conv k F x = B x := by
  obtain ⟨C, hC⟩ := hF.conv_bdd hk
  exact ⟨ofNormedAddCommGroup _ (hF.conv_continuous hk hd) C hC, fun x => rfl⟩

theorem conv_congr_ae {G : ℝ → ℝ} (h : F =ᵐ[volume] G) (x : ℝ) : conv k F x = conv k G x := by
  refine integral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hy]

theorem conv_pos (hk : Den k) (hp : ∀ x, 0 < k x) (φ : ℝ →ᵇ ℝ) (hφ : ∀ x, 0 < φ x) (x : ℝ) :
    0 < conv k φ x := by
  have hpos : ∀ y, 0 < k (x - y) * φ y := fun y => mul_pos (hp _) (hφ _)
  unfold conv
  rw [integral_pos_iff_support_of_nonneg (fun y => (hpos y).le) ((LL.of_bdd φ).integrable hk x)]
  have : Function.support (fun y => k (x - y) * φ y) = univ :=
    eq_univ_of_forall fun y => (hpos y).ne'
  rw [this]; simp

end

/-! ### The matrix 𝒦 on L¹ + L^∞ -/

variable {α : ℝ} {N : ℕ∞}

/-- 𝒦 h is bounded and continuous for h in L¹ + L^∞. -/
theorem KP_bdd (h : IsLen α N) {f : ℕ → ℝ → ℝ}
    (hf : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → LL (f i)) {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ N) :
    ∃ B : ℝ →ᵇ ℝ, ∀ x, KP α N f j x = B x := by
  have hc := ((h.adm hj hjN).inv j le_rfl).c_pos
  have e1 : ∃ B : ℝ →ᵇ ℝ, ∀ x, (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
      conv (sP (row α j).c) (f (j-1)) x else 0) = B x := by
    split_ifs with h2
    · obtain ⟨B, hB⟩ := (hf (j-1) (by omega) ((by exact_mod_cast Nat.sub_le j 1 :
        ((j-1:ℕ):ℕ∞) ≤ j).trans hjN)).conv (den_sP hc) (dom_sP hc)
      exact ⟨((row α j).σ * (row α (j-1)).σ) • B, fun x => by rw [hB]; rfl⟩
    · exact ⟨0, fun _ => rfl⟩
  have e2 : ∃ B : ℝ →ᵇ ℝ, ∀ x, (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (f (j+1)) x
      else 0) = B x := by
    split_ifs with h2
    · have h3 : ((j+1:ℕ):ℕ∞) ≤ N := by exact_mod_cast Order.add_one_le_of_lt h2
      have hc' := ((h.adm (by omega) h3).inv (j+1) le_rfl).c_pos
      exact (hf (j+1) (by omega) h3).conv (den_sP hc') (dom_sP hc')
    · exact ⟨0, fun _ => rfl⟩
  have e3 : ∃ B : ℝ →ᵇ ℝ, ∀ x, (if (row α j).sw then
      conv (dP (row α j).c (row α j).d) (f j) x else 0) = B x := by
    split_ifs with h2
    · exact (hf j hj hjN).conv (den_dP hc h2.1) (dom_dP hc h2.1)
    · exact ⟨0, fun _ => rfl⟩
  obtain ⟨B₁, h1⟩ := e1
  obtain ⟨B₂, h2⟩ := e2
  obtain ⟨B₃, h3⟩ := e3
  exact ⟨B₁ + B₂ + B₃, fun x => by unfold KP; rw [h1, h2, h3]; rfl⟩

theorem KP_congr_ae {f f' : ℕ → ℝ → ℝ}
    (hh : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → f i =ᵐ[volume] f' i) {j : ℕ} (hj : 1 ≤ j)
    (hjN : (j:ℕ∞) ≤ N) (x : ℝ) : KP α N f j x = KP α N f' j x := by
  have e1 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (f (j-1)) x
      else 0) = if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
        conv (sP (row α j).c) (f' (j-1)) x else 0 := by
    split_ifs with h2
    · rw [conv_congr_ae (hh (j-1) (by omega) ((by exact_mod_cast Nat.sub_le j 1 :
        ((j-1:ℕ):ℕ∞) ≤ j).trans hjN))]
    · rfl
  have e2 : (if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (f (j+1)) x else 0) =
      if (j:ℕ∞) < N then conv (sP (row α (j+1)).c) (f' (j+1)) x else 0 := by
    split_ifs with h2
    · rw [conv_congr_ae (hh (j+1) (by omega) (by exact_mod_cast Order.add_one_le_of_lt h2))]
    · rfl
  unfold KP
  rw [e1, e2, conv_congr_ae (hh j hj hjN)]

#print axioms KP_bdd
#print axioms KP_congr_ae
end XXZ.AnnalsGibbs.TBA.Plane
end
