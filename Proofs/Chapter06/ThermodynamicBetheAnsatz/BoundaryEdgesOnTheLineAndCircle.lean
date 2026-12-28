import AnnalsGibbs.ClaudeTBATieV
import AnnalsGibbs.ClaudeTBAPsi

/-!
Strict comparison at a tie for Δ ≥ 1 (13b_precision.tex:96-183).

For an edge of height β let 𝓛_β(x) = log|φ(x+iβ)| - V(x+i(β-t)) - V(x+i(β+t)), where V is the potential of the measure (1.6).
For this measure (5.3) holds at every point, and gives for n ≥ 0 and |y| < t

  𝓛_{(n+1)t+y} - 𝓛_{(n+1)t-y} = π K_y * (H_{n+2} + H_n),  H_0 = δ_0.

As K_y ≥ (4t/π) sin(πy/2t) s and s * (H_n + H_{n+2}) = T_{n+1}, the right side is at least 4t sin(πy/2t) T_{n+1} for 0 ≤ y < t.
Hence 𝓛_β(x) increases strictly with |β| on every class of heights ±β + 2tℤ.  Where the edges ±nt and the edges ±(n+2)t tie,
the margin at distance y is at least 4t cos(πy/2t) T_{n+1}(x), also for y = 0.  The paper proves strictness at y = 0 by Hopf's
lemma and obtains a margin by compactness.

Main results: `tie_isotropic`, `tie_easyAxis`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Axis
open scoped LogQuad

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Heights
variable {M : Model X μ} {Γ : Chars X μ} {h : Heights M Γ}

/-- a_s ≤ C at every rapidity for all s ≥ r₀ > 0, because a_s = a_{s-r₀/2} * a_{r₀/2}. -/
theorem A_unif (J : h.Joint) {r₀ : ℝ} (hr : 0 < r₀) : ∃ C, 0 ≤ C ∧ ∀ s, r₀ ≤ s → ∀ x, h.A s x ≤ C := by
  have hr2 : 0 < r₀ / 2 := by linarith
  obtain ⟨C, hC⟩ := (h.A_reg hr2).bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨C, hC0, fun s hs x => ?_⟩
  have h1 : 0 < s - r₀/2 := by linarith
  have e : h.A s = conv μ (h.A (s - r₀/2)) (h.A (r₀/2)) := by
    refine Γ.ext (h.A_reg (hr.trans_le hs)) (Reg.conv (h.A_reg h1).int (h.A_reg hr2)) fun k => ?_
    rw [Γ.tr_conv (h.A_reg h1).int (h.A_reg hr2).int, h.A_tr (hr.trans_le hs), h.A_tr h1, h.A_tr hr2,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 2; ring
  rw [e]
  have h2 := integral_mono (conv_int (h.A_reg h1) (h.A_reg hr2).bm x) ((h.A_reg h1).int.mul_const C)
    fun u => mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC (x - u))) (J.A_nonneg h1 u)
  rw [integral_mul_const, h.mass_A h1, one_mul] at h2
  exact h2

/-- 𝓗(x,·) is Lipschitz on [r₀,∞) uniformly in x. -/
theorem U_lip (J : h.Joint) {r₀ : ℝ} (hr : 0 < r₀) :
    ∃ C, 0 ≤ C ∧ ∀ r r', r₀ ≤ r → r₀ ≤ r' → ∀ x, |h.U x r - h.U x r'| ≤ C * |r - r'| := by
  obtain ⟨C, hC0, hC⟩ := A_unif J hr
  refine ⟨π * C, by positivity, fun r r' h1 h2 x => ?_⟩
  have key := (convex_Ici r₀).norm_image_sub_le_of_norm_hasDerivWithin_le (f := h.U x) (f' := fun s => π * h.A s x)
    (C := π * C) (fun s hs => (h.U_deriv x (hr.trans_le hs)).hasDerivWithinAt) (fun s hs => ?_) h2 h1
  · simpa only [Real.norm_eq_abs] using key
  · rw [Real.norm_of_nonneg (mul_nonneg Real.pi_pos.le (J.A_nonneg (hr.trans_le hs) x))]
    exact mul_le_mul_of_nonneg_left (hC s hs x) Real.pi_pos.le

/-- The difference of the potentials at two heights is bounded if the mass stays away from both. -/
theorem W_bdd (J : h.Joint) {m : Measure (X × ℝ)} [IsFiniteMeasure m] {u₁ u₂ δ : ℝ} (hδ : 0 < δ)
    (h1 : ∀ᵐ p ∂m, δ ≤ |u₁ - p.2| ∧ δ ≤ |u₂ - p.2|) : ∃ C, ∀ x, |h.W m u₁ u₂ x| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := U_lip J hδ
  refine ⟨C * |u₁ - u₂| * m.real univ, fun x => ?_⟩
  have h2 : ∀ᵐ p ∂m, ‖h.Phi u₁ u₂ x p‖ ≤ C * |u₁ - u₂| := by
    filter_upwards [h1] with p hp
    refine (hC _ _ hp.1 hp.2 _).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    have := abs_abs_sub_abs_le_abs_sub (u₁ - p.2) (u₂ - p.2)
    rwa [sub_sub_sub_cancel_right] at this
  exact norm_integral_le_of_norm_le_const h2

/-- nt + y with 0 < |y| < t has a distance at least min(|y|, t-|y|) from the multiples of t. -/
theorem lattice_far {t y : ℝ} (hy : |y| < t) (n k : ℤ) : min |y| (t - |y|) ≤ |(n:ℝ) * t + y - k * t| := by
  have ht : 0 < t := (abs_nonneg y).trans_lt hy
  have e : (n:ℝ) * t + y - k * t = ((n-k : ℤ):ℝ) * t + y := by push_cast; ring
  rw [e]
  rcases eq_or_ne (n-k) 0 with h0 | h0
  · rw [h0]; simp
  · have h1 : (1:ℝ) ≤ |((n-k : ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs h0
    refine (min_le_right _ _).trans ?_
    have h2 := abs_sub_abs_le_abs_sub (((n-k : ℤ):ℝ) * t) (-y)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_pos ht] at h2
    nlinarith

/-- κ_0 = 2s. -/
theorem κ_at_zero (h : Heights M Γ) (x : X) : h.κ 0 x = 2 * M.S.s x := by
  have h0 : |(0:ℝ)| < h.t := by rw [abs_zero]; exact h.t_pos
  refine congrFun (Γ.ext (h.κ_reg h0) ((ker_s M).reg.smul 2) fun k => ?_) x
  rw [h.κ_tr h0, Γ.tr_smul, h.s_tr, zero_mul, Real.cosh_zero]
  have := (Real.cosh_pos (h.t * Γ.τ k)).ne'
  push_cast
  field_simp

/-! ### (5.3) for the string measure at every point -/

variable {H ρ T : ℕ → X → ℝ} {V : X → ℝ → ℝ}

/-- V(x,nt+y) - V(x,nt-y) = π K_y * (a_n - H_n) for n ≥ 1, |y| < t and every x, for the potential V of the string measure. -/
theorem string_diff (J : h.Joint) (D : Densities M H ρ) (hH : ∀ n, Reg μ (H (n+1)))
    (hz : ∀ᵐ p ∂(strM μ h.t ρ), ∃ k : ℤ, p.2 = k * h.t) (hV : Continuous fun q : X × ℝ => V q.1 q.2)
    (hW : ∀ x u₁ u₂, V x u₁ - V x u₂ = h.W (strM μ h.t ρ) u₁ u₂ x) (n : ℕ) {y : ℝ} (hy : |y| < h.t) (x : X) :
    V x (((n+1:ℕ):ℝ) * h.t + y) - V x (((n+1:ℕ):ℝ) * h.t - y) =
      π * (conv μ (h.Ki y) (M.a (n+1)) x - conv μ (h.Ki y) (H (n+1)) x) := by
  haveI := strM_finite (t := h.t) D.intρ D.nonneg D.summ
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [add_zero, sub_zero, sub_self, show h.Ki 0 = fun _ => 0 from funext h.Ki_zero, conv_zero_left, conv_zero_left]
    simp
  set δ := min |y| (h.t - |y|) with hδ
  have hδ0 : 0 < δ := lt_min (abs_pos.2 hy0) (by linarith)
  have far : ∀ᵐ p ∂(strM μ h.t ρ), δ ≤ |((n+1:ℕ):ℝ) * h.t + y - p.2| ∧ δ ≤ |((n+1:ℕ):ℝ) * h.t - y - p.2| := by
    filter_upwards [hz] with p ⟨k, hk⟩
    rw [hk]
    have h1 := lattice_far hy ((n+1:ℕ):ℤ) k
    have h2 := lattice_far (y := -y) (by rwa [abs_neg]) ((n+1:ℕ):ℤ) k
    rw [abs_neg, ← sub_eq_add_neg] at h2
    exact ⟨h1, h2⟩
  have n1 : ∀ᵐ p ∂(strM μ h.t ρ), p.2 ≠ ((n+1:ℕ):ℝ) * h.t + y := far.mono fun p hp h0 => by
    rw [h0, sub_self, abs_zero] at hp; exact absurd hp.1 (not_le.2 hδ0)
  have n2 : ∀ᵐ p ∂(strM μ h.t ρ), p.2 ≠ ((n+1:ℕ):ℝ) * h.t - y := far.mono fun p hp h0 => by
    rw [h0, sub_self, abs_zero] at hp; exact absurd hp.2 (not_le.2 hδ0)
  have hKi := h.Ki_reg hy
  have rf : Reg μ (h.W (strM μ h.t ρ) (((n+1:ℕ):ℝ) * h.t + y) (((n+1:ℕ):ℝ) * h.t - y)) := by
    refine ⟨?_, W_int J n1 n2, W_bdd J hδ0 far⟩
    have e : h.W (strM μ h.t ρ) (((n+1:ℕ):ℝ) * h.t + y) (((n+1:ℕ):ℝ) * h.t - y) =
        fun x => V x (((n+1:ℕ):ℝ) * h.t + y) - V x (((n+1:ℕ):ℝ) * h.t - y) := funext fun x => (hW x _ _).symm
    rw [e]
    exact (hV.comp (by fun_prop : Continuous fun x : X => (x, ((n+1:ℕ):ℝ) * h.t + y))).sub
      (hV.comp (by fun_prop : Continuous fun x : X => (x, ((n+1:ℕ):ℝ) * h.t - y)))
  have ra : Reg μ (conv μ (h.Ki y) (M.a (n+1))) := Reg.conv hKi.int (row_reg M n)
  have rH : Reg μ (conv μ (h.Ki y) (H (n+1))) := Reg.conv hKi.int (hH n)
  have key : h.W (strM μ h.t ρ) (((n+1:ℕ):ℝ) * h.t + y) (((n+1:ℕ):ℝ) * h.t - y) =
      fun x => π * (conv μ (h.Ki y) (M.a (n+1)) x - conv μ (h.Ki y) (H (n+1)) x) := by
    refine Γ.ext rf ((ra.sub rH).smul π) fun k => ?_
    rw [W_tr J n1 n2, strM_row J D hy n k, Γ.tr_smul, Γ.tr_sub ra.int rH.int, Γ.tr_conv hKi.int (M.a_int n),
      Γ.tr_conv hKi.int (hH n).int]
    ring
  rw [hW]
  exact congrFun key x

/-- The potential of the string measure is even in the height. -/
theorem string_even {t : ℝ} (hW : ∀ x u₁ u₂, V x u₁ - V x u₂ = h.W (strM μ t ρ) u₁ u₂ x) (x : X) (u : ℝ) :
    V x (-u) = V x u := by
  have h1 : h.W (strM μ t ρ) u (-u) x = -h.W (strM μ t ρ) u (-u) x := by
    let e : X × ℝ ≃ᵐ X × ℝ := (MeasurableEquiv.refl X).prodCongr (MeasurableEquiv.neg ℝ)
    have he : (strM μ t ρ).map e = strM μ t ρ := strM_symm
    have h2 : h.W (strM μ t ρ) u (-u) x = ∫ p, h.Phi u (-u) x (e p) ∂(strM μ t ρ) := by
      unfold Heights.W
      conv_lhs => rw [← he]
      exact integral_map_equiv e _
    conv_lhs => rw [h2]
    unfold Heights.W
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change h.U (x - p.1) |u - -p.2| - h.U (x - p.1) |-u - -p.2| = -(h.U (x - p.1) |u - p.2| - h.U (x - p.1) |-u - p.2|)
    rw [show u - -p.2 = -(-u - p.2) by ring, show -u - -p.2 = -(u - p.2) by ring, abs_neg, abs_neg]
    ring
  have h3 := hW x u (-u)
  linarith

/-! ### The exponents of the edges -/

/-- 𝓛_β(x) = log|φ(x+iβ)| - V(x+i(β-t)) - V(x+i(β+t)). -/
def edgeL (h : Heights M Γ) (V : X → ℝ → ℝ) (x : X) (β : ℝ) : ℝ := h.U x β - V x (β - h.t) - V x (β + h.t)

/-- The potential V is continuous, even, and satisfies (5.3) with the holes H at every point. -/
structure Pot (h : Heights M Γ) (H : ℕ → X → ℝ) (V : X → ℝ → ℝ) : Prop where
  cont : Continuous fun q : X × ℝ => V q.1 q.2
  even : ∀ x u, V x (-u) = V x u
  diff : ∀ (n : ℕ) {y : ℝ}, |y| < h.t → ∀ x, V x (((n+1:ℕ):ℝ) * h.t + y) - V x (((n+1:ℕ):ℝ) * h.t - y) =
    π * (conv μ (h.Ki y) (M.a (n+1)) x - conv μ (h.Ki y) (H (n+1)) x)

variable (P : h.Pot H V)
include P

/-- 𝓛_{(n+1)t+y} - 𝓛_{(n+1)t-y} = π K_y * (H_{n+2} + H_n), H_0 = δ_0. -/
theorem edgeL_diff (n : ℕ) {y : ℝ} (hy : |y| < h.t) (x : X) :
    h.edgeL V x (((n+1:ℕ):ℝ) * h.t + y) - h.edgeL V x (((n+1:ℕ):ℝ) * h.t - y) =
      π * (conv μ (h.Ki y) (H (n+2)) x + h.KH H n y x) := by
  have e1 := h.U_diff n hy x
  have e2 := P.diff (n+1) hy x
  have e3 : V x ((n:ℝ) * h.t + y) - V x ((n:ℝ) * h.t - y) = π * (h.KA n y x - h.KH H n y x) := by
    rcases n with _ | m
    · have := P.even x y
      simp only [KA, KH, ite_true, Nat.cast_zero, zero_mul, zero_add, zero_sub, sub_self, mul_zero, this]
    · simpa only [KA, KH, Nat.succ_ne_zero, ite_false] using P.diff m hy x
  unfold edgeL
  rw [show ((n+1:ℕ):ℝ) * h.t + y - h.t = (n:ℝ) * h.t + y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t - y - h.t = (n:ℝ) * h.t - y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t + y + h.t = ((n+1+1:ℕ):ℝ) * h.t + y by push_cast; ring,
    show ((n+1:ℕ):ℝ) * h.t - y + h.t = ((n+1+1:ℕ):ℝ) * h.t - y by push_cast; ring]
  linear_combination e1 - e2 - e3

variable (C : Comp M.S H T)
include C

omit P in
/-- T_{n+1} = s * (H_n + H_{n+2}), H_0 = δ_0. -/
theorem T_conv (n : ℕ) (x : X) :
    T (n+1) x = conv μ M.S.s (H (n+2)) x + if n = 0 then M.S.s x else conv μ M.S.s (H n) x := by
  have e : ∀ f, M.S.cv f x = conv μ M.S.s f x := fun f => M.S.cv_eq_convolution f x
  rcases n with _ | m
  · rw [C.first, e]; simp [add_comm]
  · rw [C.step, e, e]; simp [add_comm]

/-- 𝓛_{(n+1)t+y} - 𝓛_{(n+1)t-y} ≥ 4t sin(πy/2t) T_{n+1} for 0 ≤ y < t. -/
theorem edgeL_ge (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (hy : y < h.t) (x : X) :
    4 * h.t * Real.sin (π / (2 * h.t) * y) * T (n+1) x ≤
      h.edgeL V x (((n+1:ℕ):ℝ) * h.t + y) - h.edgeL V x (((n+1:ℕ):ℝ) * h.t - y) := by
  rw [edgeL_diff P n (by rwa [abs_of_nonneg h0]) x, T_conv C n x]
  have h1 := h.conv_Ki_ge (C.H_bm M.s_bm (n+1)) (C.nonneg (n+1)) h0 hy x
  have h2 : 4 * h.t / π * Real.sin (π / (2 * h.t) * y) * (if n = 0 then M.S.s x else conv μ M.S.s (H n) x) ≤ h.KH H n y x := by
    unfold KH
    rcases n with _ | m
    · simpa using h.Ki_ge h0 hy x
    · simpa using h.conv_Ki_ge (C.H_bm M.s_bm m) (C.nonneg m) h0 hy x
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) Real.pi_pos.le
  refine le_trans (le_of_eq ?_) h3
  have := Real.pi_pos.ne'
  field_simp

/-- The normal derivative of 𝓛_{(n+1)t+y} - 𝓛_{(n+1)t-y} at the tie y = 0 is 2πT_{n+1}. -/
theorem edgeL_deriv (n : ℕ) (x : X) :
    HasDerivAt (fun y => h.edgeL V x (((n+1:ℕ):ℝ) * h.t + y) - h.edgeL V x (((n+1:ℕ):ℝ) * h.t - y)) (2 * π * T (n+1) x) 0 := by
  have h0 : |(0:ℝ)| < h.t := by rw [abs_zero]; exact h.t_pos
  have hH := C.H_bm M.s_bm
  have d := ((h.hasDerivAt_conv (hH (n+1)) h0 x).add (h.hasDerivAt_KH hH n x h0)).const_mul π
  refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h0] with y hy
    exact edgeL_diff P n hy x
  · have e : ∀ f : X → ℝ, conv μ (h.κ 0) f x = 2 * conv μ M.S.s f x := by
      intro f
      unfold conv convolution
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [ContinuousLinearMap.mul_apply', h.κ_at_zero u]
      ring
    rw [T_conv C n x, e]
    split_ifs with hn
    · rw [h.κ_at_zero]; ring
    · rw [e]; ring

variable (hev : ∀ x u, h.U x (-u) = h.U x u)
include hev

omit C in
theorem edgeL_even (x : X) (β : ℝ) : h.edgeL V x (-β) = h.edgeL V x β := by
  unfold edgeL
  rw [hev, show -β - h.t = -(β + h.t) by ring, show -β + h.t = -(β - h.t) by ring, P.even, P.even]
  ring

variable (hU0 : ∀ x, x ≠ 0 → ContinuousAt (h.U x) 0)
include hU0

omit C hev in
theorem edgeL_cont {x : X} {β : ℝ} (h0 : 0 ≤ β) (hx : ¬ (β = 0 ∧ x = 0)) : ContinuousAt (h.edgeL V x) β := by
  have c1 : ContinuousAt (h.U x) β := by
    rcases h0.eq_or_lt with rfl | h1
    · exact hU0 x fun h => hx ⟨rfl, h⟩
    · exact (h.U_deriv x h1).continuousAt
  have c2 : Continuous fun β : ℝ => V x (β - h.t) := P.cont.comp (by fun_prop : Continuous fun β : ℝ => (x, β - h.t))
  have c3 : Continuous fun β : ℝ => V x (β + h.t) := P.cont.comp (by fun_prop : Continuous fun β : ℝ => (x, β + h.t))
  exact (c1.sub c2.continuousAt).sub c3.continuousAt

/-- 𝓛_{(n+2)t-y} - 𝓛_{nt+y} ≥ 4t cos(πy/2t) T_{n+1} for 0 ≤ y < t, except at the zero of φ. -/
theorem tie_ge (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (hy : y < h.t) (x : X) (hx : ¬ (n = 0 ∧ x = 0 ∧ y = 0)) :
    4 * h.t * Real.cos (π / (2 * h.t) * y) * T (n+1) x ≤
      h.edgeL V x (((n+2:ℕ):ℝ) * h.t - y) - h.edgeL V x ((n:ℝ) * h.t + y) := by
  have ht := h.t_pos
  have pos : ∀ y, 0 < y → y < h.t → 4 * h.t * Real.cos (π / (2 * h.t) * y) * T (n+1) x ≤
      h.edgeL V x (((n+2:ℕ):ℝ) * h.t - y) - h.edgeL V x ((n:ℝ) * h.t + y) := by
    intro y h0 hy
    have h1 := edgeL_ge P C n (y := h.t - y) (by linarith) (by linarith) x
    rw [show ((n+1:ℕ):ℝ) * h.t + (h.t - y) = ((n+2:ℕ):ℝ) * h.t - y by push_cast; ring,
      show ((n+1:ℕ):ℝ) * h.t - (h.t - y) = (n:ℝ) * h.t + y by push_cast; ring,
      show π / (2 * h.t) * (h.t - y) = π / 2 - π / (2 * h.t) * y by field_simp, Real.sin_pi_div_two_sub] at h1
    exact h1
  rcases h0.eq_or_lt with rfl | h1
  · have hn : ¬ ((n:ℝ) * h.t + 0 = 0 ∧ x = 0) := by
      rintro ⟨h2, h3⟩
      rw [add_zero, mul_eq_zero, or_iff_left ht.ne'] at h2
      exact hx ⟨by exact_mod_cast h2, h3, rfl⟩
    have c1 : ContinuousAt (fun y => h.edgeL V x ((n:ℝ) * h.t + y)) 0 :=
      ContinuousAt.comp (f := fun y => (n:ℝ) * h.t + y) (edgeL_cont P hU0 (by positivity) hn) (by fun_prop)
    have p2 : (0:ℝ) < ((n+2:ℕ):ℝ) * h.t - 0 := by rw [sub_zero]; positivity
    have c2 : ContinuousAt (fun y => h.edgeL V x (((n+2:ℕ):ℝ) * h.t - y)) 0 :=
      ContinuousAt.comp (f := fun y => ((n+2:ℕ):ℝ) * h.t - y) (edgeL_cont P hU0 p2.le fun h => p2.ne' h.1) (by fun_prop)
    have c3 : ContinuousAt (fun y => 4 * h.t * Real.cos (π / (2 * h.t) * y) * T (n+1) x) 0 := by fun_prop
    exact le_of_tendsto_of_tendsto (b := 𝓝[>] (0:ℝ)) (c3.mono_left nhdsWithin_le_nhds)
      ((c2.sub c1).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [Ioo_mem_nhdsGT ht] with y hy using pos y hy.1 hy.2)
  · exact pos y h1 hy

/-- **The strict comparison at a tie**, with an explicit margin: for |y| < t the smaller of the exponents at the heights
±(n+2)t + y exceeds the larger one at the heights ±nt + y by at least 4t cos(πy/2t) T_{n+1}(x). -/
theorem tie_margin (n : ℕ) {y : ℝ} (hy : |y| < h.t) (x : X) (hx : ¬ (n = 0 ∧ x = 0 ∧ y = 0)) :
    4 * h.t * Real.cos (π / (2 * h.t) * y) * T (n+1) x ≤
      min (h.edgeL V x (((n+2:ℕ):ℝ) * h.t + y)) (h.edgeL V x (-(((n+2:ℕ):ℝ) * h.t) + y)) -
        max (h.edgeL V x ((n:ℝ) * h.t + y)) (h.edgeL V x (-((n:ℝ) * h.t) + y)) := by
  have ht := h.t_pos
  have key : ∀ y, 0 ≤ y → y < h.t → ¬ (n = 0 ∧ x = 0 ∧ y = 0) → 4 * h.t * Real.cos (π / (2 * h.t) * y) * T (n+1) x ≤
      min (h.edgeL V x (((n+2:ℕ):ℝ) * h.t + y)) (h.edgeL V x (((n+2:ℕ):ℝ) * h.t - y)) -
        max (h.edgeL V x ((n:ℝ) * h.t + y)) (h.edgeL V x ((n:ℝ) * h.t - y)) := by
    intro y h0 hy hx
    have hs : 0 ≤ Real.sin (π / (2 * h.t) * y) := by
      rcases h0.eq_or_lt with rfl | h1
      · simp
      · exact (h.sin_pos h1 hy).le
    have h1 := edgeL_ge P C (n+1) h0 hy x
    have h2 : h.edgeL V x ((n:ℝ) * h.t - y) ≤ h.edgeL V x ((n:ℝ) * h.t + y) := by
      rcases n with _ | m
      · rw [Nat.cast_zero, zero_mul, zero_sub, zero_add, edgeL_even P hev]
      · have h3 := edgeL_ge P C m h0 hy x
        have h4 := C.T_nonneg m x
        have h5 : 0 ≤ 4 * h.t * Real.sin (π / (2 * h.t) * y) * T (m+1) x := by positivity
        linarith
    have h3 := C.T_nonneg (n+1) x
    have h4 : 0 ≤ 4 * h.t * Real.sin (π / (2 * h.t) * y) * T (n+1+1) x := by positivity
    rw [min_eq_right (by linarith), max_eq_left h2]
    exact tie_ge P C hev hU0 n h0 hy x hx
  have e1 : h.edgeL V x (-(((n+2:ℕ):ℝ) * h.t) + y) = h.edgeL V x (((n+2:ℕ):ℝ) * h.t - y) := by
    rw [← edgeL_even P hev]; congr 1; ring
  have e2 : h.edgeL V x (-((n:ℝ) * h.t) + y) = h.edgeL V x ((n:ℝ) * h.t - y) := by
    rw [← edgeL_even P hev]; congr 1; ring
  rw [e1, e2]
  rcases le_total 0 y with h0 | h0
  · exact key y h0 (by rwa [abs_of_nonneg h0] at hy) hx
  · have h1 := key (-y) (by linarith) (by rwa [abs_of_nonpos h0] at hy) fun h => hx ⟨h.1, h.2.1, by linarith [h.2.2]⟩
    rw [mul_neg, Real.cos_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg, min_comm, max_comm] at h1
    exact h1

variable (hT : ∀ n x, 0 < T (n+1) x)
include hT

/-- 𝓛_β(x) increases strictly with |β| on every class of heights ±β + 2tℤ. -/
theorem edgeL_lt {x : X} {β β' : ℝ} (hlt : |β| < |β'|) (hc : ∃ k : ℤ, β' = β + 2 * k * h.t ∨ β' = -β + 2 * k * h.t)
    (hx : ¬ (β = 0 ∧ x = 0)) : h.edgeL V x β < h.edgeL V x β' := by
  have ht := h.t_pos
  -- one step: from b in [nt,(n+1)t) to 2(n+1)t - b
  have step : ∀ (n : ℕ) (b : ℝ), (n:ℝ) * h.t ≤ b → b < ((n+1:ℕ):ℝ) * h.t → ¬ (b = 0 ∧ x = 0) →
      h.edgeL V x b < h.edgeL V x (2 * ((n+1:ℕ):ℝ) * h.t - b) := by
    intro n b h1 h2 h3
    push_cast at h2
    have h4 := tie_ge P C hev hU0 n (y := b - n * h.t) (by linarith) (by linarith) x (by
      rintro ⟨rfl, h5, h6⟩
      exact h3 ⟨by simpa using h6, h5⟩)
    have h5 : 0 < Real.cos (π / (2 * h.t) * (b - n * h.t)) := by
      refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
      · have : 0 ≤ π / (2 * h.t) * (b - n * h.t) := mul_nonneg (by positivity) (by linarith)
        linarith [Real.pi_pos]
      · calc π / (2 * h.t) * (b - n * h.t) < π / (2 * h.t) * h.t := by gcongr; linarith
          _ = π / 2 := by field_simp
    have h6 : 0 < 4 * h.t * Real.cos (π / (2 * h.t) * (b - n * h.t)) * T (n+1) x := by
      have := hT n x
      positivity
    rw [show ((n+2:ℕ):ℝ) * h.t - (b - n * h.t) = 2 * ((n+1:ℕ):ℝ) * h.t - b by push_cast; ring,
      show (n:ℝ) * h.t + (b - n * h.t) = b by ring] at h4
    linarith
  -- all steps, by induction on the number of multiples of t passed
  have main : ∀ (d n : ℕ) (b b' : ℝ), (n:ℝ) * h.t ≤ b → b < ((n+1:ℕ):ℝ) * h.t → b < b' → b' < ((n+1+d:ℕ):ℝ) * h.t →
      (∃ k : ℤ, b' = b + 2 * k * h.t ∨ b' = -b + 2 * k * h.t) → ¬ (b = 0 ∧ x = 0) → h.edgeL V x b < h.edgeL V x b' := by
    intro d
    induction d with
    | zero =>
      intro n b b' h1 h2 h3 h4 ⟨k, hk⟩ _
      exfalso
      rw [add_zero] at h4
      push_cast at h2 h4
      rcases hk with hk | hk
      · have a1 : (0:ℝ) < k := by
          by_contra hneg
          nlinarith [not_lt.1 hneg]
        have a2 : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast a1 : (0:ℤ) < k)
        nlinarith
      · have a1 : (n:ℝ) < k := by
          by_contra hneg
          nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hneg) ht.le]
        have a2 : (n:ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast a1 : (n:ℤ) < k)
        nlinarith [mul_le_mul_of_nonneg_right a2 ht.le]
    | succ d ih =>
      intro n b b' h1 h2 h3 h4 ⟨k, hk⟩ h5
      have s := step n b h1 h2 h5
      set c := 2 * ((n+1:ℕ):ℝ) * h.t - b with hc
      have hcb : c ≤ b' := by
        rw [hc]
        push_cast at h2 ⊢
        rcases hk with hk | hk
        · have a1 : (0:ℝ) < k := by
            by_contra hneg
            nlinarith [not_lt.1 hneg]
          have a2 : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast a1 : (0:ℤ) < k)
          nlinarith
        · have a1 : (n:ℝ) < k := by
            by_contra hneg
            nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hneg) ht.le]
          have a2 : (n:ℝ) + 1 ≤ k := by exact_mod_cast Int.add_one_le_iff.2 (by exact_mod_cast a1 : (n:ℤ) < k)
          nlinarith [mul_le_mul_of_nonneg_right a2 ht.le]
      rcases hcb.eq_or_lt with e | hcb
      · rw [← e]; exact s
      · refine s.trans ?_
        have hc1 : ((n+1:ℕ):ℝ) * h.t < c := by rw [hc]; push_cast at h2 ⊢; linarith
        have hc2 : c ≤ ((n+2:ℕ):ℝ) * h.t := by rw [hc]; push_cast; linarith
        have hk' : ∃ k : ℤ, b' = c + 2 * k * h.t ∨ b' = -c + 2 * k * h.t := by
          rcases hk with hk | hk
          · exact ⟨k + (n+1), Or.inr (by rw [hk, hc]; push_cast; ring)⟩
          · exact ⟨k - (n+1), Or.inl (by rw [hk, hc]; push_cast; ring)⟩
        have hc0 : ¬ (c = 0 ∧ x = 0) := fun h0 => by
          have : 0 < ((n+1:ℕ):ℝ) * h.t := by positivity
          linarith [h0.1]
        rcases hc2.eq_or_lt with e2 | hc2
        · refine ih (n+2) c b' e2.ge (by rw [e2]; push_cast; linarith) hcb ?_ hk' hc0
          push_cast at h4 ⊢; linarith
        · refine ih (n+1) c b' hc1.le (by exact_mod_cast hc2) hcb ?_ hk' hc0
          push_cast at h4 ⊢; linarith
  -- reduction to nonnegative heights
  have eβ : h.edgeL V x β = h.edgeL V x |β| := by
    rcases abs_cases β with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    exact (edgeL_even P hev x β).symm
  have eβ' : h.edgeL V x β' = h.edgeL V x |β'| := by
    rcases abs_cases β' with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e]
    exact (edgeL_even P hev x β').symm
  rw [eβ, eβ']
  have hk' : ∃ k : ℤ, |β'| = |β| + 2 * k * h.t ∨ |β'| = -|β| + 2 * k * h.t := by
    obtain ⟨k, hk⟩ := hc
    rcases abs_cases β with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases abs_cases β' with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;>
      rcases hk with hk | hk
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨k, Or.inr hk⟩
    · exact ⟨-k, Or.inr (by rw [hk]; push_cast; ring)⟩
    · exact ⟨-k, Or.inl (by rw [hk]; push_cast; ring)⟩
    · exact ⟨k, Or.inr (by rw [hk]; ring)⟩
    · exact ⟨k, Or.inl hk⟩
    · exact ⟨-k, Or.inl (by rw [hk]; push_cast; ring)⟩
    · exact ⟨-k, Or.inr (by rw [hk]; push_cast; ring)⟩
  have q0 : 0 ≤ |β| / h.t := by positivity
  have q1 := Nat.floor_le q0
  have q2 := Nat.lt_floor_add_one (|β| / h.t)
  rw [le_div_iff₀ ht] at q1
  rw [div_lt_iff₀ ht] at q2
  have q3 := Nat.lt_floor_add_one (|β'| / h.t)
  rw [div_lt_iff₀ ht] at q3
  refine main ⌊|β'| / h.t⌋₊ ⌊|β| / h.t⌋₊ |β| |β'| q1 (by exact_mod_cast q2) hlt (q3.trans_le ?_) hk'
    fun h => hx ⟨abs_eq_zero.1 h.1, h.2⟩
  gcongr
  push_cast
  linarith [(Nat.cast_nonneg ⌊|β| / h.t⌋₊ : (0:ℝ) ≤ _)]

/-- A uniform positive margin for finitely many rows, x in a compact set and |y| ≤ y₀ < t. -/
theorem tie_uniform (hc : ∀ n, Continuous (T (n+1))) {K : Set X} (hK : IsCompact K) (N : ℕ) {y₀ : ℝ} (hy₀ : y₀ < h.t) :
    ∃ c, 0 < c ∧ ∀ n ≤ N, ∀ x ∈ K, ∀ y, |y| ≤ y₀ → ¬ (n = 0 ∧ x = 0 ∧ y = 0) →
      c ≤ min (h.edgeL V x (((n+2:ℕ):ℝ) * h.t + y)) (h.edgeL V x (-(((n+2:ℕ):ℝ) * h.t) + y)) -
        max (h.edgeL V x ((n:ℝ) * h.t + y)) (h.edgeL V x (-((n:ℝ) * h.t) + y)) := by
  have ht := h.t_pos
  rcases lt_or_ge y₀ 0 with hneg | hy0
  · exact ⟨1, one_pos, fun n _ x _ y hy _ => absurd ((abs_nonneg y).trans hy) (not_le.2 hneg)⟩
  have cpos : 0 < Real.cos (π / (2 * h.t) * y₀) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have : 0 ≤ π / (2 * h.t) * y₀ := by positivity
      linarith [Real.pi_pos]
    · calc π / (2 * h.t) * y₀ < π / (2 * h.t) * h.t := by gcongr
        _ = π / 2 := by field_simp
  have cle : ∀ y, |y| ≤ y₀ → Real.cos (π / (2 * h.t) * y₀) ≤ Real.cos (π / (2 * h.t) * y) := by
    intro y hy
    rw [← Real.cos_abs (π / (2 * h.t) * y), abs_mul, abs_of_pos (by positivity : 0 < π / (2 * h.t))]
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ (by gcongr)
    calc π / (2 * h.t) * y₀ ≤ π / (2 * h.t) * h.t := by gcongr
      _ = π / 2 := by field_simp
      _ ≤ π := by linarith [Real.pi_pos]
  have row : ∀ n, ∃ c, 0 < c ∧ ∀ x ∈ K, c ≤ T (n+1) x := by
    intro n
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun x hx => absurd hx (notMem_empty x)⟩
    · obtain ⟨x₀, _, h2⟩ := hK.exists_isMinOn hne (hc n).continuousOn
      exact ⟨T (n+1) x₀, hT n x₀, fun x hx => h2 hx⟩
  choose c c0 hc' using row
  obtain ⟨n₀, _, hn₀⟩ := (Finset.range (N+1)).exists_min_image c ⟨0, by simp⟩
  refine ⟨4 * h.t * Real.cos (π / (2 * h.t) * y₀) * c n₀, by have := c0 n₀; positivity, fun n hn x hx y hy hne => ?_⟩
  refine le_trans ?_ (tie_margin P C hev hU0 n (hy.trans_lt hy₀) x hne)
  have h1 := (hn₀ n (Finset.mem_range.2 (by omega))).trans (hc' n x hx)
  have h2 := cle y hy
  have h3 := (c0 n₀).le
  have h4 : 0 ≤ Real.cos (π / (2 * h.t) * y) := cpos.le.trans h2
  gcongr

end Heights

/-! ### The equilibrium solution -/

section Equilibrium
variable {M : Model X μ} {Γ : Chars X μ} {z b : ℝ} {l T : ℕ → X → ℝ}

/-- The data of the string measure at the solution of (4.2)-(4.4): regular holes, a summable bound of the densities. -/
theorem string_data (hl : NonlinearTBA μ M.S.s M.g b z l) (hT : LinearTBA μ M.S.s (fun j x => fill (l j x)) T) :
    (∀ n, Reg μ (holes l T (n+1))) ∧ (∀ n x, 0 < T (n+1) x) ∧ (∀ n, Continuous (T (n+1))) ∧
      ∃ r : ℕ → ℝ, (∀ j, 0 ≤ r j) ∧ (∀ j, 1 ≤ j → ∀ᵐ x ∂μ, T j x - holes l T j x ≤ r j) ∧ Summable fun j : ℕ => (j:ℝ) * r j := by
  have C := M.equilibrium_comp z b
  have eT : ∀ n, T (n+1) = M.T z b (n+1) := fun n => funext fun x => (M.solution_eq hl hT (by omega) x).2
  refine ⟨fun n => ?_, fun n x => ?_, fun n => ?_, ?_⟩
  · rw [holes_eq hl hT]
    exact ⟨M.H_cont z b (n+1), C.int n, (M.H_bm z b (n+1)).bdd⟩
  · rw [eT]
    exact (M.H_pos z b n x).trans (M.H_lt z b n x)
  · rw [eT]
    cases n with
    | zero => rw [C.T_eq_one]; exact M.S.cont.add (M.S.cv_continuous (M.H_bm z b 2))
    | succ n => rw [C.T_eq_succ]; exact (M.S.cv_continuous (M.H_bm z b (n+1))).add (M.S.cv_continuous (M.H_bm z b (n+3)))
  · obtain ⟨D, hD0, hD⟩ := rho_harnack hl hT
    have hd := Densities.of_competitor (equilibrium_competitor M hl hT)
    refine ⟨fun j => D * |∫ y, (T j y - holes l T j y) ∂μ|, fun j => by positivity,
      fun j hj => Eventually.of_forall fun x => ?_, ?_⟩
    · exact (hD j hj x).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hD0)
    · refine (hd.summ.abs.mul_left D).congr fun j => ?_
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)]; ring

end Equilibrium

/-- The potential of the measure (1.6) at Δ = 1. -/
theorem pot_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ} (hl : NonlinearTBA volume lineModel.S.s lineModel.g b z l)
    (hT : LinearTBA volume lineModel.S.s (fun j x => fill (l j x)) T) :
    lineHeights.Pot (holes l T) (VL (target volume 1 (fun j x => T j x - holes l T j x) ptL)) := by
  obtain ⟨hH, -, -, r, r0, hr, hs⟩ := string_data hl hT
  have D := Densities.of_competitor (equilibrium_competitor lineModel hl hT)
  haveI : IsFiniteMeasure (strM (volume : Measure ℝ) 1 fun j x => T j x - holes l T j x) := strM_finite D.intρ D.nonneg D.summ
  have hW := fun x u₁ u₂ => line_W r0 hr hs x u₁ u₂
  have hc := (line_cont r0 hr hs).1
  exact ⟨hc, fun x u => Heights.string_even hW x u, fun n y hy x =>
    Heights.string_diff (h := lineHeights) lineJoint D hH (strM_lattice r0 hr hs) hc hW n hy x⟩

/-- The potential of the measure (1.6) for Δ > 1. -/
theorem pot_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) :
    (circHeights Δ hΔ).Pot (holes l T) (VC (target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x)
      fun x v => (Sum.inl (x, v) : Cyl))) := by
  obtain ⟨hH, -, -, r, r0, hr, hs⟩ := string_data (M := circleModel Δ hΔ) hl hT
  have D := Densities.of_competitor (equilibrium_competitor (circleModel Δ hΔ) hl hT)
  haveI : IsFiniteMeasure (strM (volume : Measure Circ) (Real.arcosh Δ) fun j x => T j x - holes l T j x) :=
    strM_finite D.intρ D.nonneg D.summ
  have hW := fun x u₁ u₂ => circ_W (t := Real.arcosh Δ) hΔ r0 hr hs x u₁ u₂
  have hc := (circ_cont (t := Real.arcosh Δ) r0 hr hs).1
  exact ⟨hc, fun x u => Heights.string_even hW x u, fun n y hy x =>
    Heights.string_diff (h := circHeights Δ hΔ) (circJoint hΔ) D hH (strM_lattice r0 hr hs) hc hW n hy x⟩

theorem ULine_cont0 {x : ℝ} (hx : x ≠ 0) : ContinuousAt (ULine x) 0 := by
  have e : ULine x = fun u : ℝ => Real.log ‖((x:ℂ) + u * Complex.I) / 2‖ := rfl
  rw [e]
  refine ContinuousAt.log (by fun_prop) ?_
  simpa using hx

theorem UCirc_cont0 {x : Circ} (hx : x ≠ 0) : ContinuousAt (UCirc x) 0 := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h1 := Lim.cosh_sub_cos_pos (a := x) (b := 0) (u := 0) (v := 0) fun h => hx (h.1.trans (AddCircle.coe_zero _))
  have e : UCirc (x : Circ) = fun u : ℝ => Real.log ((Real.cosh u - Real.cos x) / 2) / 2 := funext fun u => by
    rw [UCirc_coe, USin_eq]
  change ContinuousAt (UCirc (x : Circ)) 0
  rw [e]
  refine ContinuousAt.div_const (ContinuousAt.log (by fun_prop) ?_) 2
  rw [sub_zero, sub_zero] at h1
  exact (div_pos h1 two_pos).ne'

/-- 𝓛_β(x) = log|φ(x+iβ)| - V(x+i(β-1)) - V(x+i(β+1)), φ(w) = w/2, for an edge of height β at Δ = 1. -/
def edgeLine (V : ℝ → ℝ → ℝ) (x β : ℝ) : ℝ :=
  Real.log ‖((x:ℂ) + β * Complex.I) / 2‖ - V x (β - 1) - V x (β + 1)

/-- 𝓛_β(x) = log|φ(x+iβ)| - V(x+i(β-t)) - V(x+i(β+t)), φ(w) = sin(w/2), for an edge of height β and Δ > 1. -/
def edgeCirc (t : ℝ) (V : Circ → ℝ → ℝ) (x β : ℝ) : ℝ :=
  Real.log ‖Complex.sin (((x:ℂ) + β * Complex.I) / 2)‖ - V x (β - t) - V x (β + t)

/-- **Strict comparison of the edges at Δ = 1.**  Let V be the potential of the measure (1.6) at the solution of (4.2)-(4.4).
Then V is continuous, 𝓛_β(x) increases strictly with |β| on every class of heights ±β + 2ℤ, and near the tie of the edges ±j and
of the edges ±(j+2) the difference B(x,y) is at least 4cos(πy/2)T_{j+1}(x), also at y = 0.  Hence B has a uniform positive lower
bound for finitely many j, x in a compact set and |y| ≤ y₀ < 1. -/
theorem tie_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T) {V : ℝ → ℝ → ℝ}
    (hV : V = VL (target volume 1 (fun j x => T j x - holes l T j x) fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ))) :
    Continuous (fun q : ℝ × ℝ => V q.1 q.2) ∧
    (∀ x β β' : ℝ, |β| < |β'| → (∃ k : ℤ, β' = β + 2 * k ∨ β' = -β + 2 * k) → ¬ (β = 0 ∧ x = 0) →
      edgeLine V x β < edgeLine V x β') ∧
    (∀ (j : ℕ) (x y : ℝ), |y| < 1 → ¬ (j = 0 ∧ x = 0 ∧ y = 0) → 4 * Real.cos (π * y / 2) * T (j+1) x ≤
      min (edgeLine V x (((j:ℝ) + 2) + y)) (edgeLine V x (-((j:ℝ) + 2) + y)) -
        max (edgeLine V x ((j:ℝ) + y)) (edgeLine V x (-(j:ℝ) + y))) ∧
    (∀ K : Set ℝ, IsCompact K → ∀ (N : ℕ) (y₀ : ℝ), y₀ < 1 → ∃ c, 0 < c ∧ ∀ j ≤ N, ∀ x ∈ K, ∀ y, |y| ≤ y₀ →
      ¬ (j = 0 ∧ x = 0 ∧ y = 0) → c ≤ min (edgeLine V x (((j:ℝ) + 2) + y)) (edgeLine V x (-((j:ℝ) + 2) + y)) -
        max (edgeLine V x ((j:ℝ) + y)) (edgeLine V x (-(j:ℝ) + y))) ∧
    ∀ (j : ℕ) (x : ℝ), HasDerivAt (fun y => edgeLine V x (((j:ℝ) + 1) + y) - edgeLine V x (((j:ℝ) + 1) - y))
      (2 * π * T (j+1) x) 0 := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  rw [← hs] at hl hT
  have P : lineHeights.Pot (holes l T) V := by rw [hV]; exact pot_isotropic hl hT
  have C := comp_solution lineModel hl hT
  obtain ⟨-, hp, hc, -⟩ := string_data hl hT
  have ht : lineHeights.t = 1 := rfl
  have e : ∀ x β, edgeLine V x β = lineHeights.edgeL V x β := fun x β => rfl
  have e0 : ∀ y, π / (2 * 1) * y = π * y / 2 := fun y => by ring
  simp only [e]
  refine ⟨P.cont, fun x β β' h1 h2 h3 => ?_, fun j x y hy hx => ?_, fun K hK N y₀ hy₀ => ?_, fun j x => ?_⟩
  · refine Heights.edgeL_lt P C ULine_even (fun x hx => ULine_cont0 hx) hp h1 ?_ h3
    simpa only [ht, mul_one] using h2
  · have h1 := Heights.tie_margin P C ULine_even (fun x hx => ULine_cont0 hx) j (y := y) hy x hx
    rw [ht, e0, mul_one, mul_one, mul_one] at h1
    push_cast at h1
    exact h1
  · obtain ⟨c, h1, h2⟩ := Heights.tie_uniform P C ULine_even (fun x hx => ULine_cont0 hx) hp hc hK N (y₀ := y₀) hy₀
    refine ⟨c, h1, fun j hj x hx y hy hne => ?_⟩
    have h3 := h2 j hj x hx y hy hne
    rw [ht, mul_one, mul_one] at h3
    push_cast at h3
    exact h3
  · have h1 := Heights.edgeL_deriv P C j x
    rw [ht, mul_one] at h1
    push_cast at h1
    exact h1

/-- **Strict comparison of the edges for Δ > 1.**  The same with φ(w) = sin(w/2), t = arcosh Δ, and the heights ±β + 2tℤ. -/
theorem tie_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T) {V : Circ → ℝ → ℝ} {t : ℝ}
    (ht : t = Real.arcosh Δ)
    (hV : V = VC (target volume t (fun j x => T j x - holes l T j x) fun x v => (Sum.inl (x, v) : Cyl))) :
    Continuous (fun q : Circ × ℝ => V q.1 q.2) ∧
    (∀ x β β' : ℝ, |β| < |β'| → (∃ k : ℤ, β' = β + 2 * k * t ∨ β' = -β + 2 * k * t) → ¬ (β = 0 ∧ (x : Circ) = 0) →
      edgeCirc t V x β < edgeCirc t V x β') ∧
    (∀ (j : ℕ) (x y : ℝ), |y| < t → ¬ (j = 0 ∧ (x : Circ) = 0 ∧ y = 0) → 4 * t * Real.cos (π * y / (2*t)) * T (j+1) x ≤
      min (edgeCirc t V x (((j:ℝ) + 2) * t + y)) (edgeCirc t V x (-(((j:ℝ) + 2) * t) + y)) -
        max (edgeCirc t V x (j * t + y)) (edgeCirc t V x (-(j * t) + y))) ∧
    (∀ (N : ℕ) (y₀ : ℝ), y₀ < t → ∃ c, 0 < c ∧ ∀ j ≤ N, ∀ x y : ℝ, |y| ≤ y₀ → ¬ (j = 0 ∧ (x : Circ) = 0 ∧ y = 0) →
      c ≤ min (edgeCirc t V x (((j:ℝ) + 2) * t + y)) (edgeCirc t V x (-(((j:ℝ) + 2) * t) + y)) -
        max (edgeCirc t V x (j * t + y)) (edgeCirc t V x (-(j * t) + y))) ∧
    ∀ (j : ℕ) (x : ℝ), HasDerivAt (fun y => edgeCirc t V x (((j:ℝ) + 1) * t + y) - edgeCirc t V x (((j:ℝ) + 1) * t - y))
      (2 * π * T (j+1) x) 0 := by
  subst ht
  have P : (circHeights Δ hΔ).Pot (holes l T) V := by rw [hV]; exact pot_easyAxis hΔ hl hT
  have C := comp_solution (circleModel Δ hΔ) hl hT
  obtain ⟨-, hp, hc, -⟩ := string_data (M := circleModel Δ hΔ) hl hT
  have ht : (circHeights Δ hΔ).t = Real.arcosh Δ := rfl
  have e : ∀ x β : ℝ, edgeCirc (Real.arcosh Δ) V x β = (circHeights Δ hΔ).edgeL V (x : Circ) β := fun x β => rfl
  have e0 : ∀ y, π / (2 * Real.arcosh Δ) * y = π * y / (2 * Real.arcosh Δ) := fun y => by ring
  simp only [e]
  refine ⟨P.cont, fun x β β' h1 h2 h3 => ?_, fun j x y hy hx => ?_, fun N y₀ hy₀ => ?_, fun j x => ?_⟩
  · exact Heights.edgeL_lt P C UCirc_even (fun x hx => UCirc_cont0 hx) hp h1 h2 h3
  · have h1 := Heights.tie_margin P C UCirc_even (fun x hx => UCirc_cont0 hx) j (y := y) hy (x : Circ) hx
    rw [ht, e0] at h1
    push_cast at h1
    exact h1
  · obtain ⟨c, h1, h2⟩ := Heights.tie_uniform P C UCirc_even (fun x hx => UCirc_cont0 hx) hp hc (isCompact_univ) N (y₀ := y₀) hy₀
    refine ⟨c, h1, fun j hj x y hy hne => ?_⟩
    have h3 := h2 j hj (x : Circ) (mem_univ _) y hy hne
    rw [ht] at h3
    push_cast at h3
    exact h3
  · have h1 := Heights.edgeL_deriv P C j (x : Circ)
    rw [ht] at h1
    push_cast at h1
    exact h1

#print axioms tie_isotropic
#print axioms tie_easyAxis
end XXZ.AnnalsGibbs.TBA.Axis
