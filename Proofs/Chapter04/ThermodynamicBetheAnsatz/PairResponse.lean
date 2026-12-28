import AnnalsGibbs.ClaudeTBASource
import AnnalsGibbs.ClaudeTBAPlaneTop
import AnnalsGibbs.ClaudeTBAScatD

/-!
The easy plane, Section 4.4: values in the first row and the response to an additional pair of
dimension D_k.  On a finite table (I - 𝒦q)u = a^{(k)} has exactly one bounded solution, and the
pairing with the density equation gives
  f_{D_k} = -s_α * r'_1 + Σ_j H_j * a_j^{(k)},
the function whose transform is the multiplier of (4.28).
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞} {J : ℕ}

/-! ### The first row -/

/-- h_1⁰ = 2 log(2 cosh(z/2)), also when the first row is terminal. -/
theorem h_first (α z : ℝ) : hP α z 1 (lP0 α z 1) = 2 * Real.log (2 * Real.cosh (z/2)) := by
  have h := hP_shift α z (j := 1) le_rfl 0
  rw [add_zero, phi_zero, add_zero] at h
  rw [h]
  change 2 * Real.log (chi z (1+1) / chi z 1) = _
  rw [show 1 + 1 = 0 + 2 from rfl, chi_rec, chi_one, chi_zero]
  simp

/-- (s_α * h_1⁰)(0) = log(2 cosh(z/2)). -/
theorem zero_temperature_first (h0 : 0 < α) (z : ℝ) :
    conv (sP α) (fun _ => hP α z 1 (lP0 α z 1)) 0 = Real.log (2 * Real.cosh (z/2)) := by
  rw [(half_sP h0).conv_const, h_first]; ring

/-- P(0, z) = log(2 cosh(z/2)). -/
theorem Pr_zero (h0 : 0 < α) (h : α ≤ 1/2) (z : ℝ) : Pr α 0 z = Real.log (2 * Real.cosh (z/2)) := by
  have h1 := dev_norm h0 h 0 z 1
  rw [abs_zero, mul_zero, zero_mul] at h1
  have h2 : dev α 0 z 1 = 0 := norm_le_zero_iff.1 h1
  unfold Pr
  rw [zero_mul, sub_zero, h2, ← zero_temperature_first h0 z]
  congr 1
  funext x
  change hP α z 1 (lP0 α z 1 + 0) = _
  rw [add_zero]

/-- The function with transform 2 C_d S_y, for |y| + |d| ≤ 1. -/
def KK2 (y d x : ℝ) : ℝ := KK (y + d) x + KK (y - d) x

theorem ci_KK2 {y d : ℝ} (h : |y| + |d| ≤ 1) : CI (KK2 y d) :=
  (ci_KK ((abs_add_le _ _).trans h)).add (ci_KK ((abs_sub _ _).trans h))

theorem ft_KK2 {y d : ℝ} (h1 : |y + d| < 1) (h2 : |y - d| < 1) (k : ℝ) :
    ft (KK2 y d) k = ((2 * Ch d k * Sh y k : ℝ) : ℂ) := by
  unfold KK2
  rw [ft_add (ci_KK h1.le).int (ci_KK h2.le).int, ft_KK h1, ft_KK h2]
  have h3 := Sh_add y d k
  rw [← Complex.ofReal_add, h3]

/-- The linear coefficient of (s_α * R_1)(0) for the thermal pairs: with -r'_1 = 2 C_{1-2α} S_α one
has 2π sin(a) (s_α * (-r'_1))(0) = e_* - Δ. -/
theorem thermal_first (h0 : 0 < α) (h : α ≤ 1/2) :
    (∀ k, ft (KK2 α (1-2*α)) k = ((-rs α k 1 1 : ℝ) : ℂ)) ∧
    2 * π * Real.sin (π * α) * conv (sP α) (KK2 α (1-2*α)) 0 = eStar α - Real.cos (π * α) := by
  have a1 : |α + (1 - 2*α)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have a2 : |α - (1 - 2*α)| < 1 := by rw [abs_lt]; constructor <;> linarith
  have a3 : |1 - α| < 1 := by rw [abs_lt]; constructor <;> linarith
  have a4 : |1 - 2*α| < 1 := by rw [abs_lt]; constructor <;> linarith
  have e0 : ∀ k, rs α k 1 1 = -2 * Ch (1-2*α) k * Sh α k := fun k => by
    rw [rs_le le_rfl]
    have e1 : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
    have e2 : Ms α k 1 = Sh α k := by
      change 1 * Sh (1 - (1 - α)) k = _; rw [sub_sub_cancel, one_mul]
    rw [e1, e2]
  have hf : CI (KK2 α (1-2*α)) := (ci_KK a1.le).add (ci_KK a2.le)
  refine ⟨fun k => by rw [ft_KK2 a1 a2, e0]; push_cast; ring, ?_⟩
  -- s_α * (-r'_1) = 2 s_α * K_{1-α} - K_{1-2α}
  have key : conv (sP α) (KK2 α (1-2*α)) =
      fun x => 2 * conv (sP α) (KK (1-α)) x + (-1) * KK (1-2*α) x := by
    have c1 := CI.conv (half_sP h0) hf
    have c2 := (CI.conv (half_sP h0) (ci_KK a3.le)).smul 2
    have c3 := (ci_KK a4.le).smul (-1)
    refine ft_inj c1 (c2.add c3) fun k => ?_
    rw [ft_conv (den_sP h0).ci.int hf.int, ft_add c2.int c3.int, ft_smul, ft_smul,
      ft_conv (den_sP h0).ci.int (ci_KK a3.le).int, ft_sP h0, ft_KK a3, ft_KK a4, ft_KK2 a1 a2]
    have h1 := thermal_source α k
    rw [e0] at h1
    have h2 : 1 / (2 * Ch α k) * (2 * Ch (1-2*α) k * Sh α k) =
        2 * (1 / (2 * Ch α k) * Sh (1-α) k) + (-1) * Sh (1-2*α) k := by linear_combination -h1
    have h3 := congrArg (fun t : ℝ => (t : ℂ)) h2
    push_cast at h3 ⊢
    exact h3
  rw [key]
  have h1 := thermal_delta h0 h
  unfold eStar
  linear_combination -h1

/-! ### The linear equation with a bounded source -/

/-- The fillings of a finite table are admissible. -/
theorem qE_fill (h : Complete α J) (b z : ℝ) : (tableSys h.toAdm).Fill fun j =>
    if 1 ≤ j ∧ j ≤ J then qE α b z j else 0 where
  nonneg j x := by
    split_ifs
    · exact fl_nonneg (wt_wt α j z) _
    · exact le_rfl
  le_one j hj x := by
    split_ifs with h1
    · have hlt : j < J := by
        rcases hj with h2 | h2
        · exact h2
        · exact absurd h.d_last h2
      exact fl_le_one (wt_wt α j z) (ite_eq_right (h.d_pos j h1.1 hlt).ne') _
    · exact zero_le_one
  le_two j x := by
    split_ifs
    · exact fl_le_two (wt_wt α j z) _
    · exact zero_le_two

/-- For bounded sources A the equation u = A + 𝒦(q u) has exactly one bounded solution on a finite
table, and ⟨e₁ s_α, q u⟩ = Σ_j ⟨H_j, A_j⟩. -/
theorem lin_response (h : Complete α J) (b z : ℝ) (A : ℕ → ℝ →ᵇ ℝ) :
    ∃ u : ℕ → ℝ →ᵇ ℝ,
      (∀ j, 1 ≤ j → j ≤ J → ∀ x, u j x = A j x +
        KP α J (fun i y => qP α z i (lE α b z i y) * u i y) j x) ∧
      (∀ u' : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → ∀ x, u' j x = A j x +
        KP α J (fun i y => qP α z i (lE α b z i y) * u' i y) j x) → ∀ j, 1 ≤ j → j ≤ J → u' j = u j) ∧
      conv (sP α) (fun y => qP α z 1 (lE α b z 1 y) * u 1 y) 0 =
        ∑ j ∈ Finset.range J, ∫ x, (hole α b z (j+1)).fn x * A (j+1) x := by
  have hL := h.isLen
  set S := tableSys h.toAdm with hS
  set q : ℕ → ℝ →ᵇ ℝ := fun j => if 1 ≤ j ∧ j ≤ J then qE α b z j else 0 with hq
  have hF : S.Fill q := qE_fill h b z
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  have hq1 : ∀ j, 1 ≤ j → j ≤ J → ∀ x, q j x = qP α z j (lE α b z j x) := fun j h1 h2 x => by
    have : q j = qE α b z j := ite_eq_left ⟨h1, h2⟩
    rw [this, qE_apply α b z h1]
  have hK : ∀ Y : ℕ → ℝ →ᵇ ℝ, Y 0 = 0 → ∀ j, 1 ≤ j → j ≤ J → S.K repB Y j = KB α J Y j := by
    intro Y h0 j h1 h2
    rw [KB_eq h.toAdm le_rfl h0 h1 h2, ite_eq_right fun h3 => lt_irrefl _ h3.2, add_zero]
  obtain ⟨Y, h0, hY⟩ := S.lin_exists repB hF fun j => q j * A j
  -- the equation for u = A + 𝒦 Y
  have hu : ∀ j, 1 ≤ j → j ≤ J → Y j = q j * (A j + KB α J Y j) := fun j h1 h2 => by
    rw [mul_add]
    have := hY j h1 h2
    rw [hK Y h0 j h1 h2] at this
    exact this
  -- 𝒦 of a table given by fillings times u
  have hKP : ∀ u Z : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → Z j = q j * u j) → ∀ j, 1 ≤ j → j ≤ J →
      ∀ x, KP α J (fun i y => qP α z i (lE α b z i y) * u i y) j x = KB α J Z j x := by
    intro u Z hZ j h1 h2 x
    rw [← KP_KB hL h1 (cast h2)]
    refine KP_congr (fun i h3 h4 y => ?_) h1 (cast h2) x
    have h4' : i ≤ J := by exact_mod_cast h4
    rw [hZ i h3 h4', mul_apply, hq1 i h3 h4']
  refine ⟨fun j => A j + KB α J Y j, fun j h1 h2 x => ?_, fun u' hu' j h1 h2 => ?_, ?_⟩
  · rw [hKP _ Y hu j h1 h2 x]; rfl
  · -- uniqueness
    let Y' : ℕ → ℝ →ᵇ ℝ := fun j => if j = 0 then 0 else q j * u' j
    have hY0 : Y' 0 = 0 := ite_eq_left rfl
    have hY1 : ∀ j, 1 ≤ j → j ≤ J → Y' j = q j * u' j := fun j h1 _ => ite_eq_right (by omega)
    have hu2 : ∀ j, 1 ≤ j → j ≤ J → u' j = A j + KB α J Y' j := fun j h1 h2 =>
      BoundedContinuousFunction.ext fun x => by
        rw [hu' j h1 h2 x, hKP u' Y' hY1 j h1 h2 x]; rfl
    have hY' : ∀ i, 1 ≤ i → i ≤ J → Y' i = q i * A i + repB.mu (q i) (S.K repB Y' i) := by
      intro i h3 h4
      rw [hK Y' hY0 i h3 h4]
      change _ = q i * A i + q i * KB α J Y' i
      rw [← mul_add, ← hu2 i h3 h4, hY1 i h3 h4]
    have he : ∀ i, i ≤ J → Y' i = Y i := fun i hi => S.lin_unique repB hF hY0 h0 hY' hY hi
    rw [hu2 j h1 h2]
    congr 1
    exact KB_congr (fun i _ h4 => he i (by exact_mod_cast h4)) h1 (cast h2)
  · -- the pairing with the densities
    obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
    have hP := planeSol hL.pos hL.le_half b z
    rw [← hL.eq_len] at hP
    have h1 := (eqComp hL b z).pair hL Y t le_rfl
    rw [ite_eq_right (lt_irrefl _), sub_zero] at h1
    have h2 : conv (sP α) (fun y => qP α z 1 (lE α b z 1 y) * (A 1 + KB α (t+1:ℕ) Y 1) y) 0 =
        ∫ x, sP α x * Y 1 x := by
      rw [conv_zero]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only
      rw [hu 1 le_rfl (by omega), mul_apply, hq1 1 le_rfl (by omega)]
    rw [h2, ← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h3 : j + 1 ≤ t + 1 := by have := Finset.mem_range.1 hj; omega
    have h4 : 1 ≤ j + 1 := by omega
    have iT : Integrable fun x => TE α b z (j+1) x * Y (j+1) x :=
      ((tot α b z (j+1)).integrable).mul_bdd (c := ‖Y (j+1)‖)
        (map_continuous (Y (j+1))).aestronglyMeasurable
        (Eventually.of_forall fun x => (Y (j+1)).norm_coe_le_norm x)
    have iH : ∀ f : ℝ →ᵇ ℝ, Integrable fun x => (hole α b z (j+1)).fn x * f x := fun f =>
      ((hole α b z (j+1)).integrable).mul_bdd (c := ‖f‖) (map_continuous f).aestronglyMeasurable
        (Eventually.of_forall fun x => f.norm_coe_le_norm x)
    have e1 : ∫ x, holes ((t+1:ℕ):ℕ∞) (TE α b z) (rhoE ((t+1:ℕ):ℕ∞) α b z)
        (tauE ((t+1:ℕ):ℕ∞) α b z) (j+1) x * KP α ((t+1:ℕ):ℕ∞) (fun i => Y i) (j+1) x =
          ∫ x, (hole α b z (j+1)).fn x * KB α ((t+1:ℕ):ℕ∞) Y (j+1) x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [holes_eq hL b z h4 (cast h3) x, KP_KB hL h4 (cast h3)])
    rw [e1, ← integral_sub iT (iH _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    have h5 := hP.hole (j+1) h4 (cast h3) x
    have h6 : Y (j+1) x = q (j+1) x * (A (j+1) x + KB α ((t+1:ℕ):ℕ∞) Y (j+1) x) := by
      conv_lhs => rw [hu (j+1) h4 h3]
      rfl
    rw [h6, hq1 (j+1) h4 h3, h5]
    change (tot α b z (j+1)).fn x * _ - _ = qP α z (j+1) (lE α b z (j+1) x) * (tot α b z (j+1)).fn x * _
    change _ - qP α z (j+1) (lE α b z (j+1) x) * (tot α b z (j+1)).fn x * _ = _
    ring

/-! ### The response to one additional pair -/

theorem ft_kap {y x : ℝ} (hy : 0 ≤ y) (hx : y < x) (k : ℝ) :
    ft (kap y x) k = ((Ch y k / Ch x k : ℝ) : ℂ) := fourier_kap hy hx k

/-- Convolutions of continuous bounded integrable functions. -/
theorem CI.conv_ci {f g : ℝ → ℝ} (hf : CI f) (hg : CI g) : CI (Plane.conv f g) := by
  obtain ⟨C, hC⟩ := hf.bdd
  refine ⟨?_, (conv_L1_le hf.int hg.int).1, _, conv_sup_le hC hg.int⟩
  refine continuous_of_dominated (bound := fun y => C * |g y|) (fun x => ?_) (fun x => ?_)
    (hg.int.abs.const_mul C) (Eventually.of_forall fun y => ?_)
  · exact ((hf.cont.comp (continuous_const.sub continuous_id)).mul hg.cont).aestronglyMeasurable
  · refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  · exact (hf.cont.comp (continuous_id.sub continuous_const)).mul continuous_const

/-- The kernels a_j^{(k)} of (4.30): -2σ_k s_{c_k} for j = k, the kernel of
-σ_j C_{d_k}/(C_{c_j} C_{d_j}) at the interchanges j < k, and zero otherwise. -/
def aker (α : ℝ) (k j : ℕ) (x : ℝ) : ℝ :=
  if j = k then -(row α k).σ * 2 * sP (row α k).c x
  else if j < k ∧ (row α j).sw then
    -(row α j).σ * 2 * conv (sP (row α j).d) (kap (row α k).d (row α j).c) x else 0

/-- The remainders decrease along the table. -/
theorem A_succ_le (h : Adm α J) {i : ℕ} (h2 : i < J) : (row α (i+1)).A ≤ (row α i).A := by
  have hI := h.inv i h2.le
  rw [row_succ h.le_half, Step.next_A]
  exact max_le hI.c_le (by unfold Step.d; linarith [hI.c_pos])

theorem A_anti (h : Adm α J) {i j : ℕ} (h1 : i ≤ j) (h2 : j ≤ J) : (row α j).A ≤ (row α i).A := by
  induction j, h1 using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih => exact (A_succ_le h (by omega)).trans (ih (by omega))

/-- After an interchange at j < k one has d_k < c_j. -/
theorem d_lt_of_sw (h : Adm α J) {j k : ℕ} (h1 : j < k) (h2 : k ≤ J) (hs : (row α j).sw) :
    (row α k).d < (row α j).c := by
  have hI := h.inv k h2
  have h3 := A_anti h (i := j+1) (by omega) h2
  rw [row_succ h.le_half, Step.next_A, max_eq_left hs.2.le] at h3
  have h4 : (row α k).d = (row α k).A - (row α k).c := rfl
  linarith [hI.c_pos]

theorem aker_ci (h : Adm α J) {k : ℕ} (h2 : k ≤ J) (j : ℕ) : CI (aker α k j) := by
  unfold aker
  by_cases h3 : j = k
  · simp only [ite_eq_left h3]
    exact (den_sP (h.inv k h2).c_pos).ci.smul _
  · simp only [ite_eq_right h3]
    refine CI.ite fun h4 => ?_
    exact (CI.conv (half_sP h4.2.1) (den_kap (h.inv k h2).d_nonneg (d_lt_of_sw h h4.1 h2 h4.2)).ci).smul _

/-- The transform of a_j^{(k)}. -/
theorem ft_aker (h : Adm α J) {k : ℕ} (h2 : k ≤ J) (j : ℕ) (x : ℝ) :
    ft (aker α k j) x = (as α x k j : ℂ) := by
  unfold aker as
  by_cases h3 : j = k
  · simp only [ite_eq_left h3]
    rw [ft_smul, ft_sP (h.inv k h2).c_pos]
    have := Ch_ne (row α k).c x
    push_cast; field_simp
  · simp only [ite_eq_right h3]
    by_cases h4 : j < k ∧ (row α j).sw
    · simp only [ite_eq_left h4]
      have hd := (h.inv k h2).d_nonneg
      have hlt := d_lt_of_sw h h4.1 h2 h4.2
      rw [ft_smul, ft_conv (den_sP h4.2.1).ci.int (den_kap hd hlt).ci.int, ft_sP h4.2.1, ft_kap hd hlt]
      have a1 := Ch_ne (row α j).c x
      have a2 := Ch_ne (row α j).d x
      push_cast; field_simp
    · simp only [ite_eq_right h4]
      rw [ft_zero]; simp

/-- f_{D_k} = -s_α * r'_1 + Σ_j H_j * a_j^{(k)} as a function, with -r'_1 = 2 C_{d_k} S_α. -/
def fDf (α : ℝ) (H : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  conv (sP α) (KK2 α (row α k).d) x + ∑ j ∈ Finset.range k, conv (H (j+1)) (aker α k (j+1)) x

/-- X_{D_k} = f_{D_k} + σ_k K_{d_k}. -/
def XDf (α : ℝ) (H : ℕ → ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  fDf α H k x + (row α k).σ * KK (row α k).d x

theorem d_first_bound (h : Adm α J) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ J) :
    |α + (row α k).d| < 1 ∧ |α - (row α k).d| < 1 := by
  have hI := h.inv k h2
  have h3 := A_anti h h1 h2
  have h4 : (row α 1).A = 1 - α := rfl
  have h5 : (row α k).d = (row α k).A - (row α k).c := rfl
  have h6 := hI.d_nonneg
  have h7 := hI.c_pos
  have h8 := h.pos
  have h9 := h.le_half
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

/-- The transforms of these functions are the multipliers of (4.28). -/
theorem ft_fDf (h : Complete α J) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ J) {H : ℕ → ℝ → ℝ}
    (hH : ∀ j, 1 ≤ j → j ≤ J → CI (H j)) {F : ℕ → ℂ} (x : ℝ)
    (hF : ∀ j, 1 ≤ j → j ≤ J → F j = ft (H j) x) :
    ft (fDf α H k) x = fD α x F k ∧ ft (XDf α H k) x = XD α x F k := by
  have hA := h.toAdm
  obtain ⟨b1, b2⟩ := d_first_bound hA h1 h2
  have hK2 : CI (KK2 α (row α k).d) := (ci_KK b1.le).add (ci_KK b2.le)
  have c1 := CI.conv (half_sP hA.pos) hK2
  have c2 : ∀ j ∈ Finset.range k, CI (conv (H (j+1)) (aker α k (j+1))) := fun j hj => by
    have h3 := Finset.mem_range.1 hj
    exact (hH (j+1) (by omega) (by omega)).conv_ci (aker_ci hA h2 (j+1))
  have c3 := CI.sum _ c2
  have e1 : ft (fDf α H k) x = fD α x F k := by
    unfold fDf
    rw [ft_add c1.int c3.int, ft_sum _ (fun j hj => (c2 j hj).int), ft_conv (den_sP hA.pos).ci.int hK2.int,
      ft_sP hA.pos, ft_KK2 b1 b2, fD_source h.isLen x F h1, Finset.sum_range_succ', ite_eq_right (by omega),
      add_zero]
    congr 1
    · have e2 : rs α x k 1 = -2 * Ch (row α k).d x * Sh α x := by
        rw [rs_le h1]
        change _ * (1 * Sh (1 - (1 - α)) x) = _
        rw [sub_sub_cancel, one_mul]
      rw [e2]; push_cast; ring
    · refine Finset.sum_congr rfl fun j hj => ?_
      have h3 := Finset.mem_range.1 hj
      rw [ite_eq_left (by omega), ft_conv (hH (j+1) (by omega) (by omega)).int (aker_ci hA h2 (j+1)).int,
        ft_aker hA h2, hF (j+1) (by omega) (by omega)]
  refine ⟨e1, ?_⟩
  have hd : |(row α k).d| < 1 := by
    have hI := hA.inv k h2
    have h4 := A_anti hA h1 h2
    have h5 : (row α 1).A = 1 - α := rfl
    have h6 : (row α k).d = (row α k).A - (row α k).c := rfl
    have h7 := hI.d_nonneg
    have h8 := hI.c_pos
    have h9 := hA.pos
    rw [abs_lt]; constructor <;> linarith
  have c4 : Integrable (fDf α H k) := (c1.add c3).int
  unfold XDf XD
  rw [ft_add c4 ((ci_KK hd.le).smul _).int, ft_smul, ft_KK hd, e1]

/-- The sum of (4.30) over all rows of the table, since a_j^{(k)} = 0 for j > k. -/
theorem aker_sum (H : ℕ → ℝ → ℝ) {k : ℕ} (h2 : k ≤ J) (y : ℝ) :
    ∑ j ∈ Finset.range J, ∫ x, H (j+1) x * aker α k (j+1) (y - x) =
      ∑ j ∈ Finset.range k, conv (H (j+1)) (aker α k (j+1)) y := by
  have e : ∀ j, conv (H (j+1)) (aker α k (j+1)) y = ∫ x, H (j+1) x * aker α k (j+1) (y - x) := by
    intro j
    rw [conv_comm]
    exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)
  rw [Finset.sum_congr rfl fun j _ => e j]
  refine (Finset.sum_subset (Finset.range_mono h2) fun j _ h3 => ?_).symm
  have h4 : ¬ j < k := fun h => h3 (Finset.mem_range.2 h)
  have h5 : ∀ x, aker α k (j+1) (y - x) = 0 := fun x => by
    unfold aker
    rw [ite_eq_right (by omega), ite_eq_right fun h => by omega]
  simp only [h5, mul_zero, integral_zero]

/-- A bounded continuous function reflected at y/2. -/
def refl {f : ℝ → ℝ} (hf : CI f) (y : ℝ) : ℝ →ᵇ ℝ :=
  hf.toB.compContinuous ⟨fun x => y - x, continuous_const.sub continuous_id⟩

theorem refl_apply {f : ℝ → ℝ} (hf : CI f) (y x : ℝ) : refl hf y x = f (y - x) := rfl

/-- The response of the free energy to one additional pair of dimension D_k on a finite table:
u' = a^{(k)} + 𝒦(q u') has exactly one bounded solution, and
f_{D_k}(y) = (s_α * (-r'_1))(y) + (s_α * q_1 u'_1)(0) at the equilibrium densities. -/
theorem pair_response (h : Complete α J) (b z : ℝ) {k : ℕ} (h2 : k ≤ J) (y : ℝ) :
    ∃ u : ℕ → ℝ →ᵇ ℝ,
      (∀ j, 1 ≤ j → j ≤ J → ∀ x, u j x = aker α k j (y - x) +
        KP α J (fun i w => qP α z i (lE α b z i w) * u i w) j x) ∧
      (∀ u' : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → ∀ x, u' j x = aker α k j (y - x) +
        KP α J (fun i w => qP α z i (lE α b z i w) * u' i w) j x) → ∀ j, 1 ≤ j → j ≤ J → u' j = u j) ∧
      fDf α (fun j => (hole α b z j).fn) k y =
        conv (sP α) (KK2 α (row α k).d) y +
          conv (sP α) (fun w => qP α z 1 (lE α b z 1 w) * u 1 w) 0 := by
  have hc : ∀ j, CI (aker α k j) := fun j => aker_ci h.toAdm h2 j
  obtain ⟨u, e1, e2, e3⟩ := lin_response h b z fun j => refl (hc j) y
  simp only [refl_apply] at e1 e2 e3
  refine ⟨u, e1, e2, ?_⟩
  rw [e3, aker_sum (fun j => (hole α b z j).fn) h2 y]
  rfl

#print axioms zero_temperature_first
#print axioms Pr_zero
#print axioms thermal_first
#print axioms lin_response
#print axioms ft_fDf
#print axioms pair_response
end XXZ.AnnalsGibbs.TBA.Plane
end
