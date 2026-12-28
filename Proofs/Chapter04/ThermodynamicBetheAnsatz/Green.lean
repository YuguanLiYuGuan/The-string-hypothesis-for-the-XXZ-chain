import AnnalsGibbs.ClaudeTBAConv
import AnnalsGibbs.ClaudeTBAProp43

/-!
Summation by parts for the matrix 𝒦 and the mass identities (4.31), (4.32), (4.38) for
competitors.  A competitor has rowwise integrable densities with 0 ≤ ρ_j ≤ T_j, T = e₁ s_α + 𝒦ᵀ H,
H = T - ρ in ordinary rows, and two species ρ₊, ρ₋ ≤ T with H = T - ρ₊ + ρ₋ in the terminal row.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Even kernels of mass 1/2 -/

/-- Positive even kernels of mass 1/2. -/
structure Half (k : ℝ → ℝ) : Prop where
  den : Den k
  pos : ∀ x, 0 < k x
  even : ∀ x, k (-x) = k x
  half : ∫ x, k x = 1 / 2
  dom : Dom k

namespace Half
variable {k : ℝ → ℝ} (h : Half k)
include h

/-- The kernel as a HalfKernel. -/
def S : HalfKernel ℝ volume where
  s := k
  cont := h.den.cont
  pos := h.pos
  even := h.even
  int := h.den.int
  half := h.half
  dom := by
    obtain ⟨K, hK, h1⟩ := h.dom
    refine ⟨fun u => Real.exp K * k u, h.den.int.const_mul _, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0:ℝ) one_pos] with δ hδ u
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hδ
    have h2 := h1 δ (-u)
    rw [sub_neg_eq_add, neg_neg, add_comm] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (h.pos u).le)
    exact mul_le_of_le_one_right hK hδ.le

theorem conv_eq (f : ℝ → ℝ) (x : ℝ) : conv k f x = h.S.cv f x := (h.S.cv_swap f x).symm

theorem conv_bm (φ : ℝ →ᵇ ℝ) : BM (conv k φ) := by
  rw [funext (h.conv_eq φ)]
  exact h.S.cv_bm ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩

theorem bm (φ : ℝ →ᵇ ℝ) : BM φ := ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩

theorem int_conv {f : ℝ → ℝ} (hf : Integrable f) : Integrable (conv k f) := by
  rw [funext (h.conv_eq f)]; exact h.S.cv_integrable hf

theorem integral_conv {f : ℝ → ℝ} (hf : Integrable f) : ∫ x, conv k f x = 1/2 * ∫ x, f x := by
  rw [funext (h.conv_eq f), h.S.integral_cv hf]; ring

/-- ⟨k*f, φ⟩ = ⟨f, k*φ⟩. -/
theorem pair {f : ℝ → ℝ} (hf : Integrable f) (φ : ℝ →ᵇ ℝ) :
    ∫ x, conv k f x * φ x = ∫ x, f x * conv k φ x := by
  simp only [h.conv_eq]
  rw [h.S.pair_symm hf (h.bm φ)]
  simp only [mul_comm]

theorem conv_const (c x : ℝ) : conv k (fun _ => c) x = c / 2 := by
  rw [h.conv_eq, h.S.cv_const]

end Half

theorem half_sP {c : ℝ} (hc : 0 < c) : Half (sP c) :=
  ⟨den_sP hc, sP_pos hc, sP_neg c, integral_sP hc, dom_sP hc⟩

theorem dP_neg (c d x : ℝ) : dP c d (-x) = dP c d x := by
  unfold dP
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  change sP (min c d) (-x - -y) * kap |c - d| (max c d) (-y) = _
  rw [kap_neg, show -x - -y = -(x - y) by ring, sP_neg]

theorem half_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) : Half (dP c d) :=
  ⟨den_dP hc hd, dP_pos hc hd, dP_neg c d, integral_dP hc hd, dom_dP hc hd⟩

/-! ### Summation by parts -/

variable {α : ℝ} {N : ℕ∞}

theorem IsLen.c_pos (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : 0 < (row α j).c :=
  ((hL.adm h1 h2).inv j le_rfl).c_pos

theorem IsLen.succ_le (_ : IsLen α N) {j : ℕ} (h : (j:ℕ∞) < N) : ((j+1:ℕ):ℕ∞) ≤ N := by
  exact_mod_cast Order.add_one_le_of_lt h

theorem mul_bdd_int {f g : ℝ → ℝ} (hf : Integrable f) (hg : BM g) : Integrable fun x => f x * g x :=
  mul_bm_int hf hg

theorem conv_mul_left (k : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    conv k (fun y => c * f y) x = c * conv k f x := by
  unfold conv
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)

/-- 𝒦ᵀ written out: (𝒦ᵀH)_j = s_{c_j} * H_{j-1} + ε_{j+1} s_{c_{j+1}} * H_{j+1} + δ_j 𝒟 * H_j. -/
theorem KPt_eq (H : ℕ → ℝ → ℝ) (j : ℕ) (x : ℝ) : KPt α N H j x =
    (if 2 ≤ j then 1 * conv (sP (row α j).c) (H (j-1)) x else 0) +
    (if (j:ℕ∞) < N then (row α (j+1)).σ * (row α j).σ *
      conv (sP (row α (j+1)).c) (H (j+1)) x else 0) +
    (if (row α j).sw then 1 * conv (dP (row α j).c (row α j).d) (H j) x else 0) := by
  unfold KPt KP
  simp only [conv_mul_left]
  have h3 := sg_sq α j
  have h4 := sg_sq α (j-1)
  rw [mul_add, mul_add]
  congr 1
  · congr 1
    · split_ifs
      · linear_combination ((row α (j-1)).σ * (row α (j-1)).σ *
          conv (sP (row α j).c) (H (j-1)) x) * h3 + conv (sP (row α j).c) (H (j-1)) x * h4
      · exact mul_zero _
    · split_ifs
      · ring
      · exact mul_zero _
  · split_ifs
    · linear_combination conv (dP (row α j).c (row α j).d) (H j) x * h3
    · exact mul_zero _

theorem piece {p : Prop} [Decidable p] {k f : ℝ → ℝ} (hp : p → Half k ∧ Integrable f) (c : ℝ) (φ : ℝ →ᵇ ℝ) :
    Integrable (fun x => (if p then c * conv k f x else 0) * φ x) ∧
      ∫ x, (if p then c * conv k f x else 0) * φ x =
        if p then c * ∫ x, f x * conv k φ x else 0 := by
  by_cases h : p
  · obtain ⟨hk, hf⟩ := hp h
    simp only [ite_eq_left h]
    refine ⟨mul_bdd_int ((hk.int_conv hf).const_mul c) ⟨(map_continuous φ).measurable, ‖φ‖,
      φ.norm_coe_le_norm⟩, ?_⟩
    rw [← hk.pair hf, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  · simp only [ite_eq_right h, zero_mul, integral_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩

theorem piece' {p : Prop} [Decidable p] {k f : ℝ → ℝ} (hf : Integrable f) (hp : p → Half k) (c : ℝ)
    (φ : ℝ →ᵇ ℝ) : Integrable (fun x => f x * (if p then c * conv k φ x else 0)) ∧
      ∫ x, f x * (if p then c * conv k φ x else 0) =
        if p then c * ∫ x, f x * conv k φ x else 0 := by
  by_cases h : p
  · simp only [ite_eq_left h]
    have h1 := mul_bdd_int hf ((hp h).conv_bm φ)
    have e : (fun x => f x * (c * conv k φ x)) = fun x => c * (f x * conv k φ x) := by
      funext x; ring
    rw [e, integral_const_mul]
    exact ⟨h1.const_mul c, rfl⟩
  · simp only [ite_eq_right h, mul_zero, integral_zero]
    exact ⟨integrable_zero _ _ _, trivial⟩

theorem three {F A B C : ℝ → ℝ} {a b c : ℝ} (e : ∀ x, F x = A x + B x + C x)
    (hA : Integrable A ∧ ∫ x, A x = a) (hB : Integrable B ∧ ∫ x, B x = b)
    (hC : Integrable C ∧ ∫ x, C x = c) : Integrable F ∧ ∫ x, F x = a + b + c := by
  have hF : F = fun x => A x + B x + C x := funext e
  subst hF
  refine ⟨(hA.1.add hB.1).add hC.1, (integral_add (hA.1.add hB.1) hC.1).trans ?_⟩
  refine congrArg₂ (· + ·) ((integral_add hA.1 hB.1).trans ?_) hC.2
  rw [hA.2, hB.2]

/-- The coefficient of the pair (j-1, j). -/
def bdy (α : ℝ) (H : ℕ → ℝ → ℝ) (φ : ℕ → ℝ →ᵇ ℝ) (j : ℕ) : ℝ :=
  if 2 ≤ j then (∫ x, H (j-1) x * conv (sP (row α j).c) (φ j) x) -
    (row α j).σ * (row α (j-1)).σ * ∫ x, H j x * conv (sP (row α j).c) (φ (j-1)) x else 0

section Pairing
variable (hL : IsLen α N) {H : ℕ → ℝ → ℝ}
  (hH : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Integrable (H i))
include hL hH

/-- ⟨(𝒦ᵀH)_j, φ⟩. -/
theorem pair_KPt (φ : ℝ →ᵇ ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Integrable (fun x => KPt α N H j x * φ x) ∧ ∫ x, KPt α N H j x * φ x =
      (if 2 ≤ j then 1 * ∫ x, H (j-1) x * conv (sP (row α j).c) φ x else 0) +
      (if (j:ℕ∞) < N then (row α (j+1)).σ * (row α j).σ *
        ∫ x, H (j+1) x * conv (sP (row α (j+1)).c) φ x else 0) +
      (if (row α j).sw then 1 * ∫ x, H j x * conv (dP (row α j).c (row α j).d) φ x else 0) := by
  have hc := hL.c_pos h1 h2
  have p1 := piece (p := 2 ≤ j) (k := sP (row α j).c) (f := H (j-1)) (fun h3 =>
    ⟨half_sP hc, hH (j-1) (by omega) (le_trans (by exact_mod_cast Nat.sub_le j 1) h2)⟩) 1 φ
  have p2 := piece (p := (j:ℕ∞) < N) (k := sP (row α (j+1)).c) (f := H (j+1)) (fun h3 =>
    ⟨half_sP (hL.c_pos (by omega) (hL.succ_le h3)), hH (j+1) (by omega) (hL.succ_le h3)⟩)
      ((row α (j+1)).σ * (row α j).σ) φ
  have p3 := piece (p := (row α j).sw) (k := dP (row α j).c (row α j).d) (f := H j) (fun h3 =>
    ⟨half_dP hc h3.1, hH j h1 h2⟩) 1 φ
  exact three (fun x => by rw [KPt_eq, add_mul, add_mul]) p1 p2 p3

theorem KPt_int {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : Integrable (KPt α N H j) := by
  refine (pair_KPt hL hH (const ℝ 1) h1 h2).1.congr (Eventually.of_forall fun x => ?_)
  exact mul_one _

omit hH in
/-- ⟨f, (𝒦φ)_j⟩. -/
theorem pair_KP {f : ℝ → ℝ} (hf : Integrable f) (φ : ℕ → ℝ →ᵇ ℝ) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) ≤ N) :
    Integrable (fun x => f x * KP α N (fun i => φ i) j x) ∧ ∫ x, f x * KP α N (fun i => φ i) j x =
      (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ *
        ∫ x, f x * conv (sP (row α j).c) (φ (j-1)) x else 0) +
      (if (j:ℕ∞) < N then 1 * ∫ x, f x * conv (sP (row α (j+1)).c) (φ (j+1)) x else 0) +
      (if (row α j).sw then 1 * ∫ x, f x * conv (dP (row α j).c (row α j).d) (φ j) x else 0) := by
  have hc := hL.c_pos h1 h2
  have p1 := piece' (p := 2 ≤ j) (k := sP (row α j).c) hf (fun _ => half_sP hc)
    ((row α j).σ * (row α (j-1)).σ) (φ (j-1))
  have p2 := piece' (p := (j:ℕ∞) < N) (k := sP (row α (j+1)).c) hf (fun h3 =>
    half_sP (hL.c_pos (by omega) (hL.succ_le h3))) 1 (φ (j+1))
  have p3 := piece' (p := (row α j).sw) (k := dP (row α j).c (row α j).d) hf (fun h3 =>
    half_dP hc h3.1) 1 (φ j)
  have e : ∀ x, f x * KP α N (fun i => φ i) j x =
      f x * (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * conv (sP (row α j).c) (φ (j-1)) x else 0) +
      f x * (if (j:ℕ∞) < N then 1 * conv (sP (row α (j+1)).c) (φ (j+1)) x else 0) +
      f x * (if (row α j).sw then 1 * conv (dP (row α j).c (row α j).d) (φ j) x else 0) := by
    intro x
    unfold KP
    simp only [one_mul]
    ring
  exact three e p1 p2 p3

/-- Summation by parts: Σ_{j≤t} (⟨(𝒦ᵀH)_j, φ_j⟩ - ⟨H_j, (𝒦φ)_j⟩) is a boundary term. -/
theorem green (φ : ℕ → ℝ →ᵇ ℝ) (t : ℕ) (ht : ((t+1:ℕ):ℕ∞) ≤ N) :
    ∑ j ∈ Finset.range (t+1), ((∫ x, KPt α N H (j+1) x * φ (j+1) x) -
      ∫ x, H (j+1) x * KP α N (fun i => φ i) (j+1) x) =
        - if ((t+1:ℕ):ℕ∞) < N then bdy α H φ (t+1+1) else 0 := by
  have row_eq : ∀ j : ℕ, ((j+1:ℕ):ℕ∞) ≤ N → ((∫ x, KPt α N H (j+1) x * φ (j+1) x) -
      ∫ x, H (j+1) x * KP α N (fun i => φ i) (j+1) x) = bdy α H φ (j+1) -
        if ((j+1:ℕ):ℕ∞) < N then bdy α H φ (j+1+1) else 0 := by
    intro j hj
    rw [(pair_KPt hL hH (φ (j+1)) (by omega) hj).2,
      (pair_KP hL (hH (j+1) (by omega) hj) φ (by omega) hj).2]
    unfold bdy
    rw [ite_eq_left (show 2 ≤ j+1+1 by omega)]
    simp only [Nat.add_sub_cancel]
    split_ifs <;> ring
  induction t with
  | zero =>
    rw [Finset.sum_range_one, row_eq 0 ht]
    have : bdy α H φ (0+1) = 0 := ite_eq_right (by omega)
    rw [this, zero_sub]
  | succ t ih =>
    have h1 : ((t+1:ℕ):ℕ∞) < N := lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self (t+1)) ht
    rw [Finset.sum_range_succ, ih h1.le, row_eq (t+1) ht, ite_eq_left h1]
    ring

end Pairing

/-! ### Competitors -/

/-- H_j = T_j - ρ_j in ordinary rows and H = T - ρ₊ + ρ₋ in the terminal row, where ρ₊ is ρ_J
and ρ₋ is τ. -/
def holes (N : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  T j x - ρ j x + if (j:ℕ∞) = N then τ x else 0

/-- Competitors: rowwise integrable densities with 0 ≤ ρ_j ≤ T_j, 0 ≤ ρ± ≤ T in the terminal
row, and T = e₁ s_α + 𝒦ᵀ H. -/
structure Competitor (α : ℝ) (N : ℕ∞) (T ρ : ℕ → ℝ → ℝ) (τ : ℝ → ℝ) : Prop where
  int_T : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (T j)
  int_ρ : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → Integrable (ρ j)
  int_τ : ∀ j : ℕ, (j:ℕ∞) = N → Integrable τ
  ρ_mem : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, 0 ≤ ρ j x ∧ ρ j x ≤ T j x
  τ_mem : ∀ j : ℕ, (j:ℕ∞) = N → ∀ᵐ x, 0 ≤ τ x ∧ τ x ≤ T j x
  eq : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ N → ∀ᵐ x, T j x =
    (if j = 1 then sP α x else 0) + KPt α N (holes N T ρ τ) j x

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ} (C : Competitor α N T ρ τ)
include C

theorem int_H {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : Integrable (holes N T ρ τ j) := by
  unfold holes
  refine ((C.int_T j h1 h2).sub (C.int_ρ j h1 h2)).add ?_
  split_ifs with h3
  · exact C.int_τ j h3
  · exact integrable_zero _ _ _

theorem H_nonneg {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) : ∀ᵐ x, 0 ≤ holes N T ρ τ j x := by
  unfold holes
  by_cases h3 : (j:ℕ∞) = N
  · filter_upwards [C.ρ_mem j h1 h2, C.τ_mem j h3] with x hx hy
    rw [ite_eq_left h3]; linarith [hx.2, hy.1]
  · filter_upwards [C.ρ_mem j h1 h2] with x hx
    rw [ite_eq_right h3]; linarith [hx.2]

/-- Pairing of the density equation with test functions. -/
theorem pair (hL : IsLen α N) (φ : ℕ → ℝ →ᵇ ℝ) (t : ℕ) (ht : ((t+1:ℕ):ℕ∞) ≤ N) :
    ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * φ (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => φ i) (j+1) x) =
        (∫ x, sP α x * φ 1 x) - if ((t+1:ℕ):ℕ∞) < N then bdy α (holes N T ρ τ) φ (t+1+1) else 0 := by
  have hH : ∀ i : ℕ, 1 ≤ i → (i:ℕ∞) ≤ N → Integrable (holes N T ρ τ i) := fun i h1 h2 => C.int_H h1 h2
  have h1 := green hL hH φ t ht
  have h2 : ∀ j ∈ Finset.range (t+1), (∫ x, T (j+1) x * φ (j+1) x) =
      (if j = 0 then ∫ x, sP α x * φ 1 x else 0) + ∫ x, KPt α N (holes N T ρ τ) (j+1) x * φ (j+1) x := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ N :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have h3 : ∫ x, T (j+1) x * φ (j+1) x = ∫ x, ((if j + 1 = 1 then sP α x else 0) * φ (j+1) x +
        KPt α N (holes N T ρ τ) (j+1) x * φ (j+1) x) := by
      refine integral_congr_ae ?_
      filter_upwards [C.eq (j+1) (by omega) hj'] with x hx
      rw [hx, add_mul]
    have hp := (pair_KPt hL hH (φ (j+1)) (by omega) hj').1
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · rw [h3, ite_eq_left rfl]
      simp only [zero_add, ite_true]
      refine integral_add ?_ hp
      exact mul_bdd_int (den_sP hL.pos).int ((half_sP hL.pos).bm _)
    · rw [h3, ite_eq_right h4.ne', zero_add]
      simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), zero_mul, zero_add]
  have h3 : ∑ j ∈ Finset.range (t+1), (if j = 0 then ∫ x, sP α x * φ 1 x else 0) =
      ∫ x, sP α x * φ 1 x := by
    rw [Finset.sum_ite_eq' (Finset.range (t+1)) 0]
    exact ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t))
  have h4 : ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * φ (j+1) x) -
      ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => φ i) (j+1) x) =
      (∑ j ∈ Finset.range (t+1), (if j = 0 then ∫ x, sP α x * φ 1 x else 0)) +
        ∑ j ∈ Finset.range (t+1), ((∫ x, KPt α N (holes N T ρ τ) (j+1) x * φ (j+1) x) -
          ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => φ i) (j+1) x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j hj => by rw [h2 j hj, add_sub_assoc]
  rw [h4, h3, h1, sub_eq_add_neg]

end Competitor

/-! ### The lengths -/

theorem conv_len {k : ℝ → ℝ} (h : Half k) (c x : ℝ) : conv k (const ℝ c) x = c / 2 :=
  h.conv_const c x

/-- The lengths solve u = 𝒦 u in ordinary rows. -/
theorem KP_len (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) < N) (x : ℝ) :
    KP α N (fun i => const ℝ ((row α i).u : ℝ)) j x = (row α j).u := by
  have hc := hL.c_pos h1 h2.le
  have hc' := hL.c_pos (show 1 ≤ j+1 by omega) (hL.succ_le h2)
  have h3 := length_rec (hL.adm (show 1 ≤ j+1 by omega) (hL.succ_le h2)) h1 (Nat.lt_succ_self j)
  unfold KP
  rw [conv_len (half_sP hc), ite_eq_left h2, conv_len (half_sP hc')]
  have e1 : (if 2 ≤ j then (row α j).σ * (row α (j-1)).σ * (((row α (j-1)).u : ℝ) / 2) else 0) =
      (row α j).σ * (row α (j-1)).σ * (((row α (j-1)).u : ℝ) / 2) := by
    split_ifs with h4
    · rfl
    · obtain rfl : j = 1 := by omega
      change (0:ℝ) = _ * (((0:ℕ):ℝ) / 2)
      simp
  rw [e1]
  by_cases h4 : (row α j).sw
  · rw [ite_eq_left h4, conv_len (half_dP hc h4.1)]
    rw [ite_eq_left h4] at h3
    linarith
  · rw [ite_eq_right h4]
    rw [ite_eq_right h4] at h3
    linarith

/-- In the terminal row (𝒦u)_J = (u - v)/2. -/
theorem KP_len_last {J : ℕ} (hL : IsLen α J) (x : ℝ) :
    KP α J (fun i => const ℝ ((row α i).u : ℝ)) J x = ((row α J).u - (row α J).v) / 2 := by
  obtain ⟨h1, hd⟩ := hL.last J rfl
  have hc := hL.c_pos h1 le_rfl
  unfold KP
  rw [conv_len (half_sP hc), ite_eq_right (lt_irrefl _), ite_eq_right fun h : (row α J).sw =>
    h.1.ne' hd, add_zero, add_zero]
  split_ifs with h2
  · obtain ⟨i, rfl⟩ : ∃ i, J = i + 1 + 1 := ⟨J - 2, by omega⟩
    have hd' : 0 < (row α (i+1)).d := hL.d_pos (i+1) (by omega) (by exact_mod_cast Nat.lt_succ_self _)
    have hn : ¬ (row α (i+1)).d < (row α (i+1)).c := by
      intro hs
      rw [row_succ hL.le_half, Step.next_d, abs_eq_zero] at hd
      linarith
    rw [Nat.add_sub_cancel, row_succ hL.le_half (i+1), Step.next_not _ hn]
    have := sg_sq α (i+1)
    push_cast
    linear_combination (((row α (i+1)).u : ℝ) / 2) * this
  · obtain rfl : J = 1 := by omega
    change (0:ℝ) = (((1:ℕ):ℝ) - ((1:ℕ):ℝ)) / 2
    simp

/-! ### The mass identities -/

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem mass_H (C : Competitor α N T ρ τ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    ∫ x, holes N T ρ τ j x = (∫ x, T j x) - (∫ x, ρ j x) +
      if (j:ℕ∞) = N then ∫ x, τ x else 0 := by
  unfold holes
  by_cases h3 : (j:ℕ∞) = N
  · simp only [ite_eq_left h3]
    refine (integral_add ((C.int_T j h1 h2).sub (C.int_ρ j h1 h2)) (C.int_τ j h3)).trans ?_
    exact congrArg (· + _) (integral_sub (C.int_T j h1 h2) (C.int_ρ j h1 h2))
  · simp only [ite_eq_right h3, add_zero]
    rw [integral_sub (C.int_T j h1 h2) (C.int_ρ j h1 h2)]

/-- The row j of the pairing with the lengths. -/
theorem len_row (hL : IsLen α N) (C : Competitor α N T ρ τ) {j : ℕ} (h1 : 1 ≤ j)
    (h2 : (j:ℕ∞) < N) : (∫ x, T j x * (const ℝ ((row α j).u : ℝ)) x) -
      ∫ x, holes N T ρ τ j x * KP α N (fun i => const ℝ ((row α i).u : ℝ)) j x =
        (row α j).u * ∫ x, ρ j x := by
  simp only [KP_len hL h1 h2]
  simp only [const_apply]
  rw [integral_mul_const, integral_mul_const, C.mass_H h1 h2.le, ite_eq_right h2.ne]
  ring

/-- (4.31): 1 - 2 Σ_{i≤t} u_i ∫ρ_i = u_{t+1} ∫H_t - ε_{t+1} u_t ∫H_{t+1}. -/
theorem prefix_mass (hL : IsLen α N) (C : Competitor α N T ρ τ) {t : ℕ} (h1 : 1 ≤ t)
    (ht : (t:ℕ∞) < N) :
    1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x =
      (row α (t+1)).u * (∫ x, holes N T ρ τ t x) -
        (row α (t+1)).σ * (row α t).σ * ((row α t).u * ∫ x, holes N T ρ τ (t+1) x) := by
  obtain ⟨t, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  have hs := hL.succ_le ht
  have h2 := C.pair hL (fun i => const ℝ ((row α i).u : ℝ)) t ht.le
  have h3 : ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * (const ℝ ((row α (j+1)).u : ℝ)) x) -
      ∫ x, holes N T ρ τ (j+1) x * KP α N (fun i => const ℝ ((row α i).u : ℝ)) (j+1) x) =
        ∑ j ∈ Finset.range (t+1), (row α (j+1)).u * ∫ x, ρ (j+1) x :=
    Finset.sum_congr rfl fun j hj => C.len_row hL (by omega) (lt_of_le_of_lt
      (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht)
  rw [h3, ite_eq_left ht] at h2
  rw [h2]
  have h4 : ∫ x, sP α x * (const ℝ ((row α 1).u : ℝ)) x = 1/2 := by
    simp only [const_apply]
    rw [integral_mul_const, integral_sP hL.pos]
    change _ * ((1:ℕ):ℝ) = _
    simp
  have hc := hL.c_pos (show 1 ≤ t+1+1 by omega) hs
  rw [h4]
  unfold bdy
  rw [ite_eq_left (by omega)]
  simp only [Nat.add_sub_cancel, conv_len (half_sP hc)]
  rw [integral_mul_const, integral_mul_const]
  ring

/-- (4.32): 1 - 2ν' = s ∫ (T - ρ₊ - ρ₋) with s = u + v, for a finite table. -/
theorem terminal_mass {J : ℕ} (hL : IsLen α J) (C : Competitor α J T ρ τ) :
    1 - 2 * ((∑ j ∈ Finset.range J, (row α (j+1)).u * ∫ x, ρ (j+1) x) +
      (row α J).v * ∫ x, τ x) =
        ((row α J).u + (row α J).v) * ∫ x, (T J x - ρ J x - τ x) := by
  obtain ⟨h1, _⟩ := hL.last J rfl
  obtain ⟨t, rfl⟩ : ∃ s, J = s + 1 := ⟨J - 1, by omega⟩
  have h2 := C.pair hL (fun i => const ℝ ((row α i).u : ℝ)) t le_rfl
  rw [ite_eq_right (lt_irrefl _), sub_zero, Finset.sum_range_succ] at h2
  have h3 : ∑ j ∈ Finset.range t, ((∫ x, T (j+1) x * (const ℝ ((row α (j+1)).u : ℝ)) x) -
      ∫ x, holes ((t+1:ℕ):ℕ∞) T ρ τ (j+1) x *
        KP α ((t+1:ℕ):ℕ∞) (fun i => const ℝ ((row α i).u : ℝ)) (j+1) x) =
        ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x :=
    Finset.sum_congr rfl fun j hj => C.len_row hL (by omega)
      (by exact_mod_cast Nat.succ_lt_succ (Finset.mem_range.1 hj))
  have h4 : ∫ x, sP α x * (const ℝ ((row α 1).u : ℝ)) x = 1/2 := by
    simp only [const_apply]
    rw [integral_mul_const, integral_sP hL.pos]
    change _ * ((1:ℕ):ℝ) = _
    simp
  rw [h3, h4] at h2
  simp only [KP_len_last hL] at h2
  simp only [const_apply] at h2
  rw [integral_mul_const, integral_mul_const, C.mass_H h1 le_rfl, ite_eq_left rfl] at h2
  have hT := C.int_T _ h1 le_rfl
  have hr := C.int_ρ _ h1 le_rfl
  have hτ := C.int_τ _ rfl
  have h5 : ∫ x, (T (t+1) x - ρ (t+1) x - τ x) =
      (∫ x, T (t+1) x) - (∫ x, ρ (t+1) x) - ∫ x, τ x :=
    (integral_sub (hT.sub hr) hτ).trans (congrArg (· - _) (integral_sub hT hr))
  rw [Finset.sum_range_succ, h5]
  linear_combination (-2) * h2

/-- (4.38): at an interchange t of an infinite table
0 ≤ v_t ∫H_t + u_t ∫H_{t+1} = 1 - 2 Σ_{j≤t} u_j ∫ρ_j ≤ 1. -/
theorem switch_mass (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) {t : ℕ} (h1 : 1 ≤ t)
    (hs : (row α t).sw) :
    0 ≤ (row α t).v * (∫ x, holes ⊤ T ρ τ t x) + (row α t).u * ∫ x, holes ⊤ T ρ τ (t+1) x ∧
    (row α t).v * (∫ x, holes ⊤ T ρ τ t x) + (row α t).u * ∫ x, holes ⊤ T ρ τ (t+1) x =
      1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x ∧
    1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x ≤ 1 := by
  have h2 := C.prefix_mass hL h1 (ENat.natCast_lt_top t)
  have h3 : (row α (t+1)).σ * (row α t).σ = -1 := by
    have h4 := sg_succ (hL.adm (show 1 ≤ t+1 by omega) le_top) (Nat.lt_succ_self t)
    rw [ite_eq_left hs] at h4
    rw [h4, neg_mul, sg_sq]
  have h4 : (row α (t+1)).u = (row α t).v := by
    rw [row_succ hL.le_half, Step.next_sw _ hs.2]
  have hH : ∀ j, 1 ≤ j → 0 ≤ ∫ x, holes ⊤ T ρ τ j x := fun j hj =>
    integral_nonneg_of_ae (C.H_nonneg hj le_top)
  have hr : ∀ j, 0 ≤ ∫ x, ρ (j+1) x := fun j =>
    integral_nonneg_of_ae ((C.ρ_mem (j+1) (by omega) le_top).mono fun x hx => hx.1)
  have e : (row α t).v * (∫ x, holes ⊤ T ρ τ t x) + (row α t).u * ∫ x, holes ⊤ T ρ τ (t+1) x =
      1 - 2 * ∑ j ∈ Finset.range t, (row α (j+1)).u * ∫ x, ρ (j+1) x := by
    rw [h2, h3, h4]; ring
  refine ⟨?_, e, ?_⟩
  · have := hH t h1
    have := hH (t+1) (by omega)
    positivity
  · have : 0 ≤ ∑ j ∈ Finset.range t, ((row α (j+1)).u : ℝ) * ∫ x, ρ (j+1) x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hr j)
    linarith

end Competitor

/-! ### Growth of the lengths -/

theorem v_mono (h : α ≤ 1/2) (j : ℕ) : (row α j).v ≤ (row α (j+1)).v ∧ (row α j).v ≤ (row α (j+1)).u ∧
    (row α (j+1)).u + (row α (j+1)).v = (row α j).u + 2 * (row α j).v := by
  rw [row_succ h]
  by_cases hs : (row α j).d < (row α j).c
  · rw [Step.next_sw _ hs]
    refine ⟨?_, le_rfl, ?_⟩ <;> dsimp only <;> omega
  · rw [Step.next_not _ hs]
    refine ⟨le_rfl, ?_, ?_⟩ <;> dsimp only <;> omega

theorem v_mono' (h : α ≤ 1/2) {i j : ℕ} (hij : i ≤ j) : (row α i).v ≤ (row α j).v :=
  monotone_nat_of_le_succ (fun j => (v_mono h j).1) hij

/-- The created lengths D_j = u_j + v_j increase strictly. -/
theorem D_ge (h : α ≤ 1/2) : ∀ j, j + 1 ≤ (row α j).u + (row α j).v
  | 0 => le_rfl
  | j+1 => by
    have h1 := D_ge h j
    have h2 := (v_mono h j).2.2
    have h3 := v_pos α j
    omega

/-- Both current lengths tend to infinity. -/
theorem Inf.large (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) (M : ℕ) :
    ∃ t₀, ∀ t, t₀ ≤ t → M ≤ (row α t).u ∧ M ≤ (row α t).v := by
  obtain ⟨i, hi1, hs⟩ := hi.exists_sw h0 h M
  have h1 : M ≤ (row α (i+1)).v := by
    have h2 := D_ge h i
    rw [row_succ h, Step.next_sw _ hs.2]
    dsimp only
    omega
  refine ⟨i+2, fun t ht => ⟨?_, h1.trans (v_mono' h (by omega))⟩⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
  exact (h1.trans (v_mono' h (by omega))).trans (v_mono h s).2.1

#print axioms Competitor.prefix_mass
#print axioms Competitor.terminal_mass
#print axioms Competitor.switch_mass
#print axioms Inf.large
end XXZ.AnnalsGibbs.TBA.Plane
end
