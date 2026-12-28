import AnnalsGibbs.ClaudeTBAInfLim
import AnnalsGibbs.ClaudeTBAKerLim

/-!
Tables of angles α_n → α, where the table of α is infinite.  In a fixed prefix the integers, the
signs and the interchanges eventually agree and the lengths c_j, A_j converge.  The solutions
for α_n are therefore approximate solutions for α, and they converge uniformly in each row.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {ι : Type*} {l : Filter ι}

/-! ### Stability of a prefix -/

theorem Inf.d_ne_c (hi : Inf α) (h2 : α ≤ 1/2) (j : ℕ) : (row α j).d ≠ (row α j).c := by
  intro h
  have h1 : (row α (j+1)).d = |(row α j).c - (row α j).d| := by rw [row_succ h2, Step.next_d]
  rw [h, sub_self, abs_zero] at h1
  exact (hi (j+1) (by omega)).ne' h1

theorem Inf.row_stable (hi : Inf α) (h2 : α ≤ 1/2) {a : ι → ℝ} (ha : Tendsto a l (𝓝 α))
    (ha2 : ∀ n, a n ≤ 1/2) : ∀ j,
    (∀ᶠ n in l, (row (a n) j).u = (row α j).u ∧ (row (a n) j).v = (row α j).v ∧
      (row (a n) j).σ = (row α j).σ) ∧
    Tendsto (fun n => (row (a n) j).A) l (𝓝 (row α j).A) ∧
    Tendsto (fun n => (row (a n) j).c) l (𝓝 (row α j).c) := by
  intro j
  induction j with
  | zero => exact ⟨Eventually.of_forall fun _ => ⟨rfl, rfl, rfl⟩, tendsto_const_nhds, ha⟩
  | succ j ih =>
    obtain ⟨h1, h3, h4⟩ := ih
    have hd : Tendsto (fun n => (row (a n) j).d) l (𝓝 (row α j).d) := h3.sub h4
    by_cases hs : (row α j).d < (row α j).c
    · have hs' := hd.eventually_lt h4 hs
      rw [row_succ h2, Step.next_sw _ hs]
      refine ⟨?_, h4.congr' ?_, hd.congr' ?_⟩
      · filter_upwards [h1, hs'] with n hn hn'
        rw [row_succ (ha2 n), Step.next_sw _ hn']
        exact ⟨hn.2.1, congrArg₂ _ hn.1 hn.2.1, congrArg (fun s : ℝ => -s) hn.2.2⟩
      · filter_upwards [hs'] with n hn'
        rw [row_succ (ha2 n), Step.next_sw _ hn']
      · filter_upwards [hs'] with n hn'
        rw [row_succ (ha2 n), Step.next_sw _ hn']
    · have hs1 : (row α j).c < (row α j).d := lt_of_le_of_ne (not_lt.1 hs) (hi.d_ne_c h2 j).symm
      have hs' := h4.eventually_lt hd hs1
      rw [row_succ h2, Step.next_not _ hs]
      refine ⟨?_, hd.congr' ?_, h4.congr' ?_⟩
      · filter_upwards [h1, hs'] with n hn hn'
        rw [row_succ (ha2 n), Step.next_not _ (not_lt.2 hn'.le)]
        exact ⟨congrArg₂ _ hn.1 hn.2.1, hn.2.1, hn.2.2⟩
      · filter_upwards [hs'] with n hn'
        rw [row_succ (ha2 n), Step.next_not _ (not_lt.2 hn'.le)]
      · filter_upwards [hs'] with n hn'
        rw [row_succ (ha2 n), Step.next_not _ (not_lt.2 hn'.le)]

/-- Row j of α' has the integers, the sign and the interchange of row j of α and is ordinary. -/
structure Agree (α' α : ℝ) (j : ℕ) : Prop where
  u : (row α' j).u = (row α j).u
  v : (row α' j).v = (row α j).v
  σ : (row α' j).σ = (row α j).σ
  d_pos : 0 < (row α' j).d
  sw : (row α' j).sw ↔ (row α j).sw

theorem Inf.d_pos (hi : Inf α) (h2 : α ≤ 1/2) (j : ℕ) : 0 < (row α j).d := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact row_zero_d h2
  · exact hi j hj

theorem Inf.d_tendsto (hi : Inf α) (h2 : α ≤ 1/2) {a : ι → ℝ} (ha : Tendsto a l (𝓝 α))
    (ha2 : ∀ n, a n ≤ 1/2) (j : ℕ) :
    Tendsto (fun n => (row (a n) j).d) l (𝓝 (row α j).d) :=
  (hi.row_stable h2 ha ha2 j).2.1.sub (hi.row_stable h2 ha ha2 j).2.2

theorem Inf.agree (hi : Inf α) (h2 : α ≤ 1/2) {a : ι → ℝ} (ha : Tendsto a l (𝓝 α))
    (ha2 : ∀ n, a n ≤ 1/2) (j : ℕ) : ∀ᶠ n in l, Agree (a n) α j := by
  have h1 := hi.row_stable h2 ha ha2 j
  have hd := hi.d_tendsto h2 ha ha2 j
  have hp := hi.d_pos h2 j
  have h3 : ∀ᶠ n in l, 0 < (row (a n) j).d := hd.eventually (Ioi_mem_nhds hp)
  have h4 : ∀ᶠ n in l, ((row (a n) j).sw ↔ (row α j).sw) := by
    rcases lt_or_gt_of_ne (hi.d_ne_c h2 j) with hs | hs
    · filter_upwards [h3, hd.eventually_lt h1.2.2 hs] with n a1 a2
      exact ⟨fun _ => ⟨hp, hs⟩, fun _ => ⟨a1, a2⟩⟩
    · filter_upwards [h1.2.2.eventually_lt hd hs] with n a2
      exact ⟨fun h => absurd h.2 (not_lt.2 a2.le), fun h => absurd h.2 (not_lt.2 hs.le)⟩
  filter_upwards [h1.1, h3, h4] with n a1 a2 a3 using ⟨a1.1, a1.2.1, a1.2.2, a2, a3⟩

theorem Agree.wt₁_eq {α' : ℝ} {j : ℕ} (h : Agree α' α j) (hd : 0 < (row α j).d) (z : ℝ) :
    wt₁ α' j z = wt₁ α j z := by
  unfold wt₁
  rw [ite_eq_right h.d_pos.ne', ite_eq_right hd.ne', h.u, h.v]

theorem Agree.wt₂_eq {α' : ℝ} {j : ℕ} (h : Agree α' α j) (z : ℝ) : wt₂ α' j z = 0 :=
  ite_eq_right h.d_pos.ne'

theorem Agree.lP0_eq {α' : ℝ} {j : ℕ} (h : Agree α' α j) (hd : 0 < (row α j).d) (z : ℝ) :
    lP0 α' z j = lP0 α z j := by
  unfold lP0 Step.refL
  rw [ite_eq_right h.d_pos.ne', ite_eq_right hd.ne', h.u, h.v]

/-! ### Dependence on the weights -/

theorem den_lower {β C s : ℝ} (h : Wt β 0) (hs : |s| ≤ C) : Real.exp (-C) ≤ den β 0 s := by
  have h1 : Real.exp (-C) ≤ Real.exp s := Real.exp_le_exp.2 (by linarith [neg_abs_le s])
  have h2 : Real.exp (-C) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [abs_nonneg s])
  have h3 := h.1
  have h4 := h.2.2
  unfold den
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 (by linarith : 0 ≤ 1 - β)]

theorem abs_log_sub_le {x y m : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| / m := by
  have key : ∀ x y : ℝ, m ≤ x → m ≤ y → Real.log x - Real.log y ≤ |x - y| / m := by
    intro x y hx hy
    have hx0 := hm.trans_le hx
    have hy0 := hm.trans_le hy
    rw [← Real.log_div hx0.ne' hy0.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hx0 hy0)).trans ?_
    have e : x / y - 1 = (x - y) / y := by field_simp
    rw [e]
    exact (div_le_div_of_nonneg_right (le_abs_self _) hy0.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hy)
  refine abs_sub_le_iff.2 ⟨key x y hx hy, ?_⟩
  rw [abs_sub_comm]; exact key y x hy hx

theorem phi_par {β β' C s : ℝ} (h : Wt β 0) (h' : Wt β' 0) (hs : |s| ≤ C) :
    |phi β 0 s - phi β' 0 s| ≤ |β - β'| * Real.exp (3*C) := by
  have hC : 0 ≤ C := (abs_nonneg s).trans hs
  refine (abs_log_sub_le (Real.exp_pos (-C)) (den_lower h hs) (den_lower h' hs)).trans ?_
  have e1 : den β 0 s - den β' 0 s = (β - β') * (Real.exp s - 1) := by unfold den; ring
  have e2 : |Real.exp s - 1| ≤ Real.exp C := by
    have a1 : Real.exp s ≤ Real.exp C := Real.exp_le_exp.2 ((le_abs_self s).trans hs)
    have a2 : 1 ≤ Real.exp C := Real.one_le_exp hC
    exact abs_le.2 ⟨by linarith [Real.exp_pos s], by linarith⟩
  rw [e1, abs_mul, Real.exp_neg, div_inv_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  calc _ ≤ Real.exp C * Real.exp C := mul_le_mul_of_nonneg_right e2 (Real.exp_pos C).le
    _ = Real.exp (2*C) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

theorem fl_par {β β' C s : ℝ} (h : Wt β 0) (h' : Wt β' 0) (hs : |s| ≤ C) :
    |fl β 0 s - fl β' 0 s| ≤ |β - β'| * Real.exp (3*C) := by
  have a1 := den_lower h hs
  have a2 := den_lower h' hs
  have a3 := den_pos h s
  have a4 := den_pos h' s
  have hE := Real.exp_pos (-C)
  have e : fl β 0 s - fl β' 0 s = (β - β') * (Real.exp s / (den β 0 s * den β' 0 s)) := by
    unfold fl
    field_simp
    unfold den
    ring
  rw [e, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
  have b1 : Real.exp (-C) * Real.exp (-C) ≤ den β 0 s * den β' 0 s :=
    mul_le_mul a1 a2 hE.le a3.le
  have b2 : Real.exp s ≤ Real.exp C := Real.exp_le_exp.2 ((le_abs_self s).trans hs)
  calc Real.exp s ≤ Real.exp C := b2
    _ = Real.exp (3*C) * (Real.exp (-C) * Real.exp (-C)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left b1 (Real.exp_pos _).le

/-! ### Dependence of 𝒦 on the angle -/

/-- The change of the convolutions of row j. -/
def kerDist (α' α : ℝ) (j : ℕ) : ℝ :=
  ‖cvB (sM (row α' j).c) - cvB (sM (row α j).c)‖ +
  ‖cvB (sM (row α' (j+1)).c) - cvB (sM (row α (j+1)).c)‖ +
  ‖cvB (dM (row α' j).c (row α' j).d) - cvB (dM (row α j).c (row α j).d)‖

theorem kerDist_nonneg (α' α : ℝ) (j : ℕ) : 0 ≤ kerDist α' α j := by unfold kerDist; positivity

theorem tendsto_cvB_sM [l.IsCountablyGenerated] {c : ι → ℝ} {c₀ : ℝ} (hc : 0 < c₀)
    (h : Tendsto c l (𝓝 c₀)) : Tendsto (fun n => ‖cvB (sM (c n)) - cvB (sM c₀)‖) l (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.1 (repB.tendsto_sM hc h)

theorem tendsto_cvB_dM [l.IsCountablyGenerated] {c d : ι → ℝ} {c₀ d₀ : ℝ} (hc : 0 < c₀)
    (hd : 0 < d₀) (h1 : Tendsto c l (𝓝 c₀)) (h2 : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun n => ‖cvB (dM (c n) (d n)) - cvB (dM c₀ d₀)‖) l (𝓝 0) :=
  tendsto_iff_norm_sub_tendsto_zero.1 (repB.tendsto_dM hc hd h1 h2)

theorem Inf.c_pos (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) (j : ℕ) : 0 < (row α j).c :=
  ((hi.adm h0 h2 (show 1 ≤ j+1 by omega)).inv j (by omega)).c_pos

theorem Inf.kerDist_tendsto [l.IsCountablyGenerated] (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2)
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 α)) (ha2 : ∀ n, a n ≤ 1/2) (j : ℕ) :
    Tendsto (fun n => kerDist (a n) α j) l (𝓝 0) := by
  have e1 := tendsto_cvB_sM (hi.c_pos h0 h2 j) (hi.row_stable h2 ha ha2 j).2.2
  have e2 := tendsto_cvB_sM (hi.c_pos h0 h2 (j+1)) (hi.row_stable h2 ha ha2 (j+1)).2.2
  have e3 := tendsto_cvB_dM (hi.c_pos h0 h2 j) (hi.d_pos h2 j) (hi.row_stable h2 ha ha2 j).2.2
    (hi.d_tendsto h2 ha ha2 j)
  have e5 := (e1.add e2).add e3
  rw [add_zero, add_zero] at e5
  exact e5

theorem KB_sub_le {α' : ℝ} {N : ℕ∞} {j : ℕ} (h : Agree α' α j) (h' : 2 ≤ j → Agree α' α (j-1))
    (hN : (j:ℕ∞) < N) {B : ℕ → ℝ →ᵇ ℝ} {C : ℝ} (hB0 : ‖B (j-1)‖ ≤ C) (hB1 : ‖B j‖ ≤ C)
    (hB2 : ‖B (j+1)‖ ≤ C) : ‖KB α' N B j - KB α ⊤ B j‖ ≤ kerDist α' α j * C := by
  have hC : 0 ≤ C := (norm_nonneg _).trans hB1
  have hσ : |(row α j).σ * (row α (j-1)).σ| = 1 := by
    rcases sg_cases α j with h | h <;> rcases sg_cases α (j-1) with h' | h' <;> rw [h, h'] <;> simp
  have hop : ∀ (A A' : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ)) (f : ℝ →ᵇ ℝ), ‖f‖ ≤ C →
      ‖A f - A' f‖ ≤ ‖A - A'‖ * C := fun A A' f hf =>
    ((A - A').le_opNorm f).trans (mul_le_mul_of_nonneg_left hf (norm_nonneg _))
  have hnn : ∀ A : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ), 0 ≤ ‖A‖ * C := fun A => mul_nonneg (norm_nonneg A) hC
  unfold KB
  rw [ite_eq_left hN, ite_eq_left (ENat.natCast_lt_top j)]
  have e1 : ‖(if 2 ≤ j then ((row α' j).σ * (row α' (j-1)).σ) • cvB (sM (row α' j).c) (B (j-1))
      else 0 : ℝ →ᵇ ℝ) - (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) •
        cvB (sM (row α j).c) (B (j-1)) else 0 : ℝ →ᵇ ℝ)‖ ≤
          ‖cvB (sM (row α' j).c) - cvB (sM (row α j).c)‖ * C := by
    split_ifs with h3
    · have e4 : ∀ (r : ℝ) (f g : ℝ →ᵇ ℝ), |r| = 1 → ‖r • f - r • g‖ = ‖f - g‖ := by
        intro r f g hr
        have e5 : r • f - r • g = r • (f - g) :=
          BoundedContinuousFunction.ext fun x => (mul_sub r (f x) (g x)).symm
        rw [e5, norm_smul, Real.norm_eq_abs, hr, one_mul]
      rw [h.σ, (h' h3).σ, e4 _ _ _ hσ]
      exact hop _ _ _ hB0
    · rw [sub_self, norm_zero]; exact hnn _
  have e3 : ‖(if (row α' j).sw then cvB (dM (row α' j).c (row α' j).d) (B j) else 0 : ℝ →ᵇ ℝ) -
      (if (row α j).sw then cvB (dM (row α j).c (row α j).d) (B j) else 0 : ℝ →ᵇ ℝ)‖ ≤
        ‖cvB (dM (row α' j).c (row α' j).d) - cvB (dM (row α j).c (row α j).d)‖ * C := by
    by_cases hs : (row α j).sw
    · rw [ite_eq_left hs, ite_eq_left (h.sw.2 hs)]; exact hop _ _ _ hB1
    · rw [ite_eq_right hs, ite_eq_right (fun h5 => hs (h.sw.1 h5)), sub_self, norm_zero]
      exact hnn _
  have e2 := hop (cvB (sM (row α' (j+1)).c)) (cvB (sM (row α (j+1)).c)) (B (j+1)) hB2
  have hsub : ∀ a b c a' b' c' : ℝ →ᵇ ℝ, a + b + c - (a' + b' + c') = (a - a') + (b - b') + (c - c') :=
    fun a b c a' b' c' => by abel
  rw [hsub]
  unfold kerDist
  refine (norm_add₃_le).trans ?_
  linarith

#print axioms Inf.agree
#print axioms KB_sub_le
end XXZ.AnnalsGibbs.TBA.Plane
end
