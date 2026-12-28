import AnnalsGibbs.ClaudeTBAEnergy
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
The variational principle (4.34) for the easy-plane tables, finite and infinite together.
Summation by parts with the test functions h_j gives the sum of the tangents.  In an infinite
table the boundary term at an interchange is
⟨H_t, s * h_{t+1}⟩ + ⟨H_{t+1}, s * h_t⟩, and h_j = |z| u_j + O(1 + log(1 + u_j/v_j)) together with
(4.38) gives the limit |z| (1/2 - ν').
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Growth of the characters -/

theorem chi_succ (z : ℝ) (D : ℕ) :
    chi z (D+1) = Real.exp (|z|/2) * chi z D + Real.exp (-(D * (|z|/2))) := by
  rw [← chi_abs z (D+1), ← chi_abs z D]
  generalize |z| = y
  by_cases hy : y = 0
  · subst hy; simp [chi_zero_field]
  · have hs := sinh_half_ne hy
    unfold chi
    rw [ite_eq_right hy, ite_eq_right hy,
      show ((D+1:ℕ):ℝ) * y / 2 = D * (y/2) + y/2 by push_cast; ring,
      show (D:ℝ) * y / 2 = D * (y/2) by ring, Real.sinh_add, ← Real.cosh_add_sinh (y/2),
      ← Real.cosh_sub_sinh (D * (y/2))]
    field_simp
    ring

theorem chi_add_bounds (z : ℝ) {v : ℕ} (hv : 1 ≤ v) : ∀ u : ℕ,
    Real.exp (|z| * u / 2) * chi z v ≤ chi z (u+v) ∧
      v * chi z (u+v) ≤ (u+v) * (Real.exp (|z| * u / 2) * chi z v)
  | 0 => by simp
  | u+1 => by
    obtain ⟨h1, h2⟩ := chi_add_bounds z hv u
    have h3 : 0 < chi z v := chi_pos z hv
    have h4 : (v:ℝ) ≤ chi z v := le_chi z v
    have hx : 0 ≤ |z| / 2 := by positivity
    have e : Real.exp (|z| * (u+1:ℕ) / 2) = Real.exp (|z|/2) * Real.exp (|z| * u / 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h5 := chi_succ z (u+v)
    have h6 : Real.exp (-(((u+v:ℕ):ℝ) * (|z|/2))) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ ((u+v:ℕ):ℝ) * (|z|/2) := by positivity
      linarith
    have h7 : 0 < Real.exp (-(((u+v:ℕ):ℝ) * (|z|/2))) := Real.exp_pos _
    have h8 : 1 ≤ Real.exp (|z| * (u+1:ℕ) / 2) := Real.one_le_exp (by positivity)
    rw [show u + 1 + v = u + v + 1 by ring, h5]
    have hE := Real.exp_pos (|z|/2)
    constructor
    · rw [e, mul_assoc]
      exact (mul_le_mul_of_nonneg_left h1 hE.le).trans (le_add_of_nonneg_right h7.le)
    · have h9 := mul_le_mul_of_nonneg_left h2 hE.le
      have h10 : (v:ℝ) * Real.exp (-(((u+v:ℕ):ℝ) * (|z|/2))) ≤
          Real.exp (|z| * (u+1:ℕ) / 2) * chi z v := by
        calc (v:ℝ) * Real.exp (-(((u+v:ℕ):ℝ) * (|z|/2))) ≤ v * 1 := by gcongr
          _ ≤ 1 * chi z v := by rw [mul_one, one_mul]; exact h4
          _ ≤ _ := by gcongr
      rw [e] at h10 ⊢
      push_cast at h10 ⊢
      linarith

/-- |z| u ≤ h⁰ ≤ |z| u + 2 log(1 + u/v). -/
theorem refH_bounds (z : ℝ) {r : Step} (hv : 1 ≤ r.v) :
    |z| * r.u ≤ r.refH z ∧ r.refH z ≤ |z| * r.u + 2 * Real.log ((r.u + r.v) / r.v) := by
  obtain ⟨h1, h2⟩ := chi_add_bounds z hv r.u
  have h3 := Step.chi_v_pos z hv
  have h4 := Step.chi_s_pos z (r := r) hv
  have hv' : (0:ℝ) < r.v := by exact_mod_cast hv
  unfold Step.refH
  constructor
  · have h5 : Real.exp (|z| * r.u / 2) ≤ chi z (r.u + r.v) / chi z r.v := (le_div_iff₀ h3).2 h1
    have h6 := (Real.le_log_iff_exp_le (div_pos h4 h3)).2 h5
    linarith
  · have h5 : chi z (r.u + r.v) / chi z r.v ≤ (r.u + r.v) / r.v * Real.exp (|z| * r.u / 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ h3 hv']
      linarith
    have h6 := Real.log_le_log (div_pos h4 h3) h5
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h6
    linarith

/-! ### The solution as bounded continuous functions -/

variable {α : ℝ}

/-- l_j. -/
def lE (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ := const ℝ (lP0 α z j) + (dev α b z j).fn

/-- h_j. -/
def hE (α b z : ℝ) (j : ℕ) : ℝ →ᵇ ℝ :=
  const ℝ ((row α j).refH z) + phiB (wt_wt α j z) (dev α b z j).fn

theorem lE_apply (α b z : ℝ) (j : ℕ) (x : ℝ) : lE α b z j x = lP0 α z j + (dev α b z j).fn x := rfl

theorem hE_apply (α b z : ℝ) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    hE α b z j x = hP α z j (lE α b z j x) := by
  rw [hP_eq α z hj, lE_apply, add_sub_cancel_left]; rfl

theorem lE_eq (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ len α)
    (x : ℝ) : lE α b z j x = (if j = 1 then ampl α b * sP α x else 0) +
      KP α (len α) (fun i => hE α b z i) j x := by
  have h3 := (planeSol h0 h b z).nl j h1 h2 x
  have h4 := KP_congr (α := α) (N := len α) (h := fun i y => hP α z i (lP0 α z i + (dev α b z i).fn y))
    (h' := fun i => hE α b z i) (fun i h5 _ y => (hE_apply α b z h5 y).symm) h1 h2 x
  rw [h4] at h3
  exact h3

/-- |h_j - |z| u_j| ≤ 2 log(1 + u_j/v_j) + 2 ‖l_j - l_j⁰‖. -/
theorem hE_ref (α b z : ℝ) (j : ℕ) (x : ℝ) : |hE α b z j x - |z| * (row α j).u| ≤
    2 * Real.log (((row α j).u + (row α j).v) / (row α j).v) + 2 * ‖dev α b z j‖ := by
  obtain ⟨h1, h2⟩ := refH_bounds z (v_pos α j)
  have h3 := abs_phi_le (wt_wt α j z) ((dev α b z j).fn x)
  have h4 : |(dev α b z j).fn x| ≤ ‖dev α b z j‖ := (dev α b z j).abs_le_norm x
  have e : hE α b z j x = (row α j).refH z + phi (wt₁ α j z) (wt₂ α j z) ((dev α b z j).fn x) := rfl
  rw [e]
  have h5 := abs_le.1 h3
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h5.1, h5.2]

/-- The pressure function P = (s_α * h_1)(0) - b e_*. -/
def Pr (α b z : ℝ) : ℝ := conv (sP α) (fun x => hP α z 1 (lP0 α z 1 + (dev α b z 1).fn x)) 0 -
  b * eStar α

theorem Pr_eq (α b z : ℝ) : Pr α b z = conv (sP α) (hE α b z 1) 0 - b * eStar α := by
  unfold Pr
  rw [show (fun x => hP α z 1 (lP0 α z 1 + (dev α b z 1).fn x)) = hE α b z 1 from
    funext fun x => (hE_apply α b z le_rfl x).symm]

/-! ### Summation by parts with h -/

namespace Competitor
variable {T ρ : ℕ → ℝ → ℝ} {τ : ℝ → ℝ}

theorem linear_prefix (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) (C : Competitor α (len α) T ρ τ) (t : ℕ)
    (ht : ((t+1:ℕ):ℕ∞) ≤ len α) :
    ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * hE α b z (j+1) x) -
      ∫ x, holes (len α) T ρ τ (j+1) x * lE α b z (j+1) x) =
        conv (sP α) (hE α b z 1) 0 - ampl α b * conv (sP α) (holes (len α) T ρ τ 1) 0 -
          if ((t+1:ℕ):ℕ∞) < len α then bdy α (holes (len α) T ρ τ) (hE α b z) (t+1+1) else 0 := by
  have hL := isLen_len h0 h
  have h1 := C.pair hL (hE α b z) t ht
  have hs : BM (sP α) := ⟨(continuous_sP h0).measurable, by
    obtain ⟨M, hM⟩ := (den_sP h0).bdd
    exact ⟨M, fun x => by rw [Real.norm_of_nonneg (sP_pos h0 x).le]; exact hM x⟩⟩
  have hb : ∀ φ : ℝ →ᵇ ℝ, BM φ := fun φ =>
    ⟨(map_continuous φ).measurable, ‖φ‖, φ.norm_coe_le_norm⟩
  have h2 : ∀ j ∈ Finset.range (t+1), (∫ x, holes (len α) T ρ τ (j+1) x * lE α b z (j+1) x) =
      (if j = 0 then ampl α b * ∫ x, holes (len α) T ρ τ 1 x * sP α x else 0) +
        ∫ x, holes (len α) T ρ τ (j+1) x * KP α (len α) (fun i => hE α b z i) (j+1) x := by
    intro j hj
    have hj' : ((j+1:ℕ):ℕ∞) ≤ len α :=
      le_trans (by exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)) ht
    have iH := C.int_H (show 1 ≤ j+1 by omega) hj'
    have iK := (pair_KP hL iH (hE α b z) (show 1 ≤ j+1 by omega) hj').1
    simp only [lE_eq h0 h b z (show 1 ≤ j+1 by omega) hj']
    rcases Nat.eq_zero_or_pos j with rfl | h4
    · simp only [zero_add, ite_true, mul_add] at iK iH ⊢
      have i1 : Integrable fun x => holes (len α) T ρ τ 1 x * (ampl α b * sP α x) :=
        ((mul_bdd_int iH hs).const_mul (ampl α b)).congr
          (Eventually.of_forall fun x => by simp only; ring)
      rw [integral_add i1 iK, ← integral_const_mul]
      congr 1
      exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
    · simp only [ite_eq_right (show ¬ j + 1 = 1 by omega), ite_eq_right h4.ne', zero_add]
  have h3 : ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * hE α b z (j+1) x) -
      ∫ x, holes (len α) T ρ τ (j+1) x * lE α b z (j+1) x) =
      ∑ j ∈ Finset.range (t+1), ((∫ x, T (j+1) x * hE α b z (j+1) x) -
        ∫ x, holes (len α) T ρ τ (j+1) x * KP α (len α) (fun i => hE α b z i) (j+1) x) -
      ampl α b * ∫ x, holes (len α) T ρ τ 1 x * sP α x := by
    rw [Finset.sum_congr rfl fun j hj => by rw [h2 j hj, ← sub_sub, sub_right_comm],
      Finset.sum_sub_distrib, Finset.sum_ite_eq' (Finset.range (t+1)) 0,
      ite_eq_left (Finset.mem_range.2 (Nat.succ_pos t))]
  have h4 : ∫ x, holes (len α) T ρ τ 1 x * sP α x = conv (sP α) (holes (len α) T ρ τ 1) 0 := by
    rw [conv_zero]; simp only [mul_comm]
  rw [h3, h1, h4, conv_zero α (hE α b z 1)]
  ring

/-! ### The boundary term at the interchanges -/

theorem conv_sub_const {k : ℝ → ℝ} (hk : Half k) (φ : ℝ →ᵇ ℝ) (c x : ℝ) :
    conv k φ x = c / 2 + conv k (φ - const ℝ c : ℝ →ᵇ ℝ) x := by
  have h1 := hk.S.cv_sub (hk.bm φ) (BM.const c) x
  rw [hk.S.cv_const] at h1
  rw [hk.conv_eq, hk.conv_eq]
  have e : (⇑(φ - const ℝ c) : ℝ → ℝ) = fun y => φ y - c := rfl
  rw [e]
  linarith

/-- ⟨H, s * φ⟩ = (a/2) ∫H + O(M/2 ∫H) for |φ - a| ≤ M. -/
theorem pair_near {k : ℝ → ℝ} (hk : Half k) (φ : ℝ →ᵇ ℝ) {a M : ℝ} (hM : ∀ x, |φ x - a| ≤ M)
    {H : ℝ → ℝ} (hH : Integrable H) (hp : ∀ᵐ x, 0 ≤ H x) :
    |(∫ x, H x * conv k φ x) - a / 2 * ∫ x, H x| ≤ M / 2 * ∫ x, H x := by
  have h1 := pair_abs_le hk (φ - const ℝ a) hM hH hp
  have h2 : ∫ x, H x * conv k φ x =
      a / 2 * (∫ x, H x) + ∫ x, H x * conv k (φ - const ℝ a : ℝ →ᵇ ℝ) x := by
    rw [← integral_const_mul, ← integral_add (hH.const_mul _) (mul_bdd_int hH (hk.conv_bm _))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [conv_sub_const hk φ a x]; ring
  rw [h2, add_sub_cancel_left]
  exact h1

theorem tendsto_log_div (hL : IsLen α ⊤) : Tendsto (fun t => Real.log (1 + (row α t).u) *
    ((row α t).u:ℝ)⁻¹) atTop (𝓝 0) := by
  have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
  have h2 : Tendsto (fun t => 1 + ((row α t).u:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (hL.isInf.tendsto_u hL.pos hL.le_half)
  refine (h1.comp h2).congr fun t => ?_
  simp only [Function.comp, pow_one, one_mul, div_eq_mul_inv]
  rw [show 1 + ((row α t).u:ℝ) + -1 = (row α t).u by ring]

/-- The remainder in (4.34): the limit is |z| (1/2 - ν'). -/
theorem bdy_tendsto (hL : IsLen α ⊤) (C : Competitor α ⊤ T ρ τ) (b z : ℝ) :
    Tendsto (fun t => bdy α (holes ⊤ T ρ τ) (hE α b z) (t+1)) (swf α)
      (𝓝 (|z| / 2 * (1 - 2 * nuS α ⊤ ρ τ))) := by
  have h0 := hL.pos
  have h := hL.le_half
  set D := 4 * π * Real.sin (π * α) * |b| * bdC α with hD
  have hdev : ∀ j, ‖dev α b z j‖ ≤ D := dev_norm h0 h b z
  set m : ℕ → ℝ := fun t => ∫ x, holes ⊤ T ρ τ t x with hm
  have m1 : Tendsto (fun t => m t) (swf α) (𝓝 0) := (C.mass_tendsto hL).1
  have m2 : Tendsto (fun t => m (t+1)) (swf α) (𝓝 0) := (C.mass_tendsto hL).2
  have hlog : Tendsto (fun t => Real.log (1 + (row α t).u) * m (t+1)) (swf α) (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ ((tendsto_log_div hL).mono_left swf_le)
    · exact Eventually.of_forall fun t => mul_nonneg (Real.log_nonneg (by
        have : (0:ℝ) ≤ (row α t).u := Nat.cast_nonneg _
        linarith)) (C.H_mass_nonneg (by omega) le_top)
    · filter_upwards [swf_sw, swf_ge 1] with t h2 h1
      exact mul_le_mul_of_nonneg_left (C.mass_bound hL h1 h2).2 (Real.log_nonneg (by
        have : (0:ℝ) ≤ (row α t).u := Nat.cast_nonneg _
        linarith))
  have herr : Tendsto (fun t => (Real.log 2 + D) * m t + (Real.log (1 + (row α t).u) * m (t+1) +
      D * m (t+1))) (swf α) (𝓝 0) := by
    have := (m1.const_mul (Real.log 2 + D)).add (hlog.add (m2.const_mul D))
    simpa using this
  have hmain := (C.switch_tendsto hL).const_mul (|z|/2)
  rw [tendsto_iff_norm_sub_tendsto_zero] at hmain ⊢
  have h5 := hmain.add herr
  rw [add_zero] at h5
  refine squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) ?_ h5
  filter_upwards [swf_sw, swf_ge 1] with t hs h1
  have hk := half_sP (hL.c_pos (show 1 ≤ t+1 by omega) le_top)
  have hsg : (row α (t+1)).σ * (row α t).σ = -1 := by
    have h4 := sg_succ (hL.adm (show 1 ≤ t+1 by omega) le_top) (Nat.lt_succ_self t)
    rw [ite_eq_left hs] at h4
    rw [h4, neg_mul, sg_sq]
  have hu' : (row α (t+1)).u = (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
  have hv' : (row α (t+1)).v = (row α t).u + (row α t).v := by rw [row_succ h, Step.next_sw _ hs.2]
  have hv : (1:ℝ) ≤ (row α t).v := by exact_mod_cast v_pos α t
  have hu : (1:ℝ) ≤ (row α t).u := by exact_mod_cast u_pos α t h1
  -- the two pairings
  have b1 : ∀ x, |hE α b z (t+1) x - |z| * (row α t).v| ≤ 2 * Real.log 2 + 2 * D := fun x => by
    have h6 := hE_ref α b z (t+1) x
    rw [hu', hv'] at h6
    refine h6.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_) zero_le_two)
      (mul_le_mul_of_nonneg_left (hdev _) zero_le_two))
    · push_cast; positivity
    · push_cast; rw [div_le_iff₀ (by positivity)]; linarith
  have b2 : ∀ x, |hE α b z t x - |z| * (row α t).u| ≤
      2 * Real.log (1 + (row α t).u) + 2 * D := fun x => by
    refine (hE_ref α b z t x).trans (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_log ?_ ?_)
      zero_le_two) (mul_le_mul_of_nonneg_left (hdev _) zero_le_two))
    · positivity
    · rw [div_le_iff₀ (by positivity)]; nlinarith
  have p1 := pair_near hk (hE α b z (t+1)) b1 (C.int_H h1 le_top) (C.H_nonneg h1 le_top)
  have p2 := pair_near hk (hE α b z t) b2 (C.int_H (show 1 ≤ t+1 by omega) le_top)
    (C.H_nonneg (by omega) le_top)
  have e : bdy α (holes ⊤ T ρ τ) (hE α b z) (t+1) =
      (∫ x, holes ⊤ T ρ τ t x * conv (sP (row α (t+1)).c) (hE α b z (t+1)) x) +
        ∫ x, holes ⊤ T ρ τ (t+1) x * conv (sP (row α (t+1)).c) (hE α b z t) x := by
    unfold bdy
    rw [ite_eq_left (by omega), Nat.add_sub_cancel, hsg]; ring
  rw [e]
  have h7 : ‖(∫ x, holes ⊤ T ρ τ t x * conv (sP (row α (t+1)).c) (hE α b z (t+1)) x) +
        (∫ x, holes ⊤ T ρ τ (t+1) x * conv (sP (row α (t+1)).c) (hE α b z t) x) -
        |z| / 2 * (((row α t).v:ℝ) * m t + (row α t).u * m (t+1))‖ ≤
      (Real.log 2 + D) * m t + (Real.log (1 + (row α t).u) * m (t+1) + D * m (t+1)) := by
    rw [Real.norm_eq_abs]
    have q1 := abs_le.1 p1
    have q2 := abs_le.1 p2
    refine abs_le.2 ⟨?_, ?_⟩ <;> simp only [hm] <;> linarith [q1.1, q1.2, q2.1, q2.2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (|z| / 2 * (((row α t).v:ℝ) * m t +
    (row α t).u * m (t+1))) _).trans ?_
  rw [add_comm]
  exact add_le_add le_rfl h7

end Competitor

#print axioms Competitor.linear_prefix
#print axioms Competitor.bdy_tendsto
end XXZ.AnnalsGibbs.TBA.Plane
end
