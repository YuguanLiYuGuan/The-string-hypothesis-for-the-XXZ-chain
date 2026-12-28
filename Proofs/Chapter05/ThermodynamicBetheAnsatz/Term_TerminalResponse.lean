import AnnalsGibbs.ClaudeTBAResp
import AnnalsGibbs.ClaudeTBAPlaneCont

/-!
Section 5.4, "The terminal equation": the response of the equations on a finite table to a bounded
source added to h.  For δl = 𝒦 δh, δh = q δl + A there is exactly one bounded solution, and
⟨e₁ s_α, δh⟩ = Σ_j ⟨T_j, A_j⟩.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞} {J : ℕ}

/-- The linear response to a source A in h: δl = 𝒦 δh, δh = q δl + A has exactly one bounded solution, and
(s_α * δh_1)(0) = Σ_j ∫ T_j A_j. -/
theorem source_response (h : Complete α J) (b z : ℝ) (A : ℕ → ℝ →ᵇ ℝ) :
    ∃ dl dh : ℕ → ℝ →ᵇ ℝ,
      (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl j x = KP α J (fun i y => dh i y) j x) ∧
        ∀ x, dh j x = qP α z j (lE α b z j x) * dl j x + A j x) ∧
      (∀ dl' dh' : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl' j x = KP α J (fun i y => dh' i y) j x) ∧
        ∀ x, dh' j x = qP α z j (lE α b z j x) * dl' j x + A j x) →
        ∀ j, 1 ≤ j → j ≤ J → dl' j = dl j ∧ dh' j = dh j) ∧
      conv (sP α) (dh 1) 0 = ∑ j ∈ Finset.range J, ∫ x, (tot α b z (j+1)).fn x * A (j+1) x := by
  have hL := h.isLen
  have cast : ∀ {j : ℕ}, j ≤ J → (j:ℕ∞) ≤ (J:ℕ∞) := fun h => by exact_mod_cast h
  obtain ⟨u, h1, h2, h3⟩ := lin_response h b z fun j => KB α J A j
  have hd : ∀ j, 1 ≤ j → ∀ x, (qE α b z j * u j + A j) x = qP α z j (lE α b z j x) * u j x + A j x := fun j hj x => by
    rw [add_apply, mul_apply, qE_apply α b z hj]
  -- 𝒦 (q w + A) = 𝒦 A + 𝒦 (q w)
  have hK : ∀ (w : ℕ → ℝ →ᵇ ℝ) (dh : ℕ → ℝ →ᵇ ℝ), (∀ j, 1 ≤ j → j ≤ J → ∀ x, dh j x = qP α z j (lE α b z j x) * w j x + A j x) →
      ∀ j, 1 ≤ j → j ≤ J → ∀ x, KP α J (fun i y => dh i y) j x =
        KB α J A j x + KP α J (fun i y => qP α z i (lE α b z i y) * w i y) j x := by
    intro w dh hw j hj hjJ x
    have e1 : KP α J (fun i y => dh i y) j x = KB α J (fun i => A i + qE α b z i * w i) j x := by
      rw [← KP_KB hL hj (cast hjJ)]
      refine KP_congr (fun i h4 h5 y => ?_) hj (cast hjJ) x
      rw [hw i h4 (by exact_mod_cast h5), add_apply, mul_apply, qE_apply α b z h4, add_comm]
    have e2 : KP α J (fun i y => qP α z i (lE α b z i y) * w i y) j x = KB α J (fun i => qE α b z i * w i) j x := by
      rw [← KP_KB hL hj (cast hjJ)]
      refine KP_congr (fun i h4 _ y => ?_) hj (cast hjJ) x
      rw [mul_apply, qE_apply α b z h4]
    rw [e1, e2, KB_add, add_apply]
  refine ⟨u, fun j => qE α b z j * u j + A j, fun j hj hjJ => ⟨fun x => ?_, hd j hj⟩, fun dl' dh' h' j hj hjJ => ?_, ?_⟩
  · rw [hK u _ (fun i h4 _ => hd i h4) j hj hjJ x]
    exact h1 j hj hjJ x
  · have e1 : dl' j = u j := h2 dl' (fun i h4 h5 x => by
      rw [(h' i h4 h5).1 x, hK dl' dh' (fun m h6 h7 => (h' m h6 h7).2) i h4 h5 x]) j hj hjJ
    refine ⟨e1, BoundedContinuousFunction.ext fun x => ?_⟩
    rw [(h' j hj hjJ).2 x, hd j hj x, e1]
  · obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := h.one_le; omega⟩
    have h4 := (eqComp hL b z).pair hL A t le_rfl
    rw [ite_eq_right (lt_irrefl _), sub_zero] at h4
    rw [conv_zero] at h3 ⊢
    have i1 : Integrable fun x => sP α x * (qP α z 1 (lE α b z 1 x) * u 1 x) := by
      have := ((den_sP h.pos).ci.int).mul_bdd (c := ‖qE α b z 1 * u 1‖) (map_continuous (qE α b z 1 * u 1)).aestronglyMeasurable
        (Eventually.of_forall fun x => (qE α b z 1 * u 1).norm_coe_le_norm x)
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [mul_apply, qE_apply α b z le_rfl]
    have i2 : Integrable fun x => sP α x * A 1 x :=
      ((den_sP h.pos).ci.int).mul_bdd (c := ‖A 1‖) (map_continuous (A 1)).aestronglyMeasurable
        (Eventually.of_forall fun x => (A 1).norm_coe_le_norm x)
    have e1 : ∫ x, sP α x * (qE α b z 1 * u 1 + A 1) x =
        (∫ x, sP α x * (qP α z 1 (lE α b z 1 x) * u 1 x)) + ∫ x, sP α x * A 1 x := by
      rw [← integral_add i1 i2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hd 1 le_rfl x]; ring
    rw [e1, h3, ← h4, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h5 : j + 1 ≤ t + 1 := by have := Finset.mem_range.1 hj; omega
    have h6 : 1 ≤ j + 1 := by omega
    have e2 : ∫ x, holes ((t+1:ℕ):ℕ∞) (TE α b z) (rhoE ((t+1:ℕ):ℕ∞) α b z)
        (tauE ((t+1:ℕ):ℕ∞) α b z) (j+1) x * KP α ((t+1:ℕ):ℕ∞) (fun i => A i) (j+1) x =
          ∫ x, (hole α b z (j+1)).fn x * KB α ((t+1:ℕ):ℕ∞) A (j+1) x :=
      integral_congr_ae (Eventually.of_forall fun x => by
        simp only
        rw [holes_eq hL b z h6 (cast h5) x, KP_KB hL h6 (cast h5)])
    rw [e2]
    change _ + ((∫ x, (tot α b z (j+1)).fn x * A (j+1) x) - _) = _
    ring

/-! ### The source of the terminal row -/

/-- The length s = u + v of the closed table. -/
def per (α : ℝ) (J : ℕ) : ℝ := (row α J).u + (row α J).v

theorem terminal_odd (g t : ℝ) :
    -2 * Real.sinh g * Real.exp t / (1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t)) =
      1 - (1 + Real.exp (t - g))⁻¹ - (1 + Real.exp (-t - g))⁻¹ := by
  have h1 : Real.exp (t - g) = Real.exp t / Real.exp g := Real.exp_sub t g
  have h2 : Real.exp (-t - g) = 1 / (Real.exp t * Real.exp g) := by
    rw [show -t - g = -(t + g) by ring, Real.exp_neg, Real.exp_add, one_div]
  have h3 : Real.exp (2*t) = Real.exp t ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [h1, h2, h3, Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
  have hx := Real.exp_pos t
  have hy := Real.exp_pos g
  generalize Real.exp t = x at hx ⊢
  generalize Real.exp g = y at hy ⊢
  have h4 : (0:ℝ) < y + x := by positivity
  have h5 : (0:ℝ) < x * y + 1 := by positivity
  have h6 : 1 + 2 * ((y + y⁻¹) / 2) * x + x^2 = (y + x) * (x * y + 1) / y := by field_simp; ring
  rw [h6]
  field_simp
  ring

/-- ∂_γ log(1 + 2 cosh γ e^l + e^{2l}) = θ̄₊ + θ̄₋ - 1 at fixed l. -/
theorem terminal_gamma (g t : ℝ) :
    HasDerivAt (fun g => Real.log (1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t)))
      ((1 + Real.exp (t - g))⁻¹ + (1 + Real.exp (-t - g))⁻¹ - 1) g := by
  have h1 : HasDerivAt (fun g => 1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t)) (2 * Real.sinh g * Real.exp t) g := by
    simpa using ((((Real.hasDerivAt_cosh g).const_mul 2).mul_const (Real.exp t)).const_add 1).add_const (Real.exp (2*t))
  have h2 : 0 < 1 + 2 * Real.cosh g * Real.exp t + Real.exp (2*t) := by
    have := Real.cosh_pos g
    positivity
  convert h1.log h2.ne' using 1
  linear_combination terminal_odd g t

/-- The variation B_* of h in the terminal row at fixed l, in the proof of (5.24). -/
def Bst (α : ℝ) (J : ℕ) (b z x₀ x : ℝ) : ℝ :=
  -2 * Real.sinh ((row α J).gam z) * Real.exp (lE α b z J x) /
      (1 + 2 * Real.cosh ((row α J).gam z) * Real.exp (lE α b z J x) + Real.exp (2 * lE α b z J x)) *
    (per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2))

/-- B_* = (1 - θ̄₊ - θ̄₋) (s/2) tanh(s(x₀-x)/2). -/
theorem Bst_eq (α : ℝ) (J : ℕ) (b z x₀ x : ℝ) : Bst α J b z x₀ x =
    (1 - thp α z J (lE α b z J x) - thm α z J (lE α b z J x)) * (per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2)) := by
  unfold Bst thp thm
  rw [terminal_odd]

theorem tanh_cont : Continuous Real.tanh := by
  have h : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [h]
  exact Real.continuous_sinh.div Real.continuous_cosh fun x => (Real.cosh_pos x).ne'

/-- B_* as a bounded continuous function. -/
def BstB (α : ℝ) (J : ℕ) (b z x₀ : ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (Bst α J b z x₀) (by
    have e : Bst α J b z x₀ = fun x => (1 - thE J α b z J x - thm α z J (lE α b z J x)) *
        (per α J / 2 * Real.tanh (per α J * (x₀ - x) / 2)) := funext fun x => by
      have h3 : thE J α b z J x = thp α z J (lE α b z J x) := ite_eq_left rfl
      rw [Bst_eq, h3]
    rw [e]
    exact ((continuous_const.sub (continuous_thE _ _ _ _ _)).sub (continuous_thm _ _ _ _)).mul
      (continuous_const.mul (tanh_cont.comp (by fun_prop)))) (|per α J / 2|) fun x => by
    rw [Bst_eq, norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := inv_one_add_exp (lE α b z J x - (row α J).gam z)
    have h2 := thm_mem α z J (lE α b z J x)
    have h3 : |1 - thp α z J (lE α b z J x) - thm α z J (lE α b z J x)| ≤ 1 := by
      rw [abs_le]
      unfold thp
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 := (Real.abs_tanh_lt_one (per α J * (x₀ - x) / 2)).le
    calc _ ≤ 1 * (|per α J / 2| * 1) := by gcongr
      _ = _ := by ring

theorem BstB_apply (α : ℝ) (J : ℕ) (b z x₀ x : ℝ) : BstB α J b z x₀ x = Bst α J b z x₀ x := rfl

/-- The terminal equation in the proof of (5.24).  The system δl = 𝒦 δh, δh = q δl + e_J B_* has exactly one bounded solution, and
(s_α * δh_1)(0) = ∫ T_J B_* = (s/2) ∫ W(x) tanh(s(x₀-x)/2) dx with W = T_J - ρ₊ - ρ₋. -/
theorem terminal_response (h : Complete α J) (b z x₀ : ℝ) :
    ∃ dl dh : ℕ → ℝ →ᵇ ℝ,
      (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl j x = KP α J (fun i y => dh i y) j x) ∧
        ∀ x, dh j x = qP α z j (lE α b z j x) * dl j x + if j = J then Bst α J b z x₀ x else 0) ∧
      (∀ dl' dh' : ℕ → ℝ →ᵇ ℝ, (∀ j, 1 ≤ j → j ≤ J → (∀ x, dl' j x = KP α J (fun i y => dh' i y) j x) ∧
        ∀ x, dh' j x = qP α z j (lE α b z j x) * dl' j x + if j = J then Bst α J b z x₀ x else 0) →
        ∀ j, 1 ≤ j → j ≤ J → dl' j = dl j ∧ dh' j = dh j) ∧
      conv (sP α) (dh 1) 0 = ∫ x, TE α b z J x * Bst α J b z x₀ x ∧
      conv (sP α) (dh 1) 0 = per α J / 2 * ∫ x, (TE α b z J x - rhoE J α b z J x - tauE J α b z x) *
        Real.tanh (per α J * (x₀ - x) / 2) := by
  have hA : ∀ j x, (if j = J then BstB α J b z x₀ else 0) x = if j = J then Bst α J b z x₀ x else 0 := fun j x => by
    split_ifs <;> rfl
  obtain ⟨dl, dh, h1, h2, h3⟩ := source_response h b z fun j => if j = J then BstB α J b z x₀ else 0
  simp only [hA] at h1 h2 h3
  have h4 : ∑ j ∈ Finset.range J, ∫ x, (tot α b z (j+1)).fn x * (if j + 1 = J then Bst α J b z x₀ x else 0) =
      ∫ x, TE α b z J x * Bst α J b z x₀ x := by
    have hJ := h.one_le
    rw [Finset.sum_eq_single (J - 1)]
    · have e : J - 1 + 1 = J := by omega
      rw [e]
      simp only [ite_eq_left rfl]; rfl
    · intro j _ hj
      have : j + 1 ≠ J := by omega
      simp only [ite_eq_right this, mul_zero, integral_zero]
    · intro hj
      exact absurd (Finset.mem_range.2 (by omega)) hj
  refine ⟨dl, dh, h1, h2, h3.trans h4, (h3.trans h4).trans ?_⟩
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h5 : thE J α b z J x = thp α z J (lE α b z J x) := ite_eq_left rfl
  simp only [Bst_eq, TE, rhoE, tauE, h5, ENat.toNat_natCast]
  ring

#print axioms source_response
#print axioms terminal_response
end XXZ.AnnalsGibbs.TBA.Plane
end
