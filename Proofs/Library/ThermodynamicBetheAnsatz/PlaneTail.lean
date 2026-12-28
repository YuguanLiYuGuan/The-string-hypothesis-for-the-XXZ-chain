import AnnalsGibbs.ClaudeTBAPlaneCont

/-!
Uniform tails of the weighted masses u_j ∫ρ_j for z < 0.  The fillings are O(exp(-|z| u_j)) with
constants that are uniform in the anisotropy, and every created length D_i = u_i + v_i enters the
list of lengths once.  This gives the convergence of ν along approximations of an irrational angle.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Bounds for the characters -/

theorem chi_closed (z : ℝ) : ∀ v : ℕ, (1 - Real.exp (-|z|)) * chi z v =
    Real.exp (|z| * (v - 1) / 2) - Real.exp (-(|z| * (v + 1) / 2))
  | 0 => by
    rw [chi_zero, mul_zero]
    have : |z| * (((0:ℕ):ℝ) - 1) / 2 = -(|z| * (((0:ℕ):ℝ) + 1) / 2) := by push_cast; ring
    rw [this, sub_self]
  | v+1 => by
    have ih := chi_closed z v
    have e1 : Real.exp (|z|/2) * Real.exp (|z| * (v - 1) / 2) =
        Real.exp (|z| * (((v+1:ℕ):ℝ) - 1) / 2) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have e2 : Real.exp (|z|/2) * Real.exp (-(|z| * (v + 1) / 2)) = Real.exp (-(v * (|z|/2))) := by
      rw [← Real.exp_add]; congr 1; ring
    have e3 : Real.exp (-|z|) * Real.exp (-(v * (|z|/2))) =
        Real.exp (-(|z| * (((v+1:ℕ):ℝ) + 1) / 2)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    rw [chi_succ]
    calc (1 - Real.exp (-|z|)) * (Real.exp (|z|/2) * chi z v + Real.exp (-(v * (|z|/2)))) =
        Real.exp (|z|/2) * ((1 - Real.exp (-|z|)) * chi z v) + (Real.exp (-(v * (|z|/2))) -
          Real.exp (-|z|) * Real.exp (-(v * (|z|/2)))) := by ring
      _ = _ := by rw [ih, mul_sub, e1, e2, e3]; ring

theorem chi_upper (z : ℝ) (v : ℕ) : (1 - Real.exp (-|z|)) * chi z v ≤ Real.exp (|z| * (v - 1) / 2) := by
  rw [chi_closed]; linarith [Real.exp_pos (-(|z| * (v + 1) / 2))]

theorem chi_lower (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : Real.exp (|z| * (u - 1) / 2) ≤ chi z u := by
  obtain ⟨i, rfl⟩ : ∃ i, u = i + 1 := ⟨u - 1, by omega⟩
  have h1 := (chi_add_bounds z le_rfl i).1
  rw [chi_one, mul_one] at h1
  refine le_trans (le_of_eq ?_) h1
  congr 1; push_cast; ring

theorem kappa_nonneg (z : ℝ) : 0 ≤ 1 - Real.exp (-|z|) := by
  have : Real.exp (-|z|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg z))
  linarith

/-- κ χ_v² ≤ exp(-|z| u) χ_u χ_{u+2v}. -/
theorem chi_ratio (z : ℝ) {u v : ℕ} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (1 - Real.exp (-|z|)) * chi z v ^ 2 ≤ Real.exp (-(|z| * u)) * (chi z u * chi z (u + 2*v)) := by
  have h1 := chi_upper z v
  have h2 := chi_lower z hu
  have h3 := (chi_add_bounds z hv (u+v)).1
  have hv0 : 0 < chi z v := chi_pos z hv
  rw [show u + v + v = u + 2*v by ring] at h3
  have h4 : Real.exp (|z| * (v - 1) / 2) = Real.exp (-(|z| * u)) *
      (Real.exp (|z| * (u - 1) / 2) * Real.exp (|z| * (u+v:ℕ) / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc _ = ((1 - Real.exp (-|z|)) * chi z v) * chi z v := by ring
    _ ≤ Real.exp (|z| * (v - 1) / 2) * chi z v := mul_le_mul_of_nonneg_right h1 hv0.le
    _ = Real.exp (-(|z| * u)) * (Real.exp (|z| * (u - 1) / 2) *
        (Real.exp (|z| * (u+v:ℕ) / 2) * chi z v)) := by rw [h4]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h2 h3 (by positivity) (chi_pos z hu).le)
        (Real.exp_pos _).le

/-- κ χ_v exp(-|z| (u+v)/2) ≤ exp(-|z| u) χ_u. -/
theorem chi_ratio' (z : ℝ) {u : ℕ} (hu : 1 ≤ u) (v : ℕ) :
    (1 - Real.exp (-|z|)) * chi z v * Real.exp (-(|z| * (u+v:ℕ) / 2)) ≤
      Real.exp (-(|z| * u)) * chi z u := by
  have h1 := chi_upper z v
  have h2 := chi_lower z hu
  have h4 : Real.exp (|z| * (v - 1) / 2) * Real.exp (-(|z| * (u+v:ℕ) / 2)) =
      Real.exp (-(|z| * u)) * Real.exp (|z| * (u - 1) / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; ring
  calc _ ≤ Real.exp (|z| * (v - 1) / 2) * Real.exp (-(|z| * (u+v:ℕ) / 2)) :=
        mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
    _ = _ := h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le

/-! ### Fillings and masses -/

theorem inv_le_exp_neg (t : ℝ) : (1 + Real.exp t)⁻¹ ≤ Real.exp (-t) := by
  rw [Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos t) (by linarith)

variable {α : ℝ} {N : ℕ∞}

/-- For z ≤ 0 the fillings are at most exp(D) exp(-|z| u)/(1 - exp(-|z|)). -/
theorem fill_le (hL : IsLen α N) {b z : ℝ} (hz : z ≤ 0) {D : ℝ} {j : ℕ} (hD : ‖dev α b z j‖ ≤ D)
    (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) (x : ℝ) :
    (1 - Real.exp (-|z|)) * thE N α b z j x ≤ Real.exp D * Real.exp (-(|z| * (row α j).u)) ∧
      ((j:ℕ∞) = N → (1 - Real.exp (-|z|)) * thm α z j (lE α b z j x) ≤
        Real.exp D * Real.exp (-(|z| * (row α j).v))) := by
  have hu := u_pos α j h1
  have hv := v_pos α j
  have hk := kappa_nonneg z
  have hd := abs_le.1 (((dev α b z j).abs_le_norm x).trans hD)
  have cu := chi_pos z hu
  have cv := chi_pos z hv
  have cw : 0 < chi z ((row α j).u + 2 * (row α j).v) := chi_pos z (by omega)
  have hg : (row α j).gam z = -(|z| * ((row α j).u + (row α j).v : ℕ) / 2) := by
    unfold Step.gam; rw [abs_of_nonpos hz]; ring
  constructor
  · unfold thE thp
    by_cases h3 : (j:ℕ∞) = N
    · have hd0 := (hL.last j h3.symm).2
      have e0 : lP0 α z j = (row α j).refE z := ite_eq_left hd0
      rw [ite_eq_left h3]
      have h4 : (1 + Real.exp (lE α b z j x - (row α j).gam z))⁻¹ ≤ Real.exp D *
          (chi z (row α j).v / chi z (row α j).u * Real.exp ((row α j).gam z)) := by
        refine (inv_le_exp_neg _).trans ?_
        have e1 : chi z (row α j).v / chi z (row α j).u = Real.exp (-(row α j).refE z) := by
          rw [Real.exp_neg, Step.exp_refE z hu hv, inv_div]
        rw [e1, ← Real.exp_add, ← Real.exp_add, lE_apply, e0]
        exact Real.exp_le_exp.2 (by linarith [hd.1])
      refine (mul_le_mul_of_nonneg_left h4 hk).trans ?_
      have h5 := chi_ratio' z hu (row α j).v
      rw [← hg] at h5
      calc _ = Real.exp D * (((1 - Real.exp (-|z|)) * chi z (row α j).v *
            Real.exp ((row α j).gam z)) / chi z (row α j).u) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ cu).2 h5) (Real.exp_pos _).le
    · have hd0 : (row α j).d ≠ 0 := (hL.d_pos j h1 (lt_of_le_of_ne h2 h3)).ne'
      have e0 : lP0 α z j = (row α j).refL z := ite_eq_right hd0
      rw [ite_eq_right h3]
      have h4 : (1 + Real.exp (lE α b z j x))⁻¹ ≤ Real.exp D * (chi z (row α j).v ^ 2 /
          (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v))) := by
        refine (inv_le_exp_neg _).trans ?_
        have e1 : chi z (row α j).v ^ 2 / (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v)) =
            Real.exp (-(row α j).refL z) := by
          rw [Real.exp_neg, Step.refL, Real.exp_log (by positivity), inv_div]
        rw [e1, ← Real.exp_add, lE_apply, e0]
        exact Real.exp_le_exp.2 (by linarith [hd.1])
      refine (mul_le_mul_of_nonneg_left h4 hk).trans ?_
      calc _ = Real.exp D * (((1 - Real.exp (-|z|)) * chi z (row α j).v ^ 2) /
            (chi z (row α j).u * chi z ((row α j).u + 2 * (row α j).v))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).2 (chi_ratio z hu hv))
            (Real.exp_pos _).le
  · intro h3
    have hd0 := (hL.last j h3.symm).2
    have e0 : lP0 α z j = (row α j).refE z := ite_eq_left hd0
    unfold thm
    have h4 : (1 + Real.exp (-lE α b z j x - (row α j).gam z))⁻¹ ≤ Real.exp D *
        (chi z (row α j).u / chi z (row α j).v * Real.exp ((row α j).gam z)) := by
      refine (inv_le_exp_neg _).trans ?_
      rw [← Step.exp_refE z hu hv, ← Real.exp_add, ← Real.exp_add, lE_apply, e0]
      exact Real.exp_le_exp.2 (by linarith [hd.2])
    refine (mul_le_mul_of_nonneg_left h4 hk).trans ?_
    have h5 := chi_ratio' z hv (row α j).u
    rw [add_comm (row α j).v, ← hg] at h5
    calc _ = Real.exp D * (((1 - Real.exp (-|z|)) * chi z (row α j).u *
          Real.exp ((row α j).gam z)) / chi z (row α j).v) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀ cv).2 h5) (Real.exp_pos _).le

/-- ∫ T θ ≤ c ∫ T. -/
theorem mass_le (f : BInt) (hf : ∀ x, 0 ≤ f.fn x) {θ : ℝ → ℝ} (hc : Continuous θ)
    (hθ : ∀ x, 0 < θ x ∧ θ x < 1) {k c B : ℝ} (hc0 : 0 ≤ c) (hB : ‖f‖ ≤ B)
    (h : ∀ x, k * θ x ≤ c) : k * ∫ x, f.fn x * θ x ≤ c * B := by
  rw [← integral_const_mul]
  have h1 : ∫ x, k * (f.fn x * θ x) ≤ ∫ x, c * f.fn x :=
    integral_mono ((mul_bdd_int f.integrable (bm_of_mem hc hθ)).const_mul _)
      (f.integrable.const_mul _) fun x => by
        have := mul_le_mul_of_nonneg_right (h x) (hf x)
        simp only
        linarith
  refine h1.trans ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (f.integral_abs_le.trans hB)) hc0
  exact integral_mono f.integrable f.integrable.abs fun x => le_abs_self _

/-- The weighted masses at equilibrium. -/
def spE (N : ℕ∞) (α b z : ℝ) : ℕ → ℝ :=
  spc N (fun i => (row α i).u * ∫ x, rhoE N α b z i x) (fun i => (row α i).v * ∫ x, tauE N α b z x)

/-- n exp(-y n). -/
def wgt (y : ℝ) (n : ℕ) : ℝ := n * Real.exp (-(y * n))

theorem wgt_nonneg (y : ℝ) (n : ℕ) : 0 ≤ wgt y n := by unfold wgt; positivity

theorem wgt_le {y : ℝ} (hy : 0 < y) (n : ℕ) : wgt y n ≤ 2 / y * Real.exp (-(y * n / 2)) := by
  have h1 : y * n / 2 ≤ Real.exp (y * n / 2) := by linarith [Real.add_one_le_exp (y * n / 2)]
  have h2 : (n:ℝ) ≤ 2 / y * Real.exp (y * n / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hy]; linarith
  have h3 : Real.exp (-(y * n)) = Real.exp (-(y * n / 2)) * Real.exp (-(y * n / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (y * n / 2) * Real.exp (-(y * n / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  unfold wgt
  rw [h3]
  calc (n:ℝ) * (Real.exp (-(y * n / 2)) * Real.exp (-(y * n / 2)))
      ≤ (2 / y * Real.exp (y * n / 2)) * (Real.exp (-(y * n / 2)) * Real.exp (-(y * n / 2))) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = 2 / y * (Real.exp (y * n / 2) * Real.exp (-(y * n / 2))) * Real.exp (-(y * n / 2)) := by ring
    _ = _ := by rw [h4, mul_one]

/-- Each row uses up one length and creates D = u + v. -/
theorem lengths_step (h : α ≤ 1/2) (f : ℕ → ℝ) (j : ℕ) : f (row α (j+1)).u + f (row α (j+1)).v =
    f (row α j).v + f ((row α j).u + (row α j).v) := by
  rw [row_succ h]
  by_cases hs : (row α j).d < (row α j).c
  · rw [Step.next_sw _ hs]
  · rw [Step.next_not _ hs]; exact add_comm _ _

/-- The potential that telescopes the lengths. -/
def pot (N : ℕ∞) (α y : ℝ) (j : ℕ) : ℝ := if (j:ℕ∞) < N then wgt y (row α j).v else 0

theorem pot_nonneg (N : ℕ∞) (α y : ℝ) (j : ℕ) : 0 ≤ pot N α y j := by
  unfold pot; split_ifs
  · exact wgt_nonneg _ _
  · exact le_rfl

theorem spE_le (hL : IsLen α N) {y : ℝ} (hy : 0 < y) {b z : ℝ} (hz : z ≤ -y) {D B : ℝ}
    (hD : ∀ j, ‖dev α b z j‖ ≤ D) (hB : bdC α ≤ B) (j : ℕ) : spE N α b z j ≤
      Real.exp D * B / (1 - Real.exp (-y)) *
        (pot N α y j - pot N α y (j+1) + wgt y ((row α j).u + (row α j).v)) := by
  have hz0 : z ≤ 0 := by linarith
  have hyz : y ≤ |z| := by rw [abs_of_nonpos hz0]; linarith
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((tot_norm hL.pos hL.le_half b z j).trans hB)
  have hk : 0 < 1 - Real.exp (-y) := by
    have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hkk : 1 - Real.exp (-y) ≤ 1 - Real.exp (-|z|) := by
    have := Real.exp_le_exp.2 (neg_le_neg hyz); linarith
  set C := Real.exp D * B / (1 - Real.exp (-y)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hsum := lengths_step hL.le_half (wgt y) j
  -- the bounds for the two species
  have key : ∀ (θ : ℝ → ℝ) (m : ℕ), Continuous θ → (∀ x, 0 < θ x ∧ θ x < 1) →
      (∀ x, (1 - Real.exp (-|z|)) * θ x ≤ Real.exp D * Real.exp (-(|z| * m))) →
      (m:ℝ) * ∫ x, (tot α b z (j+1)).fn x * θ x ≤ C * wgt y m := by
    intro θ m c1 c2 c3
    have h4 := mass_le (tot α b z (j+1)) (tot_nonneg hL.pos hL.le_half b z (j+1)) c1 c2
      (k := 1 - Real.exp (-y)) (c := Real.exp D * Real.exp (-(y * m))) (by positivity)
      ((tot_norm hL.pos hL.le_half b z (j+1)).trans hB) fun x => by
        refine (mul_le_mul_of_nonneg_right hkk (c2 x).1.le).trans ((c3 x).trans ?_)
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
        exact neg_le_neg (mul_le_mul_of_nonneg_right hyz (Nat.cast_nonneg _))
    have h5 : ∫ x, (tot α b z (j+1)).fn x * θ x ≤ C * Real.exp (-(y * m)) := by
      rw [hC, div_mul_eq_mul_div, le_div_iff₀ hk]
      linarith
    unfold wgt
    calc _ ≤ (m:ℝ) * (C * Real.exp (-(y * m))) := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)
      _ = _ := by ring
  unfold spE
  rcases lt_trichotomy (((j+1:ℕ):ℕ∞)) N with h3 | h3 | h3
  · have h4 : (j:ℕ∞) < N := lt_trans (by exact_mod_cast Nat.lt_succ_self j) h3
    rw [spc_lt h3]
    have e1 : pot N α y j = wgt y (row α j).v := ite_eq_left h4
    have e2 : pot N α y (j+1) = wgt y (row α (j+1)).v := ite_eq_left h3
    have h5 := key (thE N α b z (j+1)) (row α (j+1)).u (continuous_thE _ _ _ _ _)
      (thE_mem _ _ _ _ _) fun x => (fill_le hL hz0 (hD (j+1)) (by omega) h3.le x).1
    rw [e1, e2, show wgt y (row α j).v - wgt y (row α (j+1)).v +
      wgt y ((row α j).u + (row α j).v) = wgt y (row α (j+1)).u by linarith]
    exact h5
  · have h4 : (j:ℕ∞) < N := by rw [← h3]; exact_mod_cast Nat.lt_succ_self j
    have e1 : pot N α y j = wgt y (row α j).v := ite_eq_left h4
    have e2 : pot N α y (j+1) = 0 := ite_eq_right (by rw [h3]; exact lt_irrefl _)
    have h5 := key (thE N α b z (j+1)) (row α (j+1)).u (continuous_thE _ _ _ _ _)
      (thE_mem _ _ _ _ _) fun x => (fill_le hL hz0 (hD (j+1)) (by omega) h3.le x).1
    have h6 := key (fun x => thm α z (j+1) (lE α b z (j+1) x)) (row α (j+1)).v
      (continuous_thm _ _ _ _) (fun x => thm_mem _ _ _ _)
      fun x => (fill_le hL hz0 (hD (j+1)) (by omega) h3.le x).2 h3
    have e3 : spc N (fun i => (row α i).u * ∫ x, rhoE N α b z i x)
        (fun i => (row α i).v * ∫ x, tauE N α b z x) j =
        (row α (j+1)).u * (∫ x, (tot α b z (j+1)).fn x * thE N α b z (j+1) x) +
          (row α (j+1)).v * ∫ x, (tot α b z (j+1)).fn x * thm α z (j+1) (lE α b z (j+1) x) := by
      have h7 : N.toNat = j + 1 := by rw [← h3]; rfl
      unfold spc
      rw [ite_eq_left h3.le, ite_eq_left h3]
      unfold tauE
      rw [h7]; rfl
    rw [e3, e1, e2, sub_zero, ← hsum, mul_add]
    exact add_le_add h5 h6
  · rw [spc_gt h3]
    have h4 : ¬ ((j+1:ℕ):ℕ∞) < N := not_lt.2 h3.le
    have h5 : ¬ (j:ℕ∞) < N := by
      intro h6
      have : ((j+1:ℕ):ℕ∞) ≤ N := by
        have := Order.add_one_le_of_lt h6
        exact_mod_cast this
      exact absurd h3 (not_lt.2 this)
    have e1 : pot N α y j = 0 := ite_eq_right h5
    have e2 : pot N α y (j+1) = 0 := ite_eq_right h4
    rw [e1, e2, sub_zero, zero_add]
    exact mul_nonneg hC0 (wgt_nonneg _ _)

theorem spE_nonneg (hL : IsLen α N) (b z : ℝ) (j : ℕ) : 0 ≤ spE N α b z j :=
  spc_nonneg (fun j h1 h2 => mul_nonneg (Nat.cast_nonneg _) ((eqComp hL b z).ρ_nonneg h1 h2))
    (fun j _ h2 => mul_nonneg (Nat.cast_nonneg _) ((eqComp hL b z).τ_nonneg h2)) j

theorem spE_summable (hL : IsLen α N) (b z : ℝ) : Summable (spE N α b z) :=
  (eqComp hL b z).summable_nu hL

/-- The part of ν from the rows beyond t. -/
def tailB (α y : ℝ) (t : ℕ) : ℝ :=
  2 / y * (Real.exp (-(y * (row α t).v / 2)) + ∑' i, Real.exp (-(y/2)) ^ (i + (t+1)))

theorem geom_summable {y : ℝ} (hy : 0 < y) (t : ℕ) :
    Summable fun i : ℕ => Real.exp (-(y/2)) ^ (i + (t+1)) :=
  (summable_nat_add_iff (t+1)).2 (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.2 (by linarith)))

theorem nu_tail (hL : IsLen α N) {y : ℝ} (hy : 0 < y) {b z : ℝ} (hz : z ≤ -y) {D B : ℝ}
    (hD : ∀ j, ‖dev α b z j‖ ≤ D) (hB : bdC α ≤ B) (t : ℕ) :
    ∑ j ∈ Finset.range t, spE N α b z j ≤ nuE N α b z ∧
      nuE N α b z ≤ (∑ j ∈ Finset.range t, spE N α b z j) +
        Real.exp D * B / (1 - Real.exp (-y)) * tailB α y t := by
  have hs := spE_summable hL b z
  have h0 := spE_nonneg hL b z
  have e : (∑ j ∈ Finset.range t, spE N α b z j) + ∑' i, spE N α b z (i + t) = nuE N α b z :=
    hs.sum_add_tsum_nat_add t
  have hB0 : 0 ≤ B := (norm_nonneg _).trans ((tot_norm hL.pos hL.le_half b z 0).trans hB)
  have hk : 0 < 1 - Real.exp (-y) := by
    have : Real.exp (-y) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  set C := Real.exp D * B / (1 - Real.exp (-y)) with hC
  have hC0 : 0 ≤ C := by positivity
  have h1 : 0 ≤ ∑' i, spE N α b z (i + t) := tsum_nonneg fun i => h0 _
  refine ⟨by linarith, ?_⟩
  rw [← e]
  refine add_le_add le_rfl ?_
  refine Real.tsum_le_of_sum_range_le (fun i => h0 _) fun m => ?_
  have h2 : ∀ m : ℕ, ∑ i ∈ Finset.range m, spE N α b z (i + t) ≤ C * (pot N α y t - pot N α y (t+m) +
      ∑ i ∈ Finset.range m, wgt y ((row α (i+t)).u + (row α (i+t)).v)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have h3 := spE_le hL hy hz hD hB (m + t)
      rw [show t + (m+1) = m + t + 1 by ring]
      rw [show t + m = m + t by ring] at ih
      refine (add_le_add ih h3).trans (le_of_eq ?_)
      ring
  refine (h2 m).trans (mul_le_mul_of_nonneg_left ?_ hC0)
  have h4 : pot N α y t ≤ 2 / y * Real.exp (-(y * (row α t).v / 2)) := by
    unfold pot; split_ifs
    · exact wgt_le hy _
    · positivity
  have h5 : ∑ i ∈ Finset.range m, wgt y ((row α (i+t)).u + (row α (i+t)).v) ≤
      2 / y * ∑' i, Real.exp (-(y/2)) ^ (i + (t+1)) := by
    have h6 : ∀ i ∈ Finset.range m, wgt y ((row α (i+t)).u + (row α (i+t)).v) ≤
        2 / y * Real.exp (-(y/2)) ^ (i + (t+1)) := fun i _ => by
      refine (wgt_le hy _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      have h7 : (((i + (t+1) : ℕ)) : ℝ) ≤ ((row α (i+t)).u + (row α (i+t)).v : ℕ) := by
        exact_mod_cast D_ge hL.le_half (i+t)
      nlinarith
    refine (Finset.sum_le_sum h6).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((geom_summable hy t).sum_le_tsum _ fun i _ => by positivity)
      (by positivity)
  unfold tailB
  rw [mul_add]
  linarith [pot_nonneg N α y (t+m)]

theorem tailB_tendsto (hL : IsLen α ⊤) {y : ℝ} (hy : 0 < y) :
    Tendsto (tailB α y) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => Real.exp (-(y * (row α t).v / 2))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    exact ((hL.isInf.tendsto_v hL.pos hL.le_half).const_mul_atTop hy).atTop_div_const two_pos
  have h2 : Tendsto (fun t : ℕ => ∑' i, Real.exp (-(y/2)) ^ (i + (t+1))) atTop (𝓝 0) :=
    (tendsto_sum_nat_add fun k => Real.exp (-(y/2)) ^ k).comp (tendsto_add_atTop_nat 1)
  have h3 := (h1.add h2).const_mul (2/y)
  rw [add_zero, mul_zero] at h3
  exact h3

#print axioms nu_tail
#print axioms tailB_tendsto
end XXZ.AnnalsGibbs.TBA.Plane
end
