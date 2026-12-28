import AnnalsGibbs.ClaudeTBAPlaneTop
import AnnalsGibbs.ClaudeTBAJump
import AnnalsGibbs.ClaudeTBACauchyPl

/-!
The limit of (4.28) at an irrational angle (08_easyplane.tex, the last paragraph of "Irrational angles").

Let α be irrational and (α_n, b_n, z_n) → (α, b, z).  In a fixed row k the hole densities H_j, j ≤ k, converge in L¹ ∩ C_b.
Hence the multipliers R_k^♭, f_{D_k} and X_{D_k} converge at every frequency.  Their products with C_{c_k} are bounded by the
L¹ norms of the holes, so the functions C_{y/π}f_{D_k} and C_{y/π}X_{D_k} converge uniformly for real x and |y| ≤ y₀ < πc_k.
If functions I_n satisfy ∂_y I_n = π C_{y/π}X_{D_k} at (α_n, b_n, z_n) and converge pointwise to I in the strip |y| < πc_k,
then I satisfies this identity at (α, b, z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane
open Smooth

variable {ι : Type*} {l : Filter ι} {α : ℝ}

/-- The transform of f_{D_k} in (4.28) with the holes of the solution at (α, b, z). -/
abbrev fS (α b z : ℝ) (k : ℕ) (κ : ℝ) : ℂ := fD α κ (fun j => ft (hole α b z j).fn κ) k

/-- The transform of X_{D_k} in (4.28) with the holes of the solution at (α, b, z). -/
abbrev XS (α b z : ℝ) (k : ℕ) (κ : ℝ) : ℂ := XD α κ (fun j => ft (hole α b z j).fn κ) k

/-! ### Convergence at a fixed frequency -/

theorem ft_le (f : BInt) (κ : ℝ) : ‖ft f.fn κ‖ ≤ ‖f‖ := (ft_norm f.integrable κ).trans f.integral_abs_le

theorem ft_sub_le (f g : BInt) (κ : ℝ) : ‖ft f.fn κ - ft g.fn κ‖ ≤ ‖f - g‖ := by
  have h : ∀ f : BInt, Integrable fun w : ℝ => Complex.exp (κ * w * Complex.I) * (f.fn w : ℂ) := fun f =>
    (f.integrable.ofReal (𝕜 := ℂ)).bdd_mul (c := 1) (by fun_prop) (Eventually.of_forall fun w => (norm_osc κ w).le)
  have e : ft f.fn κ - ft g.fn κ = ft (f - g).fn κ := by
    unfold ft
    rw [← integral_sub (h f) (h g)]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    change _ * (f.fn w : ℂ) - _ * (g.fn w : ℂ) = _ * ((f.fn w - g.fn w : ℝ) : ℂ)
    push_cast; ring
  rw [e]
  exact ft_le _ κ

theorem Ch_cont (κ : ℝ) : Continuous fun c : ℝ => ((Ch c κ : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (by unfold Ch; fun_prop)

theorem Sh_cont (κ : ℝ) : Continuous fun c : ℝ => ((Sh c κ : ℝ) : ℂ) := by
  refine Complex.continuous_ofReal.comp ?_
  unfold Sh
  by_cases hk : κ = 0
  · simp only [ite_eq_left hk]; exact continuous_id
  · simp only [ite_eq_right hk]; fun_prop

/-- **(4.28) along α_n → α irrational, (b_n, z_n) → (b, z), first line**: in every row j the transform of H_j and the
multipliers R_j^♭, f_{D_j}, X_{D_j} converge at every real κ to those at (α, b, z). -/
theorem tendsto_prefix [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) (κ : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    Tendsto (fun n => ft (hole (a n) (b n) (z n) j).fn κ) l (𝓝 (ft (hole α b₀ z₀ j).fn κ)) ∧
    Tendsto (fun n => Rb (a n) κ (fun i => ft (hole (a n) (b n) (z n) i).fn κ) j) l
      (𝓝 (Rb α κ (fun i => ft (hole α b₀ z₀ i).fn κ) j)) ∧
    Tendsto (fun n => fS (a n) (b n) (z n) j κ) l (𝓝 (fS α b₀ z₀ j κ)) ∧
    Tendsto (fun n => XS (a n) (b n) (z n) j κ) l (𝓝 (XS α b₀ z₀ j κ)) := by
  have hI := (inf_of_irrational h0 h hi).isInf
  have hF : ∀ i, 1 ≤ i → Tendsto (fun n => ft (hole (a n) (b n) (z n) i).fn κ) l (𝓝 (ft (hole α b₀ z₀ i).fn κ)) :=
    fun i h1 => by
      have h3 := (hI.tendsto_all h0 h ha0 ha2 ha hb hz h1).2.2
      rw [tendsto_iff_norm_sub_tendsto_zero] at h3 ⊢
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => ft_sub_le _ _ κ) h3
  have hc : ∀ i, Tendsto (fun n => ((Ch (row (a n) i).c κ : ℝ) : ℂ)) l (𝓝 (Ch (row α i).c κ : ℝ)) := fun i =>
    ((Ch_cont κ).tendsto _).comp (hI.row_stable h ha ha2 i).2.2
  have hd : ∀ i, Tendsto (fun n => ((Ch (row (a n) i).d κ : ℝ) : ℂ)) l (𝓝 (Ch (row α i).d κ : ℝ)) := fun i =>
    ((Ch_cont κ).tendsto _).comp (hI.d_tendsto h ha ha2 i)
  have hσ : ∀ i, Tendsto (fun n => (((row (a n) i).σ : ℝ) : ℂ)) l (𝓝 ((row α i).σ : ℝ)) := fun i =>
    tendsto_const_nhds.congr' ((hI.agree h ha ha2 i).mono fun n h1 => congrArg (fun s : ℝ => (s : ℂ)) h1.σ.symm)
  have hR : Tendsto (fun n => Rb (a n) κ (fun i => ft (hole (a n) (b n) (z n) i).fn κ) j) l
      (𝓝 (Rb α κ (fun i => ft (hole α b₀ z₀ i).fn κ) j)) := by
    unfold Rb
    refine ((((Sh_cont κ).tendsto α).comp ha).div (((Ch_cont κ).tendsto α).comp ha) (Ch_ne α κ)).sub
      (tendsto_finsetSum _ fun i _ => ?_)
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hs]
      refine (((hσ i).mul (hF i hs.1)).div ((hc i).mul (hd i)) (mul_ne_zero (Ch_ne _ _) (Ch_ne _ _))).congr' ?_
      filter_upwards [hI.agree h ha ha2 i] with n h1
      exact (ite_eq_left ⟨hs.1, h1.sw.2 hs.2⟩).symm
    · rw [ite_eq_right hs]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hI.agree h ha ha2 i] with n h1
      exact (ite_eq_right fun h2 => hs ⟨h2.1, h1.sw.1 h2.2⟩).symm
  have hf : Tendsto (fun n => fS (a n) (b n) (z n) j κ) l (𝓝 (fS α b₀ z₀ j κ)) :=
    ((hd j).mul hR).sub (((hσ j).mul (hF j hj)).div (hc j) (Ch_ne _ _))
  exact ⟨hF j hj, hR, hf, hf.add ((hσ j).mul (((Sh_cont κ).tendsto _).comp (hI.d_tendsto h ha ha2 j)))⟩

/-! ### Bounds for the multipliers -/

/-- C_{c_k}|f_{D_k}| ≤ 1 + 2 Σ_{i≤k}|H_i| and C_{c_k}|X_{D_k}| ≤ 2 + 2 Σ_{i≤k}|H_i| at every real κ. -/
theorem fX_bound {k : ℕ} (hA : Adm α k) (h1 : 1 ≤ k) (F : ℕ → ℂ) (κ : ℝ) :
    Ch (row α k).c κ * ‖fD α κ F k‖ ≤ 1 + 2 * ∑ i ∈ Finset.range k, ‖F (i+1)‖ ∧
      Ch (row α k).c κ * ‖XD α κ F k‖ ≤ 2 + 2 * ∑ i ∈ Finset.range k, ‖F (i+1)‖ := by
  have hI := hA.inv k le_rfl
  have hc := hI.c_pos
  have hd := hI.d_nonneg
  have hAk : (row α k).c + (row α k).d = (row α k).A := by unfold Step.d; ring
  have hα := hA.pos
  have hα2 := hA.le_half
  have hA1 : (row α k).A < 1 := by
    have h4 := A_anti hA h1 le_rfl
    have h5 : (row α 1).A = 1 - α := rfl
    linarith
  have pC := Ch_pos (row α k).c κ
  have pD := Ch_pos (row α k).d κ
  have p1 := Ch_pos 1 κ
  have hcd : Ch (row α k).c κ * Ch (row α k).d κ ≤ Ch (row α k).A κ := by
    have := Ch_prod_le hc.le hd κ; rwa [hAk] at this
  have hone : Ch (row α k).A κ ≤ Ch 1 κ :=
    Ch_mono (by rw [abs_of_nonneg (by linarith), abs_one]; exact hA1.le) κ
  have t1 : Ch (row α k).c κ * Ch (row α k).d κ * |Sh α κ / Ch α κ| ≤ 1 := by
    have h3 := Sh_ratio (x := α) (by rw [abs_of_pos hα]; linarith) κ
    have h4 := Ch_pos α κ
    have h5 : |Sh α κ / Ch α κ| ≤ 1 / Ch 1 κ := by
      rw [abs_div, abs_of_pos h4, div_le_div_iff₀ h4 p1]
      rw [le_div_iff₀ p1] at h3
      linarith
    calc _ ≤ Ch 1 κ * (1 / Ch 1 κ) := mul_le_mul (hcd.trans hone) h5 (abs_nonneg _) p1.le
      _ = 1 := mul_one_div_cancel p1.ne'
  have t2 : Ch (row α k).c κ * |Sh (row α k).d κ| ≤ 1 := by
    have h3 := Sh_ratio (x := (row α k).d) (by rw [abs_of_nonneg hd]; linarith) κ
    calc _ ≤ Ch (row α k).c κ * (Ch (row α k).d κ / Ch 1 κ) := mul_le_mul_of_nonneg_left h3 pC.le
      _ = Ch (row α k).c κ * Ch (row α k).d κ / Ch 1 κ := by ring
      _ ≤ 1 := by rw [div_le_one p1]; exact hcd.trans hone
  have t3 : ∀ i ∈ Finset.range k, (Ch (row α k).c κ * Ch (row α k).d κ * if 1 ≤ i ∧ (row α i).sw then
      ‖F i‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0) ≤ if i = 0 then 0 else 2 * ‖F i‖ := by
    intro i hi
    by_cases hs : 1 ≤ i ∧ (row α i).sw
    · rw [ite_eq_left hs, ite_eq_right (by omega)]
      have h3 := A_lt_of_sw hA (Finset.mem_range.1 hi) le_rfl hs.2
      have h5 : Ch (row α i).A κ ≤ 2 * (Ch (row α i).c κ * Ch (row α i).d κ) := by
        have := Ch_prod_ge (row α i).c (row α i).d κ
        rwa [show (row α i).c + (row α i).d = (row α i).A by unfold Step.d; ring] at this
      have h6 : Ch (row α k).A κ ≤ Ch (row α i).A κ := Ch_mono (by
        rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; exact h3.le) κ
      have p3 := mul_pos (Ch_pos (row α i).c κ) (Ch_pos (row α i).d κ)
      calc _ ≤ 2 * (Ch (row α i).c κ * Ch (row α i).d κ) * (‖F i‖ / (Ch (row α i).c κ * Ch (row α i).d κ)) :=
            mul_le_mul_of_nonneg_right (hcd.trans (h6.trans h5)) (by positivity)
        _ = 2 * ‖F i‖ := by rw [mul_assoc, mul_div_cancel₀ _ p3.ne']
    · rw [ite_eq_right hs, mul_zero]
      split_ifs
      · exact le_rfl
      · positivity
  have hσ : ∀ i, ‖((row α i).σ : ℂ)‖ = 1 := fun i => by
    rcases sg_cases α i with h | h <;> rw [h] <;> simp
  have nC : ∀ x : ℝ, ‖((Ch x κ : ℝ) : ℂ)‖ = Ch x κ := fun x => by
    rw [Complex.norm_real, Real.norm_of_nonneg (Ch_pos x κ).le]
  have r1 : ‖Rb α κ F k‖ ≤ |Sh α κ / Ch α κ| + ∑ i ∈ Finset.range k,
      if 1 ≤ i ∧ (row α i).sw then ‖F i‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0 := by
    unfold Rb
    refine (norm_sub_le _ _).trans (add_le_add ?_ ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)))
    · rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_eq_abs]
    · split_ifs with hs
      · rw [norm_div, norm_mul, norm_mul, hσ, one_mul, nC, nC]
      · rw [norm_zero]
  have r2 : ‖fD α κ F k‖ ≤ Ch (row α k).d κ * ‖Rb α κ F k‖ + ‖F k‖ / Ch (row α k).c κ := by
    unfold fD
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, nC]
    · rw [norm_div, norm_mul, hσ, one_mul, nC]
  have e1 : ∑ i ∈ Finset.range k, (if i = 0 then 0 else 2 * ‖F i‖) + 2 * ‖F k‖ = 2 * ∑ i ∈ Finset.range k, ‖F (i+1)‖ := by
    have h3 := Finset.sum_range_succ (fun i => if i = 0 then 0 else 2 * ‖F i‖) k
    have h4 := Finset.sum_range_succ' (fun i => if i = 0 then 0 else 2 * ‖F i‖) k
    rw [ite_eq_right (by omega : ¬ k = 0)] at h3
    rw [ite_eq_left rfl, add_zero] at h4
    rw [← h3, h4, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => ite_eq_right (Nat.succ_ne_zero i)
  have r3 : Ch (row α k).c κ * ‖fD α κ F k‖ ≤ 1 + 2 * ∑ i ∈ Finset.range k, ‖F (i+1)‖ := by
    calc _ ≤ Ch (row α k).c κ * (Ch (row α k).d κ * ‖Rb α κ F k‖ + ‖F k‖ / Ch (row α k).c κ) :=
          mul_le_mul_of_nonneg_left r2 pC.le
      _ = Ch (row α k).c κ * Ch (row α k).d κ * ‖Rb α κ F k‖ + ‖F k‖ := by
          rw [mul_add, mul_assoc, mul_div_cancel₀ _ pC.ne']
      _ ≤ Ch (row α k).c κ * Ch (row α k).d κ * (|Sh α κ / Ch α κ| + ∑ i ∈ Finset.range k,
            if 1 ≤ i ∧ (row α i).sw then ‖F i‖ / (Ch (row α i).c κ * Ch (row α i).d κ) else 0) + ‖F k‖ :=
          add_le_add (mul_le_mul_of_nonneg_left r1 (mul_pos pC pD).le) le_rfl
      _ ≤ (1 + ∑ i ∈ Finset.range k, if i = 0 then 0 else 2 * ‖F i‖) + ‖F k‖ := by
          rw [mul_add, Finset.mul_sum]
          exact add_le_add (add_le_add t1 (Finset.sum_le_sum t3)) le_rfl
      _ ≤ _ := by rw [← e1]; linarith [norm_nonneg (F k)]
  refine ⟨r3, ?_⟩
  have r4 : ‖XD α κ F k‖ ≤ ‖fD α κ F k‖ + |Sh (row α k).d κ| := by
    unfold XD
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_mul, hσ, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have r5 := mul_le_mul_of_nonneg_left r4 pC.le
  rw [mul_add] at r5
  linarith

theorem sech_anti {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) (κ : ℝ) : sech y κ ≤ sech x κ := by
  refine inv_anti₀ (Real.cosh_pos _) ?_
  rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hx, abs_of_nonneg (hx.trans h)]
  exact mul_le_mul_of_nonneg_right h (abs_nonneg _)

theorem hole_ci (α b z : ℝ) (j : ℕ) : CI (hole α b z j).fn :=
  ⟨(hole α b z j).fn.continuous, (hole α b z j).integrable, ‖(hole α b z j).fn‖, fun x => (hole α b z j).fn.norm_coe_le_norm x⟩

/-- The multipliers are the transforms of the functions f_{D_k}, X_{D_k}, which are continuous, bounded and integrable. -/
theorem fX_ft (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) :
    (CI (fDf α (fun j => (hole α b z j).fn) k) ∧ ft (fDf α (fun j => (hole α b z j).fn) k) = fS α b z k) ∧
      CI (XDf α (fun j => (hole α b z j).fn) k) ∧ ft (XDf α (fun j => (hole α b z j).fn) k) = XS α b z k := by
  have hL := isLen_len h0 h
  have hX := fun κ => ft_XDf hL hk hk2 (H := fun j => (hole α b z j).fn) (fun j _ _ => hole_ci α b z j) κ
  have hA := hL.adm hk hk2
  have hd : |(row α k).d| < 1 := by
    have hI := hA.inv k le_rfl
    have h4 := A_anti hA hk le_rfl
    have h5 : (row α 1).A = 1 - α := rfl
    have h6 : (row α k).d = (row α k).A - (row α k).c := rfl
    have h7 := hI.d_nonneg
    have h8 := hI.c_pos
    rw [abs_lt]; constructor <;> linarith
  have e : fDf α (fun j => (hole α b z j).fn) k =
      fun x => XDf α (fun j => (hole α b z j).fn) k x + (-(row α k).σ) * KK (row α k).d x := by
    funext x; unfold XDf; ring
  have c := (hX 0).1
  refine ⟨⟨by rw [e]; exact c.add ((ci_KK hd.le).smul _), funext fun κ => ?_⟩, c, funext fun κ => (hX κ).2⟩
  rw [e, ft_add c.int ((ci_KK hd.le).smul _).int, ft_smul, ft_KK hd, (hX κ).2]
  unfold fS XD
  push_cast; ring

/-! ### Uniform convergence in the strip -/

/-- For y₀ < πc_k the products of the transforms with cosh(y₀κ) are bounded along the approximation by M/cosh(δκ), δ > 0. -/
theorem prefix_decay [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {k : ℕ} (hk : 1 ≤ k) {y₀ : ℝ} (hy0 : 0 ≤ y₀)
    (hy : y₀ < π * (row α k).c) :
    ∃ δ M : ℝ, 0 < δ ∧ ∀ᶠ n in l, (k:ℕ∞) ≤ len (a n) ∧ ∀ κ,
      Real.cosh (y₀ * κ) * ‖fS (a n) (b n) (z n) k κ‖ ≤ M * sech δ κ ∧
      Real.cosh (y₀ * κ) * ‖XS (a n) (b n) (z n) k κ‖ ≤ M * sech δ κ := by
  have hπ := Real.pi_pos
  have hL := inf_of_irrational h0 h hi
  have hI := hL.isInf
  have hN := fun n => isLen_len (ha0 n) (ha2 n)
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = (π * (row α k).c - y₀) / 2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = 2 + 2 * ∑ i ∈ Finset.range k, (‖hole α b₀ z₀ (i+1)‖ + 1) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨δ, M, hδ0, ?_⟩
  have e1 : ∀ᶠ n in l, y₀ + δ < π * (row (a n) k).c :=
    ((hI.row_stable h ha ha2 k).2.2.const_mul π).eventually (lt_mem_nhds (by rw [hδ]; linarith))
  have e2 : ∀ᶠ n in l, ∀ i ∈ Finset.range k, ‖hole (a n) (b n) (z n) (i+1)‖ ≤ ‖hole α b₀ z₀ (i+1)‖ + 1 :=
    (Filter.eventually_all_finset _).2 fun i _ =>
      (hI.tendsto_all h0 h ha0 ha2 ha hb hz (by omega : 1 ≤ i+1)).2.2.norm.eventually (Iic_mem_nhds (lt_add_one _))
  filter_upwards [e1, e2, hL.same ha hN k] with n h1 h2 h3
  refine ⟨h3.1.le, fun κ => ?_⟩
  have hb1 := fX_bound ((hN n).adm hk h3.1.le) hk (fun j => ft (hole (a n) (b n) (z n) j).fn κ) κ
  have hs : ∑ i ∈ Finset.range k, ‖ft (hole (a n) (b n) (z n) (i+1)).fn κ‖ ≤ ∑ i ∈ Finset.range k, (‖hole α b₀ z₀ (i+1)‖ + 1) :=
    Finset.sum_le_sum fun i hi' => (ft_le _ κ).trans (h2 i hi')
  have pC := Ch_pos (row (a n) k).c κ
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hr : Real.cosh (y₀ * κ) / Ch (row (a n) k).c κ ≤ sech δ κ := by
    have h4 := Ch_ratio (x := y₀/π) (y := (row (a n) k).c) (by positivity) (by
      rw [div_le_iff₀ hπ]; linarith) κ
    have h5 : Ch (y₀/π) κ = Real.cosh (y₀ * κ) := by unfold Ch; rw [mul_div_cancel₀ _ hπ.ne']
    have h6 : π * ((row (a n) k).c - y₀/π) = π * (row (a n) k).c - y₀ := by field_simp
    rw [h5, h6] at h4
    exact h4.trans (sech_anti hδ0.le (by linarith) κ)
  have key : ∀ w : ℂ, Ch (row (a n) k).c κ * ‖w‖ ≤ M → Real.cosh (y₀ * κ) * ‖w‖ ≤ M * sech δ κ := by
    intro w hw
    calc Real.cosh (y₀ * κ) * ‖w‖ = Real.cosh (y₀ * κ) / Ch (row (a n) k).c κ * (Ch (row (a n) k).c κ * ‖w‖) := by
          field_simp
      _ ≤ sech δ κ * M := mul_le_mul hr hw (mul_nonneg pC.le (norm_nonneg _)) (sech_pos _ _).le
      _ = _ := mul_comm _ _
  exact ⟨key _ (hb1.1.trans (by rw [hM]; linarith)), key _ (hb1.2.trans (by rw [hM]; linarith))⟩

/-- Dominated convergence for the functions with the transforms cosh(yκ)Φ_n(κ), |y| ≤ y₀. -/
theorem tendsto_mulC [l.NeBot] [l.IsCountablyGenerated] {Φ : ι → ℝ → ℂ} {Ψ : ℝ → ℂ} {y₀ δ M : ℝ} (hδ : 0 < δ)
    (hm : ∀ᶠ n in l, Continuous (Φ n)) (hm' : Continuous Ψ)
    (hB : ∀ᶠ n in l, ∀ κ, Real.cosh (y₀ * κ) * ‖Φ n κ‖ ≤ M * sech δ κ)
    (hT : ∀ κ, Tendsto (fun n => Φ n κ) l (𝓝 (Ψ κ))) :
    Tendsto (fun n => ∫ κ, Real.cosh (y₀ * κ) * ‖Φ n κ - Ψ κ‖) l (𝓝 0) ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) => mulC (Φ n) p.2 p.1) (fun p => mulC Ψ p.2 p.1) l {p | |p.2| ≤ y₀} := by
  have hi := (Smooth.integrable_sech hδ).const_mul M
  have cc : Continuous fun κ : ℝ => Real.cosh (y₀ * κ) := by fun_prop
  have hB' : ∀ κ, Real.cosh (y₀ * κ) * ‖Ψ κ‖ ≤ M * sech δ κ := fun κ =>
    le_of_tendsto ((hT κ).norm.const_mul _) (hB.mono fun n h => h κ)
  have hD : ∀ {Θ : ℝ → ℂ}, Continuous Θ → (∀ κ, Real.cosh (y₀ * κ) * ‖Θ κ‖ ≤ M * sech δ κ) → Decay y₀ Θ :=
    fun hc hb => ⟨hc.aestronglyMeasurable, hi.mono' (cc.mul hc.norm).aestronglyMeasurable (Eventually.of_forall fun κ => by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))]; exact hb κ)⟩
  have h1 : Tendsto (fun n => ∫ κ, Real.cosh (y₀ * κ) * ‖Φ n κ - Ψ κ‖) l (𝓝 0) := by
    have h2 := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := l)
      (F := fun n κ => Real.cosh (y₀ * κ) * ‖Φ n κ - Ψ κ‖) (f := fun _ => 0) (fun κ => 2 * (M * sech δ κ))
      (hm.mono fun n h => (cc.mul (h.sub hm').norm).aestronglyMeasurable)
      (hB.mono fun n h => Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))]
        have h3 := mul_le_mul_of_nonneg_left (norm_sub_le (Φ n κ) (Ψ κ)) (Real.cosh_pos (y₀ * κ)).le
        linarith [h κ, hB' κ])
      (hi.const_mul 2) (Eventually.of_forall fun κ => by
        have h3 := (tendsto_iff_norm_sub_tendsto_zero.1 (hT κ)).const_mul (Real.cosh (y₀ * κ))
        rwa [mul_zero] at h3)
    rwa [integral_zero] at h2
  refine ⟨h1, Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_⟩
  have h2π : (0:ℝ) < 2 * π := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds (mul_pos h2π hε)), hm, hB] with n h2 h3 h4 p hp
  have hp' : |p.2| ≤ y₀ := hp
  have dΦ := hD h3 h4
  have dΨ := hD hm' hB'
  have cw : Continuous fun κ : ℝ => Complex.exp (-(κ * p.1 * Complex.I)) := by fun_prop
  have cp : Continuous fun κ : ℝ => ((Real.cosh (p.2 * κ) : ℝ) : ℂ) := by fun_prop
  have hle : ∀ κ, Real.cosh (p.2 * κ) ≤ Real.cosh (y₀ * κ) := fun κ => by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hp'.trans (le_abs_self _)) (abs_nonneg _)
  have hn : ∀ (Θ : ℝ → ℂ) (κ : ℝ), ‖((Real.cosh (p.2 * κ) : ℝ) : ℂ) * Θ κ * Complex.exp (-(κ * p.1 * Complex.I))‖ ≤
      Real.cosh (y₀ * κ) * ‖Θ κ‖ := fun Θ κ => by
    rw [norm_mul, norm_mul, norm_wave, Complex.ofReal_im, mul_zero, Real.exp_zero, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.cosh_pos _).le]
    exact mul_le_mul_of_nonneg_right (hle κ) (norm_nonneg _)
  have hi' : ∀ {Θ : ℝ → ℂ}, Continuous Θ → Decay y₀ Θ →
      Integrable fun κ : ℝ => ((Real.cosh (p.2 * κ) : ℝ) : ℂ) * Θ κ * Complex.exp (-(κ * p.1 * Complex.I)) :=
    fun hc hd => hd.2.mono' ((cp.mul hc).mul cw).aestronglyMeasurable (Eventually.of_forall fun κ => hn _ κ)
  have e : mulC Ψ p.2 p.1 - mulC (Φ n) p.2 p.1 = ((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ κ : ℝ, ((Real.cosh (p.2 * κ) : ℝ) : ℂ) * (Ψ κ - Φ n κ) * Complex.exp (-(κ * p.1 * Complex.I)) := by
    unfold mulC
    rw [← mul_sub, ← integral_sub (hi' hm' dΨ) (hi' h3 dΦ)]
    refine congrArg _ (integral_congr_ae (Eventually.of_forall fun κ => ?_))
    change _ * Ψ κ * _ - _ * Φ n κ * _ = _
    ring
  have hint : Integrable fun κ => Real.cosh (y₀ * κ) * ‖Φ n κ - Ψ κ‖ := by
    refine (dΦ.2.add dΨ.2).mono' (cc.mul (h3.sub hm').norm).aestronglyMeasurable (Eventually.of_forall fun κ => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.cosh_pos _).le (norm_nonneg _))]
    have h5 := mul_le_mul_of_nonneg_left (norm_sub_le (Φ n κ) (Ψ κ)) (Real.cosh_pos (y₀ * κ)).le
    rw [mul_add] at h5
    exact h5
  rw [dist_eq_norm, e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h2π.le, inv_mul_lt_iff₀ h2π]
  refine lt_of_le_of_lt (norm_integral_le_of_norm_le hint (Eventually.of_forall fun κ => ?_)) h2
  rw [← norm_neg (Φ n κ - Ψ κ), neg_sub]
  exact hn (fun κ => Ψ κ - Φ n κ) κ

/-- **(4.28) along α_n → α irrational, (b_n, z_n) → (b, z), in the strip**: C_{y/π}f_{D_k}(x) and C_{y/π}X_{D_k}(x) converge
uniformly for real x and |y| ≤ y₀, for every y₀ < πc_k. -/
theorem tendsto_continuation [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {k : ℕ} (hk : 1 ≤ k) {y₀ : ℝ} (hy0 : 0 ≤ y₀)
    (hy : y₀ < π * (row α k).c) :
    TendstoUniformlyOn (fun n (p : ℝ × ℝ) => mulC (fS (a n) (b n) (z n) k) p.2 p.1)
        (fun p => mulC (fS α b₀ z₀ k) p.2 p.1) l {p | |p.2| ≤ y₀} ∧
      TendstoUniformlyOn (fun n (p : ℝ × ℝ) => mulC (XS (a n) (b n) (z n) k) p.2 p.1)
        (fun p => mulC (XS α b₀ z₀ k) p.2 p.1) l {p | |p.2| ≤ y₀} := by
  obtain ⟨δ, M, hδ, hB⟩ := prefix_decay h0 h hi ha0 ha2 ha hb hz hk hy0 hy
  have hlen : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top
  have hT := fun κ => tendsto_prefix h0 h hi ha0 ha2 ha hb hz κ hk
  have c₀ := fX_ft h0 h b₀ z₀ hk hlen
  have hc : ∀ᶠ n in l, Continuous (fS (a n) (b n) (z n) k) ∧ Continuous (XS (a n) (b n) (z n) k) := hB.mono fun n h1 => by
    have c := fX_ft (ha0 n) (ha2 n) (b n) (z n) hk h1.1
    exact ⟨c.1.2 ▸ ft_cont c.1.1.int, c.2.2 ▸ ft_cont c.2.1.int⟩
  exact ⟨(tendsto_mulC hδ (hc.mono fun n h1 => h1.1) (c₀.1.2 ▸ ft_cont c₀.1.1.int) (hB.mono fun n h1 κ => (h1.2 κ).1)
      fun κ => (hT κ).2.2.1).2,
    (tendsto_mulC hδ (hc.mono fun n h1 => h1.2) (c₀.2.2 ▸ ft_cont c₀.2.1.int) (hB.mono fun n h1 κ => (h1.2 κ).2)
      fun κ => (hT κ).2.2.2).2⟩

/-- The functions f_{D_k}, X_{D_k} are the values of the continuations at y = 0. -/
theorem fX_axis (h0 : 0 < α) (h : α ≤ 1/2) (b z : ℝ) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) (x : ℝ) :
    mulC (fS α b z k) 0 x = fDf α (fun j => (hole α b z j).fn) k x ∧
      mulC (XS α b z k) 0 x = XDf α (fun j => (hole α b z j).fn) k x := by
  have hA := (isLen_len h0 h).adm hk hk2
  have hc := (hA.inv k le_rfl).c_pos
  have c := fX_ft h0 h b z hk hk2
  have e0 : ∀ Φ : ℝ → ℂ, mulC Φ 0 x = fext Φ x := fun Φ => by
    unfold mulC fext
    simp only [zero_mul, Real.cosh_zero, Complex.ofReal_one, one_mul]
  have hint : ∀ {Φ : ℝ → ℂ} {M : ℝ}, Continuous Φ → (∀ κ, Ch (row α k).c κ * ‖Φ κ‖ ≤ M) → Integrable Φ := by
    intro Φ M hΦ hb
    refine ((Smooth.integrable_sech (mul_pos Real.pi_pos hc)).const_mul M).mono' hΦ.aestronglyMeasurable
      (Eventually.of_forall fun κ => ?_)
    have pC := Ch_pos (row α k).c κ
    have e : sech (π * (row α k).c) κ = (Ch (row α k).c κ)⁻¹ := rfl
    rw [e, ← div_eq_mul_inv, le_div_iff₀ pC, mul_comm]
    exact hb κ
  have hs : ∀ κ, 2 * ∑ i ∈ Finset.range k, ‖ft (hole α b z (i+1)).fn κ‖ ≤ 2 * ∑ i ∈ Finset.range k, ‖hole α b z (i+1)‖ :=
    fun κ => mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ft_le _ κ) zero_le_two
  have hb := fun κ => fX_bound hA hk (fun j => ft (hole α b z j).fn κ) κ
  have i1 : Integrable (fS α b z k) := hint (c.1.2 ▸ ft_cont c.1.1.int) fun κ => (hb κ).1.trans (add_le_add le_rfl (hs κ))
  have i2 : Integrable (XS α b z k) := hint (c.2.2 ▸ ft_cont c.2.1.int) fun κ => (hb κ).2.trans (add_le_add le_rfl (hs κ))
  refine ⟨?_, ?_⟩
  · rw [e0, ← c.1.2]; exact fext_ft c.1.1 (by rw [c.1.2]; exact i1) x
  · rw [e0, ← c.2.2]; exact fext_ft c.2.1 (by rw [c.2.2]; exact i2) x

/-- **(4.28) along α_n → α irrational, (b_n, z_n) → (b, z), on the real line**: the functions f_{D_k} and X_{D_k} of a fixed
row converge uniformly. -/
theorem tendsto_fX [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {k : ℕ} (hk : 1 ≤ k) :
    TendstoUniformly (fun n => fDf (a n) (fun j => (hole (a n) (b n) (z n) j).fn) k)
        (fDf α (fun j => (hole α b₀ z₀ j).fn) k) l ∧
      TendstoUniformly (fun n => XDf (a n) (fun j => (hole (a n) (b n) (z n) j).fn) k)
        (XDf α (fun j => (hole α b₀ z₀ j).fn) k) l := by
  have hL := inf_of_irrational h0 h hi
  have hlen : (k:ℕ∞) ≤ len α := by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top
  have hc := mul_pos Real.pi_pos (hL.c_pos hk le_top)
  obtain ⟨u1, u2⟩ := tendsto_continuation h0 h hi ha0 ha2 ha hb hz hk le_rfl hc
  have hs := hL.same ha (fun n => isLen_len (ha0 n) (ha2 n)) k
  have h00 : ∀ x : ℝ, (x, (0:ℝ)) ∈ {p : ℝ × ℝ | |p.2| ≤ 0} := fun x => by simp
  rw [Metric.tendstoUniformlyOn_iff] at u1 u2
  constructor
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [u1 ε hε, hs] with n h1 h2 x
    have h3 := h1 (x, 0) (h00 x)
    rw [(fX_axis h0 h b₀ z₀ hk hlen x).1, (fX_axis (ha0 n) (ha2 n) (b n) (z n) hk h2.1.le x).1, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real] at h3
    exact h3
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [u2 ε hε, hs] with n h1 h2 x
    have h3 := h1 (x, 0) (h00 x)
    rw [(fX_axis h0 h b₀ z₀ hk hlen x).2, (fX_axis (ha0 n) (ha2 n) (b n) (z n) hk h2.1.le x).2, Complex.dist_eq,
      ← Complex.ofReal_sub, Complex.norm_real] at h3
    exact h3

/-! ### Passage to the limit in the second identity -/

/-- **The second identity of (4.28) passes to the limit**: if ∂_y I_n(x,y) = π C_{y/π}X_{D_k}(x) for |y| < πc_k at the parameters
(α_n, b_n, z_n) → (α, b, z), α irrational, and I_n → I pointwise for |y| < πc_k(α), then ∂_y I(x,y) = π C_{y/π}X_{D_k}(x)
at (α, b, z). -/
theorem planeX_limit [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
    {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {k : ℕ} (hk : 1 ≤ k) {I : ι → ℝ → ℝ → ℝ} {I₀ : ℝ → ℝ → ℝ}
    (hI : ∀ᶠ n in l, ∀ x y : ℝ, |y| < π * (row (a n) k).c →
      HasDerivAt (I n x) (π * (mulC (XS (a n) (b n) (z n) k) y x).re) y)
    (hT : ∀ x y : ℝ, |y| < π * (row α k).c → Tendsto (fun n => I n x y) l (𝓝 (I₀ x y)))
    (x : ℝ) {y : ℝ} (hy : |y| < π * (row α k).c) : HasDerivAt (I₀ x) (π * (mulC (XS α b₀ z₀ k) y x).re) y := by
  obtain ⟨y₀, h1, h2⟩ := exists_between hy
  have hy0 : 0 ≤ y₀ := (abs_nonneg y).trans h1.le
  have hU := (tendsto_continuation h0 h hi ha0 ha2 ha hb hz hk hy0 h2).2
  have hc := (((inf_of_irrational h0 h hi).isInf.row_stable h ha ha2 k).2.2.const_mul π).eventually (lt_mem_nhds h2)
  have hs : ∀ {v : ℝ}, v ∈ Ioo (-y₀) y₀ → |v| < y₀ := fun hv => abs_lt.2 hv
  refine hasDerivAt_of_tendstoUniformlyOn (l := l) (s := Ioo (-y₀) y₀) (f := fun n => I n x)
    (f' := fun n y => π * (mulC (XS (a n) (b n) (z n) k) y x).re) (g := I₀ x)
    (g' := fun y => π * (mulC (XS α b₀ z₀ k) y x).re) isOpen_Ioo ?_ ?_ (fun v hv => hT x v ((hs hv).trans h2)) (abs_lt.1 h1)
  · have hπ := Real.pi_pos
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 hU (ε/π) (by positivity)] with n h3 v hv
    have h4 := h3 (x, v) (hs hv).le
    rw [dist_eq_norm] at h4
    have h5 := (Complex.abs_re_le_norm _).trans_lt h4
    rw [Complex.sub_re] at h5
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hπ, mul_comm, ← lt_div_iff₀ hπ]
    exact h5
  · filter_upwards [hI, hc] with n h3 h4 v hv
    exact h3 x v ((hs hv).trans h4)

/-- Every irrational angle in (0, 1/2) is the limit of rational angles in (0, 1/2). -/
theorem rational_seq (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n ∧ a n ≤ 1/2 ∧ ¬ Irrational (a n)) ∧ Tendsto a atTop (𝓝 α) := by
  have h1 : α < 1/2 := lt_of_le_of_ne h fun e => by
    refine hi ⟨1/2, ?_⟩
    rw [e]; push_cast; rfl
  have hd : Dense {x : ℝ | ¬ Irrational x} := by
    refine Rat.denseRange_cast.mono ?_
    rintro x ⟨q, rfl⟩
    exact Rat.not_irrational q
  have h2 : α ∈ closure (Ioo 0 (1/2) ∩ {x : ℝ | ¬ Irrational x}) := hd.open_subset_closure_inter isOpen_Ioo ⟨h0, h1⟩
  obtain ⟨a, h3, h4⟩ := mem_closure_iff_seq_limit.1 h2
  exact ⟨a, fun n => ⟨(h3 n).1.1, (h3 n).1.2.le, (h3 n).2⟩, h4⟩

/-- **How (4.28) extends from rational to irrational angles.**  Let g and I be functions of the angle, at fixed b, z and for a
fixed row k.  If at the rational angles with at least k rows g = f_{D_k} and ∂_y I = π C_{y/π}X_{D_k} for |y| < πc_k, and if g and
I are continuous in the angle at the irrational α, for real x and |y| < πc_k, then both identities hold at α. -/
theorem identify_planeX (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (b z : ℝ) {k : ℕ} (hk : 1 ≤ k)
    {g : ℝ → ℝ → ℝ} {I : ℝ → ℝ → ℝ → ℝ}
    (hg : ∀ a, 0 < a → a ≤ 1/2 → ¬ Irrational a → (k:ℕ∞) ≤ len a → ∀ x, g a x = fDf a (fun j => (hole a b z j).fn) k x)
    (hI : ∀ a, 0 < a → a ≤ 1/2 → ¬ Irrational a → (k:ℕ∞) ≤ len a → ∀ x y : ℝ, |y| < π * (row a k).c →
      HasDerivAt (I a x) (π * (mulC (XS a b z k) y x).re) y)
    (cg : ∀ x, ContinuousWithinAt (fun a => g a x) (Ioc 0 (1/2)) α)
    (cI : ∀ x y : ℝ, |y| < π * (row α k).c → ContinuousWithinAt (fun a => I a x y) (Ioc 0 (1/2)) α) :
    (∀ x, g α x = fDf α (fun j => (hole α b z j).fn) k x) ∧
      ∀ x y : ℝ, |y| < π * (row α k).c → HasDerivAt (I α x) (π * (mulC (XS α b z k) y x).re) y := by
  obtain ⟨a, h1, ha⟩ := rational_seq h0 h hi
  have hs := (inf_of_irrational h0 h hi).same ha (fun n => isLen_len (h1 n).1 (h1 n).2.1) k
  have hw : Tendsto a atTop (𝓝[Ioc 0 (1/2)] α) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, Eventually.of_forall fun n => ⟨(h1 n).1, (h1 n).2.1⟩⟩
  constructor
  · intro x
    have h2 := (tendsto_fX h0 h hi (fun n => (h1 n).1) (fun n => (h1 n).2.1) ha (tendsto_const_nhds (x := b))
      (tendsto_const_nhds (x := z)) hk).1.tendsto_at x
    refine tendsto_nhds_unique ((cg x).tendsto.comp hw) (h2.congr' ?_)
    filter_upwards [hs] with n h3
    exact (hg (a n) (h1 n).1 (h1 n).2.1 (h1 n).2.2 h3.1.le x).symm
  · intro x y hy
    refine planeX_limit h0 h hi (fun n => (h1 n).1) (fun n => (h1 n).2.1) ha (tendsto_const_nhds (x := b))
      (tendsto_const_nhds (x := z)) hk (I := fun n => I (a n)) ?_ (fun x y hy => (cI x y hy).tendsto.comp hw) x hy
    filter_upwards [hs] with n h3
    exact hI (a n) (h1 n).1 (h1 n).2.1 (h1 n).2.2 h3.1.le

#print axioms tendsto_prefix
#print axioms fX_bound
#print axioms tendsto_continuation
#print axioms tendsto_fX
#print axioms planeX_limit
#print axioms identify_planeX
end XXZ.AnnalsGibbs.TBA.Plane
end
