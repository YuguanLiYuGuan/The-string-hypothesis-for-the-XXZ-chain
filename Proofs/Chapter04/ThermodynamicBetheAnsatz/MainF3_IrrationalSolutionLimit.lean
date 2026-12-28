import AnnalsGibbs.ClaudeTBAMainF2

/-!
Statement file for the irrational angles (08_easyplane.tex, l. 404-478): the limit of the solutions of (4.22), of the
densities, of P, e, ν, S_YY and of the functions X_{D_j} of (4.28) along a sequence of angles α_n → α, for instance rational
ones, and the passage from the rational angles to all angles for a pressure that is continuous in the angle.  Existence and
uniqueness of the solution at an irrational angle are part of `equilibrium_solution` in `ClaudeTBAMainE2`.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Main
open Plane

theorem conv_BInt {f : ℕ → BInt} {f₀ : BInt} (h : Tendsto f atTop (𝓝 f₀)) {F : ℕ → ℝ → ℝ} (hF : ∀ᶠ n in atTop, F n = (f n).fn) :
    TendstoUniformly F f₀.fn atTop ∧ Tendsto (fun n => ∫ x, |F n x - f₀.fn x|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n => ‖f n - f₀‖) atTop (𝓝 0) := tendsto_iff_norm_sub_tendsto_zero.1 h
  constructor
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hF, h1.eventually (Iio_mem_nhds hε)] with n h2 h3 x
    rw [h2, dist_comm, Real.dist_eq]
    exact ((f n - f₀).abs_le_norm x).trans_lt h3
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
      (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) ?_
    filter_upwards [hF] with n h2
    rw [h2]
    exact (f n - f₀).integral_abs_le

section Limit
variable {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {a b z : ℕ → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n)
  (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a atTop (𝓝 α)) (hb : Tendsto b atTop (𝓝 b₀)) (hz : Tendsto z atTop (𝓝 z₀))
  {l T H : ℕ → ℕ → ℝ → ℝ} (hS : ∀ n, Equil (a n) (b n) (z n) (l n) (T n) (H n)) {l₀ T₀ H₀ : ℕ → ℝ → ℝ}
  (hS₀ : Equil α b₀ z₀ l₀ T₀ H₀)
include h0 h hi ha0 ha2 ha hb hz hS hS₀

/-- **Irrational angles, the solution** (08_easyplane.tex, l. 405-417 and 431-445).  Let α be irrational, 0 < α ≤ 1/2, and let
α_n → α, b_n → b, z_n → z with 0 < α_n ≤ 1/2.  In every fixed row j the integers u_j, v_j and the signs of the algorithm at α_n
are eventually those at α, and A_j, B_j converge.  The solutions of (4.22) converge: l_j, T_j, H_j uniformly on ℝ, and
l_j - l⁰_j, T_j, H_j, ρ_j in L¹. -/
theorem irrational_solution_limit {j : ℕ} (hj : 1 ≤ j) :
    (∀ᶠ n in atTop, Reached (a n) (j+1) ∧ (pair (a n) j).u = (pair α j).u ∧ (pair (a n) j).v = (pair α j).v ∧
      (pair (a n) j).σ = (pair α j).σ) ∧
    Tendsto (fun n => (pair (a n) j).A) atTop (𝓝 (pair α j).A) ∧ Tendsto (fun n => (pair (a n) j).B) atTop (𝓝 (pair α j).B) ∧
    TendstoUniformly (fun n => l n j) (l₀ j) atTop ∧ TendstoUniformly (fun n => T n j) (T₀ j) atTop ∧
    TendstoUniformly (fun n => H n j) (H₀ j) atTop ∧
    Tendsto (fun n => ∫ x, |(l n j x - l0P (a n) (z n) j) - (l₀ j x - l0P α z₀ j)|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |T n j x - T₀ j x|) atTop (𝓝 0) ∧ Tendsto (fun n => ∫ x, |H n j x - H₀ j x|) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, |rhoP (a n) (z n) (l n) (T n) j x - rhoP α z₀ l₀ T₀ j x|) atTop (𝓝 0) := by
  have hN := (len_eq_top_iff h0 h).2 hi
  have hr₀ : ∀ i : ℕ, Reached α i := fun i => (reached_iff h0 h i).2 (by rw [hN]; exact le_top)
  have hI := (inf_of_irrational h0 h hi).isInf
  obtain ⟨i1, i2, -⟩ := irrational_limit h0 h hi ha0 ha2 ha hb hz
  obtain ⟨c1, c2, c3, c4⟩ := i2 j hj
  have s := hI.row_stable h ha ha2 j
  have hr : ∀ᶠ n in atTop, Reached (a n) (j+1) := (i1 (j+1)).mono fun n hn => (reached_iff (ha0 n) (ha2 n) _).2 hn.1.le
  have hr1 : ∀ {n}, Reached (a n) (j+1) → ((j:ℕ) : ℕ∞) ≤ len (a n) := fun {n} hn =>
    (reached_iff (ha0 n) (ha2 n) j).1 fun i h1 h2 => hn i h1 (by omega)
  have q := fun n (hn : Reached (a n) (j+1)) => (hS n).eq_lib (ha0 n) (ha2 n) hj (hr1 hn)
  have q0 := hS₀.eq_lib h0 h hj (by rw [hN]; exact le_top)
  have e := fun n => pair_eq (a n) j hj
  have e0 := pair_eq α j hj
  have hl0 : Tendsto (fun n => l0P (a n) (z n) j) atTop (𝓝 (l0P α z₀ j)) := by
    rw [l0P_eq (isLen_len h0 h) hj (by rw [hN]; exact le_top)]
    refine (((continuous_lP0 α hj).tendsto z₀).comp hz).congr' ?_
    filter_upwards [hr, i1 j] with n h1 h2
    rw [l0P_eq (isLen_len (ha0 n) (ha2 n)) hj (hr1 h1), h2.2.lP0_eq (hI.d_pos h j)]; rfl
  have d1 := conv_BInt c1 (F := fun n x => l n j x - l0P (a n) (z n) j) (hr.mono fun n hn => by
    funext x; rw [(q n hn).1, l0P_eq (isLen_len (ha0 n) (ha2 n)) hj (hr1 hn), lE_apply, add_sub_cancel_left])
  have d2 := conv_BInt c2 (F := fun n => T n j) (hr.mono fun n hn => (q n hn).2.1)
  have d3 := conv_BInt c3 (F := fun n => H n j) (hr.mono fun n hn => (q n hn).2.2)
  have e1 : ∀ x, l₀ j x - l0P α z₀ j = (dev α b₀ z₀ j).fn x := fun x => by
    rw [q0.1, l0P_eq (isLen_len h0 h) hj (by rw [hN]; exact le_top), lE_apply, add_sub_cancel_left]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hr, s.1] with n h1 h2
    rw [(e n).1, (e n).2.2.2.1, (e n).2.2.1, e0.1, e0.2.2.2.1, e0.2.2.1]
    exact ⟨h1, h2⟩
  · simp only [(e _).2.1, e0.2.1]; exact s.2.1
  · simp only [(e _).2.2.2.2, e0.2.2.2.2]; exact s.2.2
  · refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [Metric.tendstoUniformly_iff.1 d1.1 (ε/2) (by positivity),
      (Metric.tendsto_nhds.1 hl0) (ε/2) (by positivity)] with n h1 h2 x
    have h3 := h1 x
    rw [Real.dist_eq, ← e1] at h3
    rw [dist_comm, Real.dist_eq] at h2
    rw [Real.dist_eq]
    calc |l₀ j x - l n j x| = |((l₀ j x - l0P α z₀ j) - (l n j x - l0P (a n) (z n) j)) + (l0P α z₀ j - l0P (a n) (z n) j)| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ < ε := by linarith
  · rw [q0.2.1]; exact d2.1
  · rw [q0.2.2]; exact d3.1
  · simp only [e1]; exact d1.2
  · rw [q0.2.1]; exact d2.2
  · rw [q0.2.2]; exact d3.2
  · refine c4.congr' ?_
    filter_upwards [hr] with n hn
    have h1 : Reached (a n) j := fun i h1 h2 => hn i h1 (by omega)
    rw [rhoP_eq (ha0 n) (ha2 n) (hS n) (listed_reached (ha0 n) (ha2 n) hj h1),
      rhoP_eq h0 h hS₀ (listed_reached h0 h hj (hr₀ j)), hN]
    unfold kind; rw [ite_eq_left h1, ite_eq_left (hr₀ j)]; rfl

/-- **Irrational angles, the functionals** (08_easyplane.tex, l. 447-478).  Along α_n → α irrational, b_n → b, z_n → z the
pressure P = (s_α * h_1)(0) - b e_* and the energy e converge to their values at α, and for z_n ≤ 0 also ν = Σ_j u_j∫ρ_j and
S_YY; no part of these sums is lost in the limit. -/
theorem irrational_pressure_limit :
    Tendsto (fun n => pressP (a n) (b n) (z n) (l n)) atTop (𝓝 (pressP α b₀ z₀ l₀)) ∧
    Tendsto (fun n => enerP (a n) (rhoP (a n) (z n) (l n) (T n))) atTop (𝓝 (enerP α (rhoP α z₀ l₀ T₀))) ∧
    ((∀ n, z n ≤ 0) →
      Tendsto (fun n => numP (a n) (rhoP (a n) (z n) (l n) (T n))) atTop (𝓝 (numP α (rhoP α z₀ l₀ T₀))) ∧
      Tendsto (fun n => entrP (a n) (T n) (rhoP (a n) (z n) (l n) (T n))) atTop (𝓝 (entrP α T₀ (rhoP α z₀ l₀ T₀)))) := by
  have hN := (len_eq_top_iff h0 h).2 hi
  obtain ⟨-, -, i3, i4, i5⟩ := irrational_limit h0 h hi ha0 ha2 ha hb hz
  have q := fun n => equil_functionals (ha0 n) (ha2 n) (hS n)
  obtain ⟨-, q1, q2, q3, -⟩ := equil_functionals h0 h hS₀
  rw [hN] at q1 q2 q3
  refine ⟨?_, ?_, fun hz' => ⟨?_, ?_⟩⟩
  · simp only [pressP_eq (ha0 _) (ha2 _) (hS _), pressP_eq h0 h hS₀]; exact i3
  · simp only [(q _).2.2.1, q2]; exact i4
  · simp only [(q _).2.1, q1]; exact (i5 (Eventually.of_forall hz')).1
  · simp only [(q _).2.2.2.1, q3]; exact (i5 (Eventually.of_forall hz')).2

/-- **Irrational angles, (4.28)** (08_easyplane.tex, l. 464-466).  Along α_n → α irrational, b_n → b, z_n → z the functions
X_{D_j} of a fixed row j converge uniformly on ℝ, and the functions C_{y/π}X_{D_j}, equal to π⁻¹∂_yI_{D_j}(x,y), converge
uniformly for |y| ≤ y₀, for every y₀ < πc_j. -/
theorem irrational_X_limit {j : ℕ} (hj : 1 ≤ j) :
    (∀ (X : ℕ → ℝ → ℝ) (X₀ : ℝ → ℝ), (∀ᶠ n in atTop, IsXP (a n) (H n) j (X n)) → IsXP α H₀ j X₀ →
      TendstoUniformly X X₀ atTop) ∧
    ∀ y₀ : ℝ, 0 ≤ y₀ → y₀ < π * (pair α j).B → TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) => mulP (fun κ => XDP (a n) κ (fun i => trP (H n i) κ) j) p.2 p.1)
      (fun p => mulP (fun κ => XDP α κ (fun i => trP (H₀ i) κ) j) p.2 p.1) atTop {p | |p.2| ≤ y₀} := by
  have hN := (len_eq_top_iff h0 h).2 hi
  have hj0 : (j:ℕ∞) ≤ len α := by rw [hN]; exact le_top
  have hr : ∀ᶠ n in atTop, (j:ℕ∞) ≤ len (a n) :=
    ((irrational_limit h0 h hi ha0 ha2 ha hb hz).1 j).mono fun n hn => hn.1.le
  refine ⟨fun X X₀ hX hX₀ => ?_, fun y₀ h1 h2 => ?_⟩
  · rw [(isXP_lib h0 h hS₀ hj hj0).2 X₀ hX₀]
    refine Metric.tendstoUniformly_iff.2 fun ε hε => ?_
    filter_upwards [hr, hX, Metric.tendstoUniformly_iff.1 (tendsto_fX h0 h hi ha0 ha2 ha hb hz hj).2 ε hε] with n h3 h4 h5 x
    rw [(isXP_lib (ha0 n) (ha2 n) (hS n) hj h3).2 (X n) h4]
    exact h5 x
  · rw [(pair_eq α j hj).2.2.2.2] at h2
    have h3 := (tendsto_continuation h0 h hi ha0 ha2 ha hb hz hj h1 h2).2
    have e1 : (fun κ => XDP α κ (fun i => trP (H₀ i) κ) j) = XS α b₀ z₀ j := funext fun κ => XDP_lib h0 h hS₀ hj hj0 κ
    rw [e1]
    refine h3.congr ?_
    filter_upwards [hr] with n h4 p _
    have e2 : (fun κ => XDP (a n) κ (fun i => trP (H n i) κ) j) = XS (a n) (b n) (z n) j :=
      funext fun κ => XDP_lib (ha0 n) (ha2 n) (hS n) hj h4 κ
    rw [e2]; rfl

end Limit

/-- **From rational to all angles** (08_easyplane.tex, l. 451-452 and 464-466).  Let p(α,b,z) be equal
to P = (s_α * h_1)(0) - b e_* at all rational α in (0,1/2] and continuous in α on (0,1/2].  Then p = P at all α.  For the physical
pressure the equality at rational α is the first formula of (4.27), and the continuity follows from the bound on the change of 𝐇
per bond (l. 451-452); neither is proved here. -/
theorem pressure_all_angles {p : ℝ → ℝ → ℝ → ℝ}
    (hp : ∀ α b z, 0 < α → α ≤ 1/2 → ¬ Irrational α → ∀ l T H, Equil α b z l T H → p α b z = pressP α b z l)
    (hc : ∀ b z, ContinuousOn (fun α => p α b z) (Ioc 0 (1/2))) {α : ℝ} (h0 : 0 < α) (h : α ≤ 1/2) {b z : ℝ}
    {l T H : ℕ → ℝ → ℝ} (hS : Equil α b z l T H) : p α b z = pressP α b z l := by
  rw [pressP_eq h0 h hS]
  refine identify (fun α b z h1 h2 h3 => ?_) hc h0 h b z
  rw [hp α b z h1 h2 h3 _ _ _ (equil_lib h1 h2 b z), pressP_eq h1 h2 (equil_lib h1 h2 b z)]

#print axioms irrational_solution_limit
#print axioms irrational_pressure_limit
#print axioms irrational_X_limit
#print axioms pressure_all_angles
end XXZ.AnnalsGibbs.TBA.Main
end
