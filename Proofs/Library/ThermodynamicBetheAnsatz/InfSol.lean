import AnnalsGibbs.ClaudeTBARow

/-!
Existence for infinite tables.  Two approximate solutions in the rows 1, …, t with small errors
are close to each other on a fixed row, if t is large.  Hence the truncated solutions converge
uniformly on ℝ in each row, and the limit solves all equations.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ}

/-! ### The operator 𝒦 on bounded functions -/

theorem dM_norm (c d : ℝ) : ‖cvB (dM c d)‖ ≤ 1/2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun f => ?_
  have e : cvB (dM c d) f = cvB (sM (min c d)) (cvB (kM |c - d| (max c d)) f) :=
    congrArg (fun A : (ℝ →ᵇ ℝ) →L[ℝ] (ℝ →ᵇ ℝ) => A f) (cvB_conv _ _)
  rw [e]
  refine (sP_mass_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact ((cvB _).le_opNorm f).trans (mul_le_of_le_one_left (norm_nonneg _)
    ((cvB_norm _).trans (kM_mass _ _)))

theorem KB_norm {N : ℕ∞} {B : ℕ → ℝ →ᵇ ℝ} {j : ℕ} {a : ℝ} (h0 : ‖B (j-1)‖ ≤ a) (h1 : ‖B j‖ ≤ a)
    (h2 : ‖B (j+1)‖ ≤ a) : ‖KB α N B j‖ ≤ 3/2 * a := by
  have ha : 0 ≤ a := (norm_nonneg _).trans h1
  have hs : ∀ (c : ℝ) (f : ℝ →ᵇ ℝ), ‖f‖ ≤ a → ‖cvB (sM c) f‖ ≤ 1/2 * a := fun c f hf =>
    (sP_mass_le c f).trans (by linarith)
  have hσ : |(row α j).σ * (row α (j-1)).σ| = 1 := by
    rcases sg_cases α j with h | h <;> rcases sg_cases α (j-1) with h' | h' <;> rw [h, h'] <;> simp
  unfold KB
  have e1 : ‖(if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) • cvB (sM (row α j).c) (B (j-1))
      else 0 : ℝ →ᵇ ℝ)‖ ≤ 1/2 * a := by
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, hσ, one_mul]; exact hs _ _ h0
    · rw [norm_zero]; positivity
  have e2 : ‖(if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0 : ℝ →ᵇ ℝ)‖ ≤ 1/2 * a := by
    split_ifs
    · exact hs _ _ h2
    · rw [norm_zero]; positivity
  have e3 : ‖(if (row α j).sw then cvB (dM (row α j).c (row α j).d) (B j) else 0 : ℝ →ᵇ ℝ)‖ ≤
      1/2 * a := by
    split_ifs
    · exact ((cvB _).le_opNorm _).trans (mul_le_mul (dM_norm _ _) h1 (norm_nonneg _) (by norm_num))
    · rw [norm_zero]; positivity
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (if 2 ≤ j then ((row α j).σ * (row α (j-1)).σ) •
    cvB (sM (row α j).c) (B (j-1)) else 0 : ℝ →ᵇ ℝ)
      (if (j:ℕ∞) < N then cvB (sM (row α (j+1)).c) (B (j+1)) else 0)
  linarith

theorem KB_tendsto {ι : Type*} {l : Filter ι} {N : ℕ∞} {B : ι → ℕ → ℝ →ᵇ ℝ} {B' : ℕ → ℝ →ᵇ ℝ}
    (h : ∀ i, Tendsto (fun n => B n i) l (𝓝 (B' i))) (j : ℕ) :
    Tendsto (fun n => KB α N (B n) j) l (𝓝 (KB α N B' j)) := by
  have hc : ∀ (ν : Measure ℝ) [IsFiniteMeasure ν] (i : ℕ),
      Tendsto (fun n => cvB ν (B n i)) l (𝓝 (cvB ν (B' i))) := fun ν _ i =>
    ((cvB ν).continuous.tendsto _).comp (h i)
  unfold KB
  refine Tendsto.add (Tendsto.add ?_ ?_) ?_
  · split_ifs
    · exact (hc _ _).const_smul _
    · exact tendsto_const_nhds
  · split_ifs
    · exact hc _ _
    · exact tendsto_const_nhds
  · split_ifs
    · exact hc _ _
    · exact tendsto_const_nhds

/-! ### The filling is Lipschitz -/

theorem hasDerivAt_fl {β : ℝ} (h : Wt β 0) (t : ℝ) :
    HasDerivAt (fl β 0) (fl β 0 t * (1 - fl β 0 t)) t := by
  have h1 := den_pos h t
  have e : fl β 0 = fun t => β * Real.exp t / den β 0 t := by
    funext t; unfold fl; rw [mul_zero, zero_mul, add_zero]
  have h2 : HasDerivAt (fun t => β * Real.exp t) (β * Real.exp t) t :=
    (Real.hasDerivAt_exp t).const_mul β
  have h3 := h2.div (hasDerivAt_den β 0 t) h1.ne'
  rw [e]
  refine h3.congr_deriv ?_
  field_simp
  ring

theorem fl_lipschitz {β : ℝ} (h : Wt β 0) (s t : ℝ) : |fl β 0 s - fl β 0 t| ≤ |s - t| := by
  have h1 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := t) (y := s)
    (C := 1) (fun y _ => (hasDerivAt_fl h y).hasDerivWithinAt) (fun y _ => by
      have a1 := fl_nonneg h y
      have a2 := fl_le_one h rfl y
      rw [Real.norm_of_nonneg (mul_nonneg a1 (by linarith))]
      nlinarith) convex_univ trivial trivial
  rwa [one_mul] at h1

/-! ### Approximate solutions -/

/-- Approximate solutions in the rows 1, …, t of an infinite table. -/
structure App (α b z : ℝ) (t : ℕ) (δ C : ℝ) (w Y R : ℕ → ℝ →ᵇ ℝ) : Prop where
  Y0 : Y 0 = 0
  R0 : R 0 = 0
  phi_eq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, |Y i x - phi (wt₁ α i z) (wt₂ α i z) (w i x)| ≤ δ
  w_eq : ∀ i, 1 ≤ i → i ≤ t → ‖w i - (KB α ⊤ Y i + inA α (ampl α b) i)‖ ≤ δ
  R_eq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, |R i x -
    fl (wt₁ α i z) (wt₂ α i z) (w i x) * (KB α ⊤ R i x + inA α 1 i x)| ≤ δ
  Y_le : ∀ i, i ≤ t + 1 → ‖Y i‖ ≤ C
  R_le : ∀ i, i ≤ t + 1 → ‖R i‖ ≤ C

theorem App.mono {b z : ℝ} {t t' : ℕ} {δ δ' C : ℝ} {w Y R : ℕ → ℝ →ᵇ ℝ}
    (h : App α b z t δ C w Y R) (ht : t' ≤ t) (hδ : δ ≤ δ') : App α b z t' δ' C w Y R :=
  ⟨h.Y0, h.R0, fun i h1 h2 x => (h.phi_eq i h1 (by omega) x).trans hδ,
    fun i h1 h2 => (h.w_eq i h1 (by omega)).trans hδ,
    fun i h1 h2 x => (h.R_eq i h1 (by omega) x).trans hδ,
    fun i h1 => h.Y_le i (by omega), fun i h1 => h.R_le i (by omega)⟩

theorem RSol.app {b z : ℝ} {t : ℕ} {C : ℝ} {w Y R : ℕ → ℝ →ᵇ ℝ} (h : RSol α ⊤ b z t w Y R)
    (hY : ∀ i, i ≤ t + 1 → ‖Y i‖ ≤ C) (hR : ∀ i, i ≤ t + 1 → ‖R i‖ ≤ C) {δ : ℝ} (hδ : 0 ≤ δ) :
    App α b z t δ C w Y R :=
  ⟨h.Y0, h.R0, fun i h1 h2 x => by rw [h.phi_eq i h1 h2 x, sub_self, abs_zero]; exact hδ,
    fun i h1 h2 => by rw [h.w_eq i h1 h2, sub_self, norm_zero]; exact hδ,
    fun i h1 h2 x => by rw [h.R_eq i h1 h2 x, sub_self, abs_zero]; exact hδ, hY, hR⟩

/-- The error of the first equation as a function. -/
def errY (α z : ℝ) (w Y : ℕ → ℝ →ᵇ ℝ) (i : ℕ) : ℝ →ᵇ ℝ := Y i - phiB (wt_wt α i z) (w i)

theorem errY_apply (z : ℝ) (w Y : ℕ → ℝ →ᵇ ℝ) (i : ℕ) (x : ℝ) :
    errY α z w Y i x = Y i x - phi (wt₁ α i z) (wt₂ α i z) (w i x) := rfl

theorem App.close_Y (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) (b z C : ℝ) {j : ℕ} (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, j ≤ t ∧ ∃ δ, 0 < δ ∧ ∀ w Y R w' Y' R' : ℕ → ℝ →ᵇ ℝ,
      App α b z t δ C w Y R → App α b z t δ C w' Y' R' → ∀ i, i ≤ j → ‖Y i - Y' i‖ ≤ ε := by
  by_cases hC : 0 ≤ C
  swap
  · exact ⟨j, le_rfl, 1, one_pos, fun w Y R w' Y' R' h => absurd
      ((norm_nonneg _).trans (h.Y_le 0 (by omega))) hC⟩
  obtain ⟨t, h3, h4⟩ := hi.nl_window h0 h2 hj (ε := ε / (2 * (C + 1))) (by positivity)
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have ht0 : (0:ℝ) < t := by exact_mod_cast hj.trans h3
  refine ⟨t, h3, ε / (16 * j * t), by positivity, fun w Y R w' Y' R' h h' i hij => ?_⟩
  set δ := ε / (16 * j * t) with hδ
  have hδ0 : 0 < δ := by positivity
  have h5 := h4 t le_rfl z w w' Y Y' (errY α z w Y) (errY α z w' Y') (2*δ) C h.Y0 h'.Y0
    (fun i _ _ x => by rw [errY_apply]; ring) (fun i _ _ x => by rw [errY_apply]; ring)
    (fun i a1 a2 => by
      have e : (w i - KB α ⊤ Y i) - (w' i - KB α ⊤ Y' i) =
          (w i - (KB α ⊤ Y i + inA α (ampl α b) i)) -
            (w' i - (KB α ⊤ Y' i + inA α (ampl α b) i)) := by abel
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := h.w_eq i a1 a2
      have := h'.w_eq i a1 a2
      linarith)
    (fun i a1 a2 => by
      refine (norm_sub_le _ _).trans ?_
      have e1 : ‖errY α z w Y i‖ ≤ δ := (BoundedContinuousFunction.norm_le hδ0.le).2
        fun x => h.phi_eq i a1 a2 x
      have e2 : ‖errY α z w' Y' i‖ ≤ δ := (BoundedContinuousFunction.norm_le hδ0.le).2
        fun x => h'.phi_eq i a1 a2 x
      linarith) (h.Y_le _ le_rfl) (h'.Y_le _ le_rfl) i hij
  refine h5.trans ?_
  have e1 : (j:ℝ) * (2 * t * (2 * (2 * δ))) = ε / 2 := by rw [hδ]; field_simp; norm_num
  have e2 : ε / (2 * (C + 1)) * C ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [e1]; linarith

theorem App.close_w (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) (b z C : ℝ) {j : ℕ} (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, j ≤ t ∧ ∃ δ, 0 < δ ∧ δ ≤ ε ∧ ∀ w Y R w' Y' R' : ℕ → ℝ →ᵇ ℝ,
      App α b z t δ C w Y R → App α b z t δ C w' Y' R' →
        ∀ i, 1 ≤ i → i ≤ j → ‖w i - w' i‖ ≤ ε := by
  obtain ⟨t, h3, δ, h4, h5⟩ := App.close_Y hi h0 h2 b z C (j := j+1) (by omega)
    (ε := ε/3) (by positivity)
  refine ⟨t, by omega, min δ (ε/4), by positivity, (min_le_right _ _).trans (by linarith),
    fun w Y R w' Y' R' h h' i h1 hij => ?_⟩
  have h6 := h5 w Y R w' Y' R' (h.mono le_rfl (min_le_left _ _)) (h'.mono le_rfl (min_le_left _ _))
  have e : w i - w' i = (w i - (KB α ⊤ Y i + inA α (ampl α b) i)) -
      (w' i - (KB α ⊤ Y' i + inA α (ampl α b) i)) + KB α ⊤ (fun i => Y i - Y' i) i := by
    rw [KB_sub]; abel
  rw [e]
  have a1 := (h.w_eq i h1 (by omega)).trans (min_le_right _ _)
  have a2 := (h'.w_eq i h1 (by omega)).trans (min_le_right _ _)
  have a3 := KB_norm (α := α) (N := ⊤) (B := fun i => Y i - Y' i) (j := i) (h6 (i-1) (by omega))
    (h6 i (by omega)) (h6 (i+1) (by omega))
  refine (norm_add_le _ _).trans ?_
  have a4 := norm_sub_le (w i - (KB α ⊤ Y i + inA α (ampl α b) i))
    (w' i - (KB α ⊤ Y' i + inA α (ampl α b) i))
  linarith

theorem App.close_R (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) (b z C : ℝ) {j : ℕ} (hj : 1 ≤ j)
    {ε : ℝ} (hε : 0 < ε) : ∃ t, j ≤ t ∧ ∃ δ, 0 < δ ∧ ∀ w Y R w' Y' R' : ℕ → ℝ →ᵇ ℝ,
      App α b z t δ C w Y R → App α b z t δ C w' Y' R' → ∀ i, i ≤ j → ‖R i - R' i‖ ≤ ε := by
  by_cases hC : 0 ≤ C
  swap
  · exact ⟨j, le_rfl, 1, one_pos, fun w Y R w' Y' R' h => absurd
      ((norm_nonneg _).trans (h.Y_le 0 (by omega))) hC⟩
  obtain ⟨t, h3, h4⟩ := hi.lin_window h0 h2 hj (ε := ε / (4 * (C + 1))) (by positivity)
  have hj0 : (0:ℝ) < j := by exact_mod_cast hj
  have ht0 : (0:ℝ) < t := by exact_mod_cast hj.trans h3
  -- a bound for the total densities
  set D := 3/2 * C + ‖inA α 1 1‖ + 2 with hD
  have hD0 : 0 < D := by positivity
  set η := ε / (4 * j * t * D) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨t₁, h5, δ, h6, h6', h7⟩ := App.close_w hi h0 h2 b z C (hj.trans h3) hη0
  refine ⟨t₁, by omega, δ, h6, fun w Y R w' Y' R' h h' i hij => ?_⟩
  have h8 := h7 w Y R w' Y' R' h h'
  have hwt : ∀ i, Wt (wt₁ α i z) 0 := fun i => by
    have := wt_wt α i z; rwa [hi.wt₂_zero h2] at this
  set q : ℕ → ℝ →ᵇ ℝ := fun i => flB (wt_wt α i z) (w i) with hq
  set q' : ℕ → ℝ →ᵇ ℝ := fun i => flB (wt_wt α i z) (w' i) with hq'
  have hq0 : ∀ i x, 0 ≤ q i x := fun i x => fl_nonneg (wt_wt α i z) _
  have hq1 : ∀ i x, q i x ≤ 1 := fun i x => fl_le_one (wt_wt α i z) (hi.wt₂_zero h2 i z) _
  have hqq : ∀ i, 1 ≤ i → i ≤ t → ∀ x, |q i x - q' i x| ≤ η := by
    intro i a1 a2 x
    have e1 : q i x - q' i x = fl (wt₁ α i z) 0 (w i x) - fl (wt₁ α i z) 0 (w' i x) := by
      change fl (wt₁ α i z) (wt₂ α i z) (w i x) - fl (wt₁ α i z) (wt₂ α i z) (w' i x) = _
      rw [hi.wt₂_zero h2]
    rw [e1]
    refine (fl_lipschitz (hwt i) _ _).trans (le_trans ?_ (h8 i a1 a2))
    exact (w i - w' i).norm_coe_le_norm x
  set g : ℕ → ℝ →ᵇ ℝ := fun i => (R i - R' i) - q i * KB α ⊤ (fun i => R i - R' i) i with hg
  have hgn : ∀ i, 1 ≤ i → i ≤ t → ‖g i‖ ≤ η * D := by
    intro i a1 a2
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    have b1 := h.R_eq i a1 (by omega) x
    have b2 := h'.R_eq i a1 (by omega) x
    have b3 := hqq i a1 a2 x
    have b4 : |KB α ⊤ R' i x + inA α 1 i x| ≤ 3/2 * C + ‖inA α 1 1‖ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((KB α ⊤ R' i).norm_coe_le_norm x).trans (KB_norm (h'.R_le _ (by omega))
          (h'.R_le _ (by omega)) (h'.R_le _ (by omega)))
      · by_cases h9 : i = 1
        · rw [h9]; exact (inA α 1 1).norm_coe_le_norm x
        · have : inA α 1 i = 0 := ite_eq_right h9
          rw [this]
          change |(0:ℝ)| ≤ _
          rw [abs_zero]; exact norm_nonneg _
    have e : g i x = (R i x - q i x * (KB α ⊤ R i x + inA α 1 i x)) -
        (R' i x - q' i x * (KB α ⊤ R' i x + inA α 1 i x)) +
          (q i x - q' i x) * (KB α ⊤ R' i x + inA α 1 i x) := by
      rw [hg]
      change (R i x - R' i x) - q i x * KB α ⊤ (fun i => R i - R' i) i x = _
      rw [KB_sub, sub_apply]; ring
    rw [Real.norm_eq_abs, e]
    have c1 : |(R i x - q i x * (KB α ⊤ R i x + inA α 1 i x))| ≤ η := b1.trans h6'
    have c2 : |(R' i x - q' i x * (KB α ⊤ R' i x + inA α 1 i x))| ≤ η := b2.trans h6'
    refine (abs_add_le _ _).trans ?_
    have c3 := abs_sub (R i x - q i x * (KB α ⊤ R i x + inA α 1 i x))
      (R' i x - q' i x * (KB α ⊤ R' i x + inA α 1 i x))
    have c4 : |(q i x - q' i x) * (KB α ⊤ R' i x + inA α 1 i x)| ≤
        η * (3/2 * C + ‖inA α 1 1‖) := by
      rw [abs_mul]; exact mul_le_mul b3 b4 (abs_nonneg _) hη0.le
    rw [hD]
    linarith
  have h9 := h4 t le_rfl q (fun i => R i - R' i) g (η * D) (2*C) hq0 hq1
    (by rw [h.R0, h'.R0, sub_zero]) (fun i _ _ => (sub_add_cancel (R i - R' i) _).symm) hgn
    ((norm_sub_le _ _).trans (by
      have := h.R_le (t+1) (by omega)
      have := h'.R_le (t+1) (by omega)
      linarith)) i hij
  refine h9.trans ?_
  have e1 : (j:ℝ) * (2 * t * (η * D)) = ε / 2 := by rw [hη]; field_simp; norm_num
  have e2 : ε / (4 * (C + 1)) * (2 * C) ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [e1]; linarith

#print axioms App.close_R
end XXZ.AnnalsGibbs.TBA.Plane
end
