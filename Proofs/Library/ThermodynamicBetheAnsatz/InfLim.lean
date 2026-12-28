import AnnalsGibbs.ClaudeTBAInfSol

/-!
Limits of approximate solutions of an infinite table, uniqueness of the exact solution, and its
existence with the bounds of Lemma 4.5.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {N : ℕ∞}

theorem exists_lim {ι : Type*} {l : Filter ι} [l.NeBot] {F : ι → ℝ →ᵇ ℝ}
    (h : ∀ ε : ℝ, 0 < ε → ∃ s ∈ l, ∀ n ∈ s, ∀ m ∈ s, ‖F n - F m‖ ≤ ε) :
    ∃ f, Tendsto F l (𝓝 f) := by
  have hc : Cauchy (map F l) := by
    refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
    obtain ⟨s, hs, h1⟩ := h (ε/2) (half_pos hε)
    refine ⟨F '' s, image_mem_map hs, ?_⟩
    rintro _ ⟨n, hn, rfl⟩ _ ⟨m, hm, rfl⟩
    rw [dist_eq_norm]
    exact (h1 n hn m hm).trans_lt (half_lt_self hε)
  obtain ⟨f, hf⟩ := CompleteSpace.complete hc
  exact ⟨f, hf⟩

theorem apply_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℝ →ᵇ ℝ} {f : ℝ →ᵇ ℝ}
    (h : Tendsto F l (𝓝 f)) (x : ℝ) : Tendsto (fun n => F n x) l (𝓝 (f x)) :=
  ((evalCLM ℝ x).continuous.tendsto f).comp h

theorem eq_zero_of_abs_le {a : ℝ} (h : ∀ δ : ℝ, 0 < δ → |a| ≤ δ) : a = 0 :=
  abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun δ hδ => by simpa using h δ hδ)
    (abs_nonneg _))

/-- Approximate solutions with errors tending to zero converge uniformly on ℝ in each row to an
exact solution. -/
theorem App.limit (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {b z C : ℝ} {ι : Type*}
    {l : Filter ι} [l.NeBot] {w Y R : ι → ℕ → ℝ →ᵇ ℝ}
    (h : ∀ (t : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ n in l, App α b z t δ C (w n) (Y n) (R n)) :
    ∃ w' Y' R' : ℕ → ℝ →ᵇ ℝ, (∀ t, RSol α ⊤ b z t w' Y' R') ∧ w' 0 = 0 ∧
      (∀ i, ‖Y' i‖ ≤ C) ∧ (∀ i, ‖R' i‖ ≤ C) ∧
      (∀ i, 1 ≤ i → Tendsto (fun n => w n i) l (𝓝 (w' i))) ∧
      (∀ i, Tendsto (fun n => Y n i) l (𝓝 (Y' i))) ∧
      ∀ i, Tendsto (fun n => R n i) l (𝓝 (R' i)) := by
  have hw : ∀ i, ∃ f, (i = 0 → f = 0) ∧ (1 ≤ i → Tendsto (fun n => w n i) l (𝓝 f)) := by
    intro i
    rcases Nat.eq_zero_or_pos i with rfl | hi'
    · exact ⟨0, fun _ => rfl, fun h => absurd h (by omega)⟩
    · obtain ⟨f, hf⟩ := exists_lim (l := l) (F := fun n => w n i) fun ε hε => by
        obtain ⟨t, _, δ, h4, _, h5⟩ := App.close_w hi h0 h2 b z C hi' hε
        exact ⟨_, h t δ h4, fun n hn m hm => h5 _ _ _ _ _ _ hn hm i hi' le_rfl⟩
      exact ⟨f, fun h => absurd h (by omega), fun _ => hf⟩
  have hY : ∀ i, ∃ f, Tendsto (fun n => Y n i) l (𝓝 f) := fun i => exists_lim fun ε hε => by
    obtain ⟨t, _, δ, h4, h5⟩ := App.close_Y hi h0 h2 b z C (j := i+1) (by omega) hε
    exact ⟨_, h t δ h4, fun n hn m hm => h5 _ _ _ _ _ _ hn hm i (by omega)⟩
  have hR : ∀ i, ∃ f, Tendsto (fun n => R n i) l (𝓝 f) := fun i => exists_lim fun ε hε => by
    obtain ⟨t, _, δ, h4, h5⟩ := App.close_R hi h0 h2 b z C (j := i+1) (by omega) hε
    exact ⟨_, h t δ h4, fun n hn m hm => h5 _ _ _ _ _ _ hn hm i (by omega)⟩
  choose w' hw' using hw
  choose Y' hY' using hY
  choose R' hR' using hR
  have hw'' := fun i (hi : 1 ≤ i) => (hw' i).2 hi
  refine ⟨w', Y', R', fun t => ?_, (hw' 0).1 rfl, fun i => ?_, fun i => ?_, hw'', hY', hR'⟩
  · refine ⟨?_, ?_, fun i h3 h4 x => ?_, fun i h3 h4 => ?_, fun i h3 h4 x => ?_⟩
    · refine tendsto_nhds_unique (hY' 0) (tendsto_const_nhds.congr' ?_)
      filter_upwards [h 1 1 one_pos] with n hn using hn.Y0.symm
    · refine tendsto_nhds_unique (hR' 0) (tendsto_const_nhds.congr' ?_)
      filter_upwards [h 1 1 one_pos] with n hn using hn.R0.symm
    · refine sub_eq_zero.1 (eq_zero_of_abs_le fun δ hδ => ?_)
      have h5 := (apply_tendsto (hY' i) x).sub
        (((continuous_phi (wt_wt α i z)).tendsto _).comp (apply_tendsto (hw'' i h3) x))
      refine le_of_tendsto h5.abs ?_
      filter_upwards [h t δ hδ] with n hn using hn.phi_eq i h3 h4 x
    · refine sub_eq_zero.1 (norm_eq_zero.1 ?_)
      refine (abs_norm _).symm.trans ((congrArg _ (eq_zero_of_abs_le fun δ hδ => ?_)).trans abs_zero)
      rw [abs_norm]
      have h5 := (hw'' i h3).sub ((KB_tendsto (α := α) (N := ⊤) hY' i).add_const (inA α (ampl α b) i))
      refine le_of_tendsto h5.norm ?_
      filter_upwards [h t δ hδ] with n hn using hn.w_eq i h3 h4
    · refine sub_eq_zero.1 (eq_zero_of_abs_le fun δ hδ => ?_)
      have h5 := (apply_tendsto (hR' i) x).sub
        ((((continuous_fl (wt_wt α i z)).tendsto _).comp (apply_tendsto (hw'' i h3) x)).mul
          ((apply_tendsto (KB_tendsto (α := α) (N := ⊤) hR' i) x).add_const (inA α 1 i x)))
      refine le_of_tendsto h5.abs ?_
      filter_upwards [h t δ hδ] with n hn using hn.R_eq i h3 h4 x
  · refine le_of_tendsto (hY' i).norm ?_
    filter_upwards [h i 1 one_pos] with n hn using hn.Y_le i (by omega)
  · refine le_of_tendsto (hR' i).norm ?_
    filter_upwards [h i 1 one_pos] with n hn using hn.R_le i (by omega)

/-- Uniqueness of exact solutions with uniformly bounded Y and R. -/
theorem RSol.unique_inf (hi : Inf α) (h0 : 0 < α) (h2 : α ≤ 1/2) {b z C : ℝ}
    {w Y R w' Y' R' : ℕ → ℝ →ᵇ ℝ} (h : ∀ t, RSol α ⊤ b z t w Y R)
    (h' : ∀ t, RSol α ⊤ b z t w' Y' R') (hY : ∀ i, ‖Y i‖ ≤ C) (hY' : ∀ i, ‖Y' i‖ ≤ C)
    (hR : ∀ i, ‖R i‖ ≤ C) (hR' : ∀ i, ‖R' i‖ ≤ C) :
    (∀ i, 1 ≤ i → w i = w' i) ∧ (∀ i, Y i = Y' i) ∧ ∀ i, R i = R' i := by
  have key : ∀ f g : ℝ →ᵇ ℝ, (∀ ε : ℝ, 0 < ε → ‖f - g‖ ≤ ε) → f = g := fun f g hfg =>
    sub_eq_zero.1 (norm_eq_zero.1 (by
      have := eq_zero_of_abs_le (a := ‖f - g‖) fun δ hδ => by rw [abs_norm]; exact hfg δ hδ
      exact this))
  refine ⟨fun i h1 => key _ _ fun ε hε => ?_, fun i => key _ _ fun ε hε => ?_,
    fun i => key _ _ fun ε hε => ?_⟩
  · obtain ⟨t, _, δ, h4, _, h5⟩ := App.close_w hi h0 h2 b z C h1 hε
    exact h5 _ _ _ _ _ _ ((h t).app (fun i _ => hY i) (fun i _ => hR i) h4.le)
      ((h' t).app (fun i _ => hY' i) (fun i _ => hR' i) h4.le) i h1 le_rfl
  · obtain ⟨t, _, δ, h4, h5⟩ := App.close_Y hi h0 h2 b z C (j := i+1) (by omega) hε
    exact h5 _ _ _ _ _ _ ((h t).app (fun i _ => hY i) (fun i _ => hR i) h4.le)
      ((h' t).app (fun i _ => hY' i) (fun i _ => hR' i) h4.le) i (by omega)
  · obtain ⟨t, _, δ, h4, h5⟩ := App.close_R hi h0 h2 b z C (j := i+1) (by omega) hε
    exact h5 _ _ _ _ _ _ ((h t).app (fun i _ => hY i) (fun i _ => hR i) h4.le)
      ((h' t).app (fun i _ => hY' i) (fun i _ => hR' i) h4.le) i (by omega)

/-! ### Bounds for the finite solutions -/

/-- A common bound for Y and R in all rows. -/
def bdD (α b : ℝ) : ℝ := (2 * |ampl α b| + 1) * bdC α

theorem bdC_pos (α : ℝ) : 0 < bdC α := one_pos.trans_le (le_max_left _ _)

theorem mj_apply_le (h0 : 0 < α) (h : α ≤ 1/2) (n : ℕ) (x : ℝ) : (mj h0 h n).fn x ≤ bdC α :=
  (le_abs_self _).trans (((mj h0 h n).abs_le_norm x).trans (mj_norm h0 h n))

theorem RBd.R_abs {h0 : 0 < α} {h : α ≤ 1/2} {b : ℝ} {t : ℕ} {w R : ℕ → ℝ →ᵇ ℝ}
    (hb : RBd h0 h N b t w R) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) (x : ℝ) :
    |R i x| ≤ (mj h0 h i).fn x := by
  have h3 := hb.R_nonneg i h1 h2 x
  have h4 := hb.R_le i h1 h2 x
  have h5 : |R i x| = |(row α i).σ * R i x| := by
    rw [abs_mul]
    rcases sg_cases α i with h | h <;> rw [h] <;> simp
  rw [h5, abs_of_nonneg h3]; exact h4

theorem RBd.R_norm {h0 : 0 < α} {h : α ≤ 1/2} {b : ℝ} {t : ℕ} {w R : ℕ → ℝ →ᵇ ℝ}
    (hb : RBd h0 h N b t w R) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) : ‖R i‖ ≤ bdD α b := by
  refine (BoundedContinuousFunction.norm_le (mul_pos (by positivity) (bdC_pos α)).le).2 fun x => ?_
  refine (hb.R_abs h1 h2 x).trans ((mj_apply_le h0 h i x).trans ?_)
  have := mul_nonneg (abs_nonneg (ampl α b)) (bdC_pos α).le
  linarith

theorem RBd.w_norm {h0 : 0 < α} {h : α ≤ 1/2} {b : ℝ} {t : ℕ} {w R : ℕ → ℝ →ᵇ ℝ}
    (hb : RBd h0 h N b t w R) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) :
    ‖w i‖ ≤ |ampl α b| * bdC α :=
  (BoundedContinuousFunction.norm_le (mul_nonneg (abs_nonneg _) (bdC_pos α).le)).2 fun x =>
    (hb.w_le i h1 h2 x).trans (mul_le_mul_of_nonneg_left (mj_apply_le h0 h i x) (abs_nonneg _))

theorem RBd.Y_norm {h0 : 0 < α} {h : α ≤ 1/2} {b z : ℝ} {t : ℕ} {w Y R : ℕ → ℝ →ᵇ ℝ}
    (hb : RBd h0 h N b t w R) (hs : RSol α N b z t w Y R) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ t) :
    ‖Y i‖ ≤ bdD α b := by
  refine (BoundedContinuousFunction.norm_le (mul_pos (by positivity) (bdC_pos α)).le).2 fun x => ?_
  rw [hs.phi_eq i h1 h2 x]
  refine (abs_phi_le (wt_wt α i z) _).trans ?_
  have h3 := (w i).norm_coe_le_norm x
  rw [Real.norm_eq_abs] at h3
  have h4 := hb.w_norm h1 h2
  have := (bdC_pos α).le
  linarith

/-! ### Existence for an infinite table -/

theorem IsLen.inf (hL : IsLen α ⊤) : Inf α := fun j hj => hL.d_pos j hj (ENat.natCast_lt_top j)

theorem RBd.limit {h0 : 0 < α} {h : α ≤ 1/2} {b : ℝ} {ι : Type*} {l : Filter ι} [l.NeBot]
    {w R : ι → ℕ → ℝ →ᵇ ℝ} {w' R' : ℕ → ℝ →ᵇ ℝ} {t : ℕ}
    (hb : ∀ᶠ n in l, RBd h0 h N b t (w n) (R n))
    (hw : ∀ i, 1 ≤ i → Tendsto (fun n => w n i) l (𝓝 (w' i)))
    (hR : ∀ i, Tendsto (fun n => R n i) l (𝓝 (R' i))) : RBd h0 h N b t w' R' where
  w_le i h1 h2 x := le_of_tendsto (apply_tendsto (hw i h1) x).abs
    (hb.mono fun n hn => hn.w_le i h1 h2 x)
  R_nonneg i h1 h2 x := ge_of_tendsto ((apply_tendsto (hR i) x).const_mul _)
    (hb.mono fun n hn => hn.R_nonneg i h1 h2 x)
  R_le i h1 h2 x := le_of_tendsto ((apply_tendsto (hR i) x).const_mul _)
    (hb.mono fun n hn => hn.R_le i h1 h2 x)
  T_le i h1 h2 x := le_of_tendsto (((apply_tendsto (KB_tendsto (α := α) (N := N) hR i) x).const_mul _).const_add _)
    (hb.mono fun n hn => hn.T_le i h1 h2 x)
  T_ge i h1 h2 x := le_of_tendsto_of_tendsto
    (((apply_tendsto (((cvB (sM (row α i).c)).continuous.tendsto _).comp (hR (i-1))) x).const_mul
      _).const_add _)
    (((apply_tendsto (KB_tendsto (α := α) (N := N) hR i) x).const_mul _).const_add _)
    (hb.mono fun n hn => hn.T_ge i h1 h2 x)

theorem RBd.mono {h0 : 0 < α} {h : α ≤ 1/2} {b : ℝ} {t t' : ℕ} {w R : ℕ → ℝ →ᵇ ℝ}
    (hb : RBd h0 h N b t w R) (ht : t' ≤ t) : RBd h0 h N b t' w R :=
  ⟨fun i h1 h2 => hb.w_le i h1 (h2.trans ht), fun i h1 h2 => hb.R_nonneg i h1 (h2.trans ht),
    fun i h1 h2 => hb.R_le i h1 (h2.trans ht), fun i h1 h2 => hb.T_le i h1 (h2.trans ht),
    fun i h1 h2 => hb.T_ge i h1 (h2.trans ht)⟩

theorem bdD_nonneg (α b : ℝ) : 0 ≤ bdD α b := (mul_pos (by positivity) (bdC_pos α)).le

theorem Adm.YB_norm {J : ℕ} (h : Adm α J) (hL : IsLen α N) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) (i : ℕ) :
    ‖h.YB b z i‖ ≤ bdD α b := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · rw [(h.rsol hN b z).Y0, norm_zero]; exact bdD_nonneg _ _
  · by_cases h2 : i ≤ J
    · exact (h.rbd hL hN b z).Y_norm (h.rsol hN b z) h1 h2
    · rw [h.YB_after b z (not_le.1 h2), norm_zero]; exact bdD_nonneg _ _

theorem Adm.RB_norm {J : ℕ} (h : Adm α J) (hL : IsLen α N) (hN : (J:ℕ∞) ≤ N) (b z : ℝ) (i : ℕ) :
    ‖h.RB b z i‖ ≤ bdD α b := by
  rcases Nat.eq_zero_or_pos i with rfl | h1
  · rw [(h.rsol hN b z).R0, norm_zero]; exact bdD_nonneg _ _
  · by_cases h2 : i ≤ J
    · exact (h.rbd hL hN b z).R_norm h1 h2
    · rw [h.RB_after b z (not_le.1 h2), norm_zero]; exact bdD_nonneg _ _

/-- Existence of the solution for every table, finite or infinite. -/
theorem IsLen.exists_rsol (hL : IsLen α N) (b z : ℝ) : ∃ w Y R : ℕ → ℝ →ᵇ ℝ,
    (∀ t : ℕ, (t:ℕ∞) ≤ N → RSol α N b z t w Y R) ∧
    (∀ t : ℕ, (t:ℕ∞) ≤ N → RBd hL.pos hL.le_half N b t w R) ∧
    (∀ i, ‖Y i‖ ≤ bdD α b) ∧ (∀ i, ‖R i‖ ≤ bdD α b) ∧ w 0 = 0 ∧
    ∀ i : ℕ, N < i → w i = 0 ∧ Y i = 0 ∧ R i = 0 := by
  induction N using ENat.recTopCoe with
  | coe J =>
    have h := (hL.complete).toAdm
    refine ⟨h.wB b z, h.YB b z, h.RB b z, fun t ht => (h.rsol le_rfl b z).mono (by exact_mod_cast ht),
      fun t ht => (h.rbd hL le_rfl b z).mono (by exact_mod_cast ht), h.YB_norm hL le_rfl b z,
      h.RB_norm hL le_rfl b z, ?_, fun i hi => ?_⟩
    · unfold Adm.wB; rw [Sys.rowL_zero]; rfl
    · have hi' : J < i := by exact_mod_cast hi
      exact ⟨h.wB_after b z hi', h.YB_after b z hi', h.RB_after b z hi'⟩
  | top =>
    have hA : ∀ n : ℕ, Adm α (n+1) := fun n => hL.adm (by omega) le_top
    obtain ⟨w, Y, R, h1, h2, h3, h4, h5, h6, h7⟩ := App.limit hL.inf hL.pos hL.le_half (b := b)
      (z := z) (C := bdD α b) (l := atTop) (w := fun n => (hA n).wB b z)
      (Y := fun n => (hA n).YB b z) (R := fun n => (hA n).RB b z) (fun t δ hδ => by
        filter_upwards [eventually_ge_atTop t] with n hn
        exact (((hA n).rsol le_top b z).mono (by omega)).app
          (fun i _ => (hA n).YB_norm hL le_top b z i) (fun i _ => (hA n).RB_norm hL le_top b z i)
            hδ.le)
    refine ⟨w, Y, R, fun t _ => h1 t, fun t _ => ?_, h3, h4, h2, fun i hi => absurd hi (by simp)⟩
    refine RBd.limit (l := atTop) (w := fun n => (hA n).wB b z) (R := fun n => (hA n).RB b z)
      ?_ h5 h7
    filter_upwards [eventually_ge_atTop t] with n hn
    exact ((hA n).rbd hL le_top b z).mono (by omega)

#print axioms App.limit
#print axioms IsLen.exists_rsol
end XXZ.AnnalsGibbs.TBA.Plane
end
