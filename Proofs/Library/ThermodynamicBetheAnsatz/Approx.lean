import AnnalsGibbs.ClaudeTBAPrefix

/-!
The solutions of the tables of α_n → α, with fields and inverse temperatures converging, are
approximate solutions for the infinite table of α.  Hence they converge uniformly on ℝ in each
row.  The majorants converge in L¹ ∩ C_b.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {ι : Type*} {l : Filter ι}

theorem lt_len {a : ℝ} {N : ℕ∞} (hN : IsLen a N) {t : ℕ}
    (h : ∀ i, 1 ≤ i → i ≤ t → 0 < (row a i).d) : (t:ℕ∞) < N := by
  by_contra hne
  have h1 : N ≤ (t:ℕ∞) := not_lt.1 hne
  obtain ⟨J, rfl⟩ : ∃ J : ℕ, N = J :=
    ⟨N.toNat, (ENat.natCast_toNat (fun h2 => by rw [h2] at h1; exact absurd h1 (by simp))).symm⟩
  have h2 := hN.last J rfl
  exact (h J h2.1 (by exact_mod_cast h1)).ne' h2.2

theorem srcB_eq {α : ℝ} (h : 0 < α) : srcB α = (srcE h).fn := by
  unfold srcB; rw [dite_eq_left h]; rfl

theorem inA_tendsto [l.IsCountablyGenerated] {a c : ι → ℝ} {c₀ : ℝ} (ha0 : ∀ n, 0 < a n)
    (h0 : 0 < α) (ha : Tendsto a l (𝓝 α)) (hc : Tendsto c l (𝓝 c₀)) (i : ℕ) :
    Tendsto (fun n => inA (a n) (c n) i) l (𝓝 (inA α c₀ i)) := by
  have h1 : Tendsto (fun n => srcB (a n)) l (𝓝 (srcB α)) := by
    rw [srcB_eq h0, funext fun n => srcB_eq (ha0 n)]
    exact (BInt.incl.continuous.tendsto _).comp (srcE_tendsto ha0 h0 ha)
  unfold inA
  split_ifs
  · exact hc.smul h1
  · exact tendsto_const_nhds

theorem ampl_tendsto {a b : ι → ℝ} {b₀ : ℝ} (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 b₀)) :
    Tendsto (fun n => ampl (a n) (b n)) l (𝓝 (ampl α b₀)) :=
  (hb.const_mul _).mul ((Real.continuous_sin.tendsto _).comp (ha.const_mul _))

/-- Solutions for nearby angles are approximate solutions. -/
theorem IsLen.approx [l.IsCountablyGenerated] (hL : IsLen α ⊤) {a : ι → ℝ}
    (ha : Tendsto a l (𝓝 α)) {N : ι → ℕ∞} (hN : ∀ n, IsLen (a n) (N n)) {b z : ι → ℝ}
    {b₀ z₀ : ℝ} (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {w Y R : ι → ℕ → ℝ →ᵇ ℝ}
    (hs : ∀ n (t : ℕ), (t:ℕ∞) ≤ N n → RSol (a n) (N n) (b n) (z n) t (w n) (Y n) (R n)) {C : ℝ}
    (hB : ∀ᶠ n in l, ∀ i, ‖w n i‖ ≤ C ∧ ‖Y n i‖ ≤ C ∧ ‖R n i‖ ≤ C) (t : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in l, App α b₀ z₀ t δ C (w n) (Y n) (R n) := by
  have hi := hL.inf
  have h2 := hL.le_half
  have ha0 := fun n => (hN n).pos
  have ha2 := fun n => (hN n).le_half
  -- agreement of the prefix
  have hag : ∀ᶠ n in l, ∀ i ∈ Set.Iic t, Agree (a n) α i :=
    (Filter.eventually_all_finite (Set.finite_Iic t)).2 fun i _ => hi.agree h2 ha ha2 i
  -- the errors
  set S := 3/2 * C + ‖inA α 1 1‖ + 2 with hS
  let E : ℕ → ι → ℝ := fun i n => |wt₁ α i (z n) - wt₁ α i z₀| * Real.exp (3*C)
  let K : ℕ → ι → ℝ := fun i n => kerDist (a n) α i * C +
    ‖inA (a n) (ampl (a n) (b n)) i - inA α (ampl α b₀) i‖ + ‖inA (a n) 1 i - inA α 1 i‖
  have hE : ∀ i, Tendsto (E i) l (𝓝 0) := fun i => by
    have h3 := ((((wt₁_contDiff α i).continuous.tendsto z₀).comp hz).sub_const (wt₁ α i z₀)).abs
    rw [sub_self, abs_zero] at h3
    have h4 := h3.mul_const (Real.exp (3*C))
    rwa [zero_mul] at h4
  have hK : ∀ i, Tendsto (K i) l (𝓝 0) := fun i => by
    have h3 := (hi.kerDist_tendsto hL.pos h2 ha ha2 i).mul_const C
    have h4 := ((inA_tendsto ha0 hL.pos ha (ampl_tendsto ha hb) i).sub_const
      (inA α (ampl α b₀) i)).norm
    have h5 := ((inA_tendsto ha0 hL.pos ha (tendsto_const_nhds (x := (1:ℝ))) i).sub_const
      (inA α 1 i)).norm
    rw [sub_self, norm_zero] at h4 h5
    have h6 := (h3.add h4).add h5
    rwa [zero_mul, add_zero, add_zero] at h6
  have hEK : ∀ᶠ n in l, ∀ i ∈ Set.Iic t, E i n * (|S| + 1) + K i n ≤ δ ∧ K i n ≤ 1 := by
    refine (Filter.eventually_all_finite (Set.finite_Iic t)).2 fun i _ => ?_
    have h3 := ((hE i).mul_const (|S| + 1)).add (hK i)
    rw [zero_mul, add_zero] at h3
    exact (h3.eventually (Iic_mem_nhds hδ)).and ((hK i).eventually (Iic_mem_nhds one_pos))
  filter_upwards [hag, hEK, hB] with n hn hn' hBn
  have hC : 0 ≤ C := (norm_nonneg _).trans (hBn 0).1
  have hS0 : 0 ≤ S := by positivity
  have ht : (t:ℕ∞) < N n := lt_len (hN n) fun i _ h4 => (hn i h4).d_pos
  have hsn := hs n t ht.le
  have hE0 : ∀ i, 0 ≤ E i n := fun i => mul_nonneg (abs_nonneg _) (Real.exp_pos _).le
  have hker : ∀ i, 0 ≤ kerDist (a n) α i * C := fun i => mul_nonneg (kerDist_nonneg _ _ _) hC
  have hW : ∀ i (z : ℝ), Wt (wt₁ α i z) 0 := fun i z => by
    have := wt_wt α i z; rwa [hi.wt₂_zero h2] at this
  have hwx : ∀ i x, |w n i x| ≤ C := fun i x => ((w n i).norm_coe_le_norm x).trans (hBn i).1
  have hKB : ∀ i, 1 ≤ i → i ≤ t → ∀ B : ℕ → ℝ →ᵇ ℝ, (∀ i, ‖B i‖ ≤ C) →
      ‖KB (a n) (N n) B i - KB α ⊤ B i‖ ≤ kerDist (a n) α i * C := fun i h3 h4 B hB =>
    KB_sub_le (hn i h4) (fun _ => hn (i-1) (by simp only [Set.mem_Iic]; omega))
      (lt_of_le_of_lt (by exact_mod_cast h4) ht) (hB _) (hB _) (hB _)
  refine ⟨hsn.Y0, hsn.R0, fun i h3 h4 x => ?_, fun i h3 h4 => ?_, fun i h3 h4 x => ?_,
    fun i _ => (hBn i).2.1, fun i _ => (hBn i).2.2⟩
  · have e1 := (hn' i h4).1
    have e2 : K i n ≥ 0 := by
      have := hker i
      have := norm_nonneg (inA (a n) (ampl (a n) (b n)) i - inA α (ampl α b₀) i)
      have := norm_nonneg (inA (a n) 1 i - inA α 1 i)
      change 0 ≤ kerDist (a n) α i * C + _ + _
      linarith
    rw [hsn.phi_eq i h3 h4 x, (hn i h4).wt₁_eq (hi.d_pos h2 i), (hn i h4).wt₂_eq, hi.wt₂_zero h2]
    refine (phi_par (hW i _) (hW i _) (hwx i x)).trans ?_
    change E i n ≤ δ
    nlinarith [hE0 i, abs_nonneg S]
  · have e1 := (hn' i h4).1
    rw [hsn.w_eq i h3 h4]
    have e : KB (a n) (N n) (Y n) i + inA (a n) (ampl (a n) (b n)) i -
        (KB α ⊤ (Y n) i + inA α (ampl α b₀) i) = (KB (a n) (N n) (Y n) i - KB α ⊤ (Y n) i) +
          (inA (a n) (ampl (a n) (b n)) i - inA α (ampl α b₀) i) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have e3 := hKB i h3 h4 (Y n) fun i => (hBn i).2.1
    have e4 := norm_nonneg (inA (a n) 1 i - inA α 1 i)
    have e5 := mul_nonneg (hE0 i) (by positivity : 0 ≤ |S| + 1)
    change E i n * (|S| + 1) + (kerDist (a n) α i * C + _ + _) ≤ δ at e1
    linarith
  · have e1 := (hn' i h4).1
    have e1' := (hn' i h4).2
    have e6 := norm_nonneg (inA (a n) (ampl (a n) (b n)) i - inA α (ampl α b₀) i)
    have hR : ∀ i, ‖R n i‖ ≤ C := fun i => (hBn i).2.2
    set A := KB (a n) (N n) (R n) i x + inA (a n) 1 i x with hA
    set A' := KB α ⊤ (R n) i x + inA α 1 i x with hA'
    have f1 : |A - A'| ≤ kerDist (a n) α i * C + ‖inA (a n) 1 i - inA α 1 i‖ := by
      have g1 : A - A' = (KB (a n) (N n) (R n) i - KB α ⊤ (R n) i) x +
          (inA (a n) 1 i - inA α 1 i) x := by
        rw [hA, hA', sub_apply, sub_apply]; ring
      rw [g1]
      exact (abs_add_le _ _).trans (add_le_add (((KB (a n) (N n) (R n) i -
        KB α ⊤ (R n) i).norm_coe_le_norm x).trans (hKB i h3 h4 (R n) hR))
          ((inA (a n) 1 i - inA α 1 i).norm_coe_le_norm x))
    have f2 : |A'| ≤ 3/2 * C + ‖inA α 1 1‖ := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · exact ((KB α ⊤ (R n) i).norm_coe_le_norm x).trans (KB_norm (hR _) (hR _) (hR _))
      · by_cases h9 : i = 1
        · rw [h9]; exact (inA α 1 1).norm_coe_le_norm x
        · have : inA α 1 i = 0 := ite_eq_right h9
          rw [this]
          change |(0:ℝ)| ≤ _
          rw [abs_zero]; exact norm_nonneg _
    have f3 : kerDist (a n) α i * C + ‖inA (a n) 1 i - inA α 1 i‖ ≤ K i n := by
      change _ ≤ kerDist (a n) α i * C + _ + _
      linarith
    have f4 : |fl (wt₁ α i (z n)) 0 (w n i x) - fl (wt₁ α i z₀) 0 (w n i x)| ≤ E i n :=
      fl_par (hW i _) (hW i _) (hwx i x)
    have f5 := fl_nonneg (hW i (z n)) (w n i x)
    have f6 := fl_le_one (hW i (z n)) rfl (w n i x)
    rw [hsn.R_eq i h3 h4 x, (hn i h4).wt₁_eq (hi.d_pos h2 i), (hn i h4).wt₂_eq, hi.wt₂_zero h2]
    have g2 : fl (wt₁ α i (z n)) 0 (w n i x) * A - fl (wt₁ α i z₀) 0 (w n i x) * A' =
        fl (wt₁ α i (z n)) 0 (w n i x) * (A - A') +
          (fl (wt₁ α i (z n)) 0 (w n i x) - fl (wt₁ α i z₀) 0 (w n i x)) * A' := by ring
    rw [g2]
    refine (abs_add_le _ _).trans ?_
    have g3 : |fl (wt₁ α i (z n)) 0 (w n i x) * (A - A')| ≤ K i n := by
      rw [abs_mul, abs_of_nonneg f5]
      exact (mul_le_of_le_one_left (abs_nonneg _) f6).trans (f1.trans f3)
    have g4 : |(fl (wt₁ α i (z n)) 0 (w n i x) - fl (wt₁ α i z₀) 0 (w n i x)) * A'| ≤
        E i n * (|S| + 1) := by
      rw [abs_mul]
      refine mul_le_mul f4 (f2.trans ?_) (abs_nonneg _) (hE0 i)
      have := le_abs_self S
      linarith
    linarith

#print axioms IsLen.approx
end XXZ.AnnalsGibbs.TBA.Plane
end
