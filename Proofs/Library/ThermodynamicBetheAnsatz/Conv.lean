import AnnalsGibbs.ClaudeTBAAll

/-!
Convergence of the solutions along α_n → α irrational, (b_n, z_n) → (b, z), in the norm of
L¹ ∩ C_b on each row, and uniqueness almost everywhere of the nonlinear equation of an infinite
table in the class sup_j ‖l_j - l_j⁰‖_∞ < ∞.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {α : ℝ} {ι : Type*} {l : Filter ι}

/-! ### Continuity of the majorants -/

theorem topE_eq (h0 : 0 < α) (h : α ≤ 1/2) (hd : 0 < 1 - 2*α) :
    topE h0 h = srcE h0 + cvE (dM α (1-2*α)) (topE h0 h) := by
  refine BInt.ext (BoundedContinuousFunction.ext fun x => ?_)
  have h1 := kap_step h0 hd x
  rw [show α + (1 - 2*α) = 1 - α by ring] at h1
  exact h1

/-- Fixed points of contractions with factor 1/2 depend continuously on the data. -/
theorem tendsto_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s x : ι → E}
    {D : ι → E →L[ℝ] E} {s₀ x₀ : E} {D₀ : E →L[ℝ] E} (hs : Tendsto s l (𝓝 s₀))
    (hD : Tendsto D l (𝓝 D₀)) (h1 : ∀ᶠ n in l, x n = s n + D n (x n)) (h0 : x₀ = s₀ + D₀ x₀)
    (hn : ∀ᶠ n in l, ‖D n‖ ≤ 1/2) : Tendsto x l (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hs hD ⊢
  have h2 := (hs.add (hD.mul_const ‖x₀‖)).const_mul 2
  rw [zero_mul, add_zero, mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h2
  filter_upwards [h1, hn] with n h3 h4
  have e : x n - x₀ = (s n - s₀) + (D n - D₀) x₀ + D n (x n - x₀) := by
    nth_rewrite 1 [h3, h0]
    rw [map_sub]
    change _ = _ + (D n x₀ - D₀ x₀) + _
    abel
  have h5 : ‖x n - x₀‖ ≤ ‖s n - s₀‖ + ‖D n - D₀‖ * ‖x₀‖ + 1/2 * ‖x n - x₀‖ := by
    nth_rewrite 1 [e]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
      ((D n - D₀).le_opNorm x₀))) (((D n).le_opNorm _).trans ?_))
    exact mul_le_mul_of_nonneg_right h4 (norm_nonneg _)
  linarith

theorem topE_tendsto [l.IsCountablyGenerated] {a : ι → ℝ} (h0 : 0 < α) (h : α ≤ 1/2)
    (hd : 0 < 1 - 2*α) (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) :
    Tendsto (fun n => topE (ha0 n) (ha2 n)) l (𝓝 (topE h0 h)) := by
  have hdn : Tendsto (fun n => 1 - 2 * a n) l (𝓝 (1 - 2*α)) := (ha.const_mul 2).const_sub 1
  have hdp : ∀ᶠ n in l, 0 < 1 - 2 * a n := hdn.eventually (Ioi_mem_nhds hd)
  refine tendsto_fixed (D := fun n => cvE (dM (a n) (1 - 2 * a n))) (srcE_tendsto ha0 h0 ha)
    (repE.tendsto_dM h0 hd ha hdn) (hdp.mono fun n hn => topE_eq (ha0 n) (ha2 n) hn)
    (topE_eq h0 h hd) (hdp.mono fun n hn => ?_)
  exact (cvE_norm _).trans (dM_mass _ _ (ha0 n) hn).le

theorem Inf.mj_tendsto [l.IsCountablyGenerated] (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2)
    {a : ι → ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) :
    ∀ j, Tendsto (fun n => mj (ha0 n) (ha2 n) j) l (𝓝 (mj h0 h j))
  | 0 => tendsto_const_nhds
  | 1 => by
    have hd : 0 < 1 - 2*α := by
      have h1 := hi 1 le_rfl
      have h2 : (row α 1).d = 1 - 2*α := by change 1 - α - α = _; ring
      rwa [h2] at h1
    exact topE_tendsto h0 h hd ha0 ha2 ha
  | j+2 => by
    have h1 := hi.mj_tendsto h0 h ha0 ha2 ha (j+1)
    have h2 := hi.row_stable h ha ha2 (j+2)
    have hc := hi.c_pos h0 h (j+2)
    have h3 : Tendsto (fun n => cvE (kM (row (a n) (j+2)).d (row (a n) (j+2)).A)) l
        (𝓝 (cvE (kM (row α (j+2)).d (row α (j+2)).A))) :=
      repE.tendsto_kM (hi.d_pos h _).le (by unfold Step.d; linarith)
        (Eventually.of_forall fun n => row_d_nonneg (ha2 n) _) (hi.d_tendsto h ha ha2 _) h2.2.1
    exact ((isBoundedBilinearMap_apply (𝕜 := ℝ) (E := BInt) (F := BInt)).continuous.tendsto
      (_, _)).comp (h3.prodMk_nhds h1)

/-! ### Convergence of the solutions -/

theorem abs_ampl_le (a b : ℝ) : |ampl a b| ≤ 4 * π * |b| := by
  unfold ampl
  rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4*π)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

/-- A bound for the solutions near (α, b). -/
theorem bdD_le {α₀ a b B : ℝ} (h0 : 0 < α₀) (h : α₀ ≤ a) (hb : |b| ≤ B) :
    bdD a b ≤ (2 * (4 * π * B) + 1) * bdC α₀ := by
  unfold bdD
  have h1 := abs_ampl_le a b
  have h2 : 4 * π * |b| ≤ 4 * π * B := mul_le_mul_of_nonneg_left hb (by positivity)
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  exact mul_le_mul (by linarith) (bdC_anti h0 h) (bdC_pos _).le (by positivity)

/-- Along α_n → α irrational and (b_n, z_n) → (b, z) the functions l - l⁰, T, H of each row
converge in L¹ ∩ C_b. -/
theorem Inf.tendsto_all [l.NeBot] [l.IsCountablyGenerated] (hi : Inf α) (h0 : 0 < α)
    (h : α ≤ 1/2) {a b z : ι → ℝ} {b₀ z₀ : ℝ} (ha0 : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 1/2)
    (ha : Tendsto a l (𝓝 α)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) {j : ℕ}
    (hj : 1 ≤ j) : Tendsto (fun n => dev (a n) (b n) (z n) j) l (𝓝 (dev α b₀ z₀ j)) ∧
      Tendsto (fun n => tot (a n) (b n) (z n) j) l (𝓝 (tot α b₀ z₀ j)) ∧
      Tendsto (fun n => hole (a n) (b n) (z n) j) l (𝓝 (hole α b₀ z₀ j)) := by
  have hL : IsLen α ⊤ := ⟨h0, h, fun j h1 _ => hi j h1, fun J hJ => absurd hJ.symm (ENat.natCast_ne_top J)⟩
  have hlen : len α = ⊤ := hL.eq_len.symm
  set C := (2 * (4 * π * (|b₀| + 1)) + 1) * bdC (α/2) with hC
  have hbn : ∀ᶠ n in l, |b n| ≤ |b₀| + 1 :=
    hb.abs.eventually (Iic_mem_nhds (by linarith))
  have han : ∀ᶠ n in l, α/2 ≤ a n := ha.eventually (Ici_mem_nhds (by linarith))
  have hs := fun n => solC_spec (ha0 n) (ha2 n) (b n) (z n)
  have hs₀ := solC_spec h0 h b₀ z₀
  have hCn : ∀ᶠ n in l, bdD (a n) (b n) ≤ C := by
    filter_upwards [hbn, han] with n h1 h2 using bdD_le (by linarith) h2 h1
  have hC₀ : bdD α b₀ ≤ C := bdD_le (by linarith) (by linarith) (by linarith)
  have hw : ∀ n i, ‖(solC (a n) (b n) (z n)).1 i‖ ≤ bdD (a n) (b n) := by
    intro n i
    have h1 : |ampl (a n) (b n)| * bdC (a n) ≤ bdD (a n) (b n) := by
      unfold bdD
      have := bdC_pos (a n)
      nlinarith [abs_nonneg (ampl (a n) (b n))]
    by_cases hi' : 1 ≤ i ∧ (i:ℕ∞) ≤ len (a n)
    · exact (((hs n).bd i hi'.2).w_norm hi'.1 le_rfl).trans h1
    · have e : (solC (a n) (b n) (z n)).1 i = 0 := by
        rcases Nat.eq_zero_or_pos i with rfl | h2
        · exact (hs n).w0
        · exact ((hs n).out i (not_le.1 fun h3 => hi' ⟨h2, h3⟩)).1
      rw [e, norm_zero]; exact bdD_nonneg _ _
  -- the limit of the solutions is a solution
  have hA := fun t δ (hδ : (0:ℝ) < δ) => hL.approx ha (fun n => isLen_len (ha0 n) (ha2 n)) hb hz
    (w := fun n => (solC (a n) (b n) (z n)).1) (Y := fun n => (solC (a n) (b n) (z n)).2.1)
    (R := fun n => (solC (a n) (b n) (z n)).2.2) (fun n t ht => (hs n).sol t ht) (C := C)
    (hCn.mono fun n hn i => ⟨(hw n i).trans hn, ((hs n).Y_le i).trans hn, ((hs n).R_le i).trans hn⟩)
    t hδ
  obtain ⟨w', Y', R', g1, _, g3, g4, g5, _, g7⟩ := App.limit hi h0 h hA
  have hsol₀ : ∀ t, RSol α ⊤ b₀ z₀ t (solC α b₀ z₀).1 (solC α b₀ z₀).2.1 (solC α b₀ z₀).2.2 := by
    intro t
    have := hs₀.sol t (by rw [hlen]; exact le_top)
    rwa [hlen] at this
  obtain ⟨u1, _, u3⟩ := RSol.unique_inf hi h0 h g1 hsol₀ g3 (fun i => (hs₀.Y_le i).trans hC₀) g4
    fun i => (hs₀.R_le i).trans hC₀
  have hwt : ∀ i, 1 ≤ i → Tendsto (fun n => (solC (a n) (b n) (z n)).1 i) l
      (𝓝 ((solC α b₀ z₀).1 i)) := fun i h1 => by rw [← u1 i h1]; exact g5 i h1
  have hRt : ∀ i, Tendsto (fun n => (solC (a n) (b n) (z n)).2.2 i) l
      (𝓝 ((solC α b₀ z₀).2.2 i)) := fun i => by rw [← u3 i]; exact g7 i
  have hmj := hi.mj_tendsto h0 h ha0 ha2 ha j
  have hag := fun i => hi.agree h ha ha2 i
  have hjt : (j:ℕ∞) ≤ len α := by rw [hlen]; exact le_top
  refine ⟨?_, ?_, ?_⟩
  · refine BInt.tendsto_of_dom (G := fun n => |ampl (a n) (b n)| • mj (ha0 n) (ha2 n) j) ?_
      ((ampl_tendsto ha hb).abs.smul hmj)
      (Eventually.of_forall fun n x => dev_le (ha0 n) (ha2 n) (b n) (z n) j x)
    rw [dev_fn h0 h, funext fun n => dev_fn (ha0 n) (ha2 n) (b n) (z n) j]
    exact hwt j hj
  · refine BInt.tendsto_of_dom (G := fun n => mj (ha0 n) (ha2 n) j) ?_ hmj
      (Eventually.of_forall fun n x => by
        rw [abs_of_nonneg (tot_nonneg (ha0 n) (ha2 n) (b n) (z n) j x)]
        exact tot_le (ha0 n) (ha2 n) (b n) (z n) j x)
    rw [tot_fn h0 h, funext fun n => tot_fn (ha0 n) (ha2 n) (b n) (z n) j]
    -- the convolutions converge
    have hKB : Tendsto (fun n => KB (a n) (len (a n)) (solC (a n) (b n) (z n)).2.2 j) l
        (𝓝 (KB α ⊤ (solC α b₀ z₀).2.2 j)) := by
      have k1 := KB_tendsto (α := α) (N := ⊤) hRt j
      have k2 := (hi.kerDist_tendsto h0 h ha ha2 j).mul_const C
      rw [zero_mul] at k2
      have hall : ∀ᶠ n in l, ∀ i ∈ Set.Iic j, Agree (a n) α i :=
        (Filter.eventually_all_finite (Set.finite_Iic j)).2 fun i _ => hag i
      have k3 : Tendsto (fun n => KB (a n) (len (a n)) (solC (a n) (b n) (z n)).2.2 j -
          KB α ⊤ (solC (a n) (b n) (z n)).2.2 j) l (𝓝 0) := by
        refine squeeze_zero_norm' ?_ k2
        filter_upwards [hall, hCn] with n h5 h6
        have h7 : (j:ℕ∞) < len (a n) := lt_len (isLen_len (ha0 n) (ha2 n)) fun i _ h8 =>
          (h5 i h8).d_pos
        exact KB_sub_le (h5 j (Set.mem_Iic.2 le_rfl)) (fun _ => h5 (j-1) (by simp only [Set.mem_Iic]; omega)) h7
          (((hs n).R_le _).trans h6) (((hs n).R_le _).trans h6) (((hs n).R_le _).trans h6)
      have k4 := k3.add k1
      rw [zero_add] at k4
      exact k4.congr fun n => sub_add_cancel _ _
    have k5 : totB α b₀ z₀ j = inA α 1 j + (row α j).σ • KB α ⊤ (solC α b₀ z₀).2.2 j := by
      unfold totB; rw [ite_eq_left ⟨hj, hjt⟩, hlen]
    rw [k5]
    refine ((inA_tendsto ha0 h0 ha (tendsto_const_nhds (x := (1:ℝ))) j).add
      (hKB.const_smul (row α j).σ)).congr' ?_
    have hall : ∀ᶠ n in l, ∀ i ∈ Set.Iic j, Agree (a n) α i :=
      (Filter.eventually_all_finite (Set.finite_Iic j)).2 fun i _ => hag i
    filter_upwards [hall] with n h5
    have h7 : (j:ℕ∞) < len (a n) := lt_len (isLen_len (ha0 n) (ha2 n)) fun i _ h8 =>
      (h5 i h8).d_pos
    unfold totB
    rw [ite_eq_left ⟨hj, h7.le⟩, (h5 j (Set.mem_Iic.2 le_rfl)).σ]
  · refine BInt.tendsto_of_dom (G := fun n => mj (ha0 n) (ha2 n) j) ?_ hmj
      (Eventually.of_forall fun n x => by
        rw [abs_of_nonneg (hole_nonneg (ha0 n) (ha2 n) (b n) (z n) j x)]
        exact hole_le (ha0 n) (ha2 n) (b n) (z n) j x)
    rw [hole_fn h0 h, funext fun n => hole_fn (ha0 n) (ha2 n) (b n) (z n) j]
    refine ((hRt j).const_smul (row α j).σ).congr' ?_
    filter_upwards [hag j] with n h5
    rw [h5.σ]

/-- Continuity in (b, z) for an infinite table. -/
theorem Inf.continuous_all (hi : Inf α) (h0 : 0 < α) (h : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) :
    Continuous (fun p : ℝ × ℝ => dev α p.1 p.2 j) ∧ Continuous (fun p : ℝ × ℝ => tot α p.1 p.2 j) ∧
      Continuous (fun p : ℝ × ℝ => hole α p.1 p.2 j) := by
  have h1 := fun p : ℝ × ℝ => hi.tendsto_all (l := 𝓝 p) h0 h (a := fun _ => α) (fun _ => h0)
    (fun _ => h) tendsto_const_nhds (continuous_fst.tendsto p) (continuous_snd.tendsto p) hj
  exact ⟨continuous_iff_continuousAt.2 fun p => (h1 p).1,
    continuous_iff_continuousAt.2 fun p => (h1 p).2.1,
    continuous_iff_continuousAt.2 fun p => (h1 p).2.2⟩

#print axioms Inf.tendsto_all
#print axioms Inf.continuous_all
end XXZ.AnnalsGibbs.TBA.Plane
end
