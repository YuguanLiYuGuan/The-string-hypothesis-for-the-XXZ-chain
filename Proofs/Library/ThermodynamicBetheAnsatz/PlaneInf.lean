import AnnalsGibbs.ClaudeTBAPlaneZero

/-!
Limits along approximations α_n → α of an irrational angle, jointly in (b, z): the particle number
ν for z ≤ 0, the energy e and the pressure function P.  No mass is lost: for z < 0 by the uniform
tails, at z = 0 because ν ≤ 1/2 everywhere and ν = 1/2 in the limit.  The same statement with
constant α gives P_z = ν - 1/2 for every z ≤ 0 on an infinite table.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

section
variable {ι : Type*} {l : Filter ι}

/-- Convergence of all partial sums with uniformly small tails. -/
theorem tendsto_of_tail {ν : ι → ℝ} {S : ℕ → ι → ℝ} {S₀ η : ℕ → ℝ} {ν₀ : ℝ}
    (h1 : ∀ t, Tendsto (S t) l (𝓝 (S₀ t))) (h2 : ∀ t, ∀ᶠ n in l, |ν n - S t n| ≤ η t)
    (h3 : Tendsto η atTop (𝓝 0)) (h4 : Tendsto S₀ atTop (𝓝 ν₀)) : Tendsto ν l (𝓝 ν₀) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h5 := (h3.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity))).and
    (Metric.tendsto_nhds.1 h4 (ε/3) (by positivity))
  obtain ⟨t, h6, h7⟩ := h5.exists
  filter_upwards [h2 t, Metric.tendsto_nhds.1 (h1 t) (ε/3) (by positivity)] with n h8 h9
  rw [Real.dist_eq] at h7 h9 ⊢
  have e : ν n - ν₀ = (ν n - S t n) + (S t n - S₀ t) + (S₀ t - ν₀) := by ring
  rw [e]
  have h10 := abs_add_le ((ν n - S t n) + (S t n - S₀ t)) (S₀ t - ν₀)
  have h11 := abs_add_le (ν n - S t n) (S t n - S₀ t)
  linarith

/-- Convergence of all partial sums when the limit is an upper bound. -/
theorem tendsto_of_lower {ν : ι → ℝ} {S : ℕ → ι → ℝ} {S₀ : ℕ → ℝ} {ν₀ : ℝ}
    (h1 : ∀ t, Tendsto (S t) l (𝓝 (S₀ t))) (h2 : ∀ᶠ n in l, ν n ≤ ν₀)
    (h3 : ∀ᶠ n in l, ∀ t, S t n ≤ ν n) (h4 : Tendsto S₀ atTop (𝓝 ν₀)) : Tendsto ν l (𝓝 ν₀) := by
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => h2.mono fun n h => h.trans_lt hc⟩
  obtain ⟨t, ht⟩ := (h4.eventually (lt_mem_nhds hc)).exists
  filter_upwards [h3, (h1 t).eventually (lt_mem_nhds ht)] with n h5 h6
  exact h6.trans_le (h5 t)

/-- ∫ f_n g_n → ∫ f g if f_n → f in L¹ and g_n → g uniformly with g bounded. -/
theorem tendsto_pair {f : ι → BInt} {f₀ : BInt} (hf : Tendsto f l (𝓝 f₀)) {g : ι → ℝ → ℝ}
    {g₀ : ℝ → ℝ} (hc : ∀ n, Continuous (g n)) (hc₀ : Continuous g₀) {M : ℝ}
    (hM : ∀ x, |g₀ x| ≤ M) {ε : ι → ℝ} (hε : Tendsto ε l (𝓝 0))
    (h1 : ∀ᶠ n in l, ∀ x, |g n x - g₀ x| ≤ ε n) :
    Tendsto (fun n => ∫ x, (f n).fn x * g n x) l (𝓝 (∫ x, f₀.fn x * g₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf ⊢
  have h2 : Tendsto (fun n => ‖f n - f₀‖ * (M + ε n) + ε n * ‖f₀‖) l (𝓝 0) := by
    simpa using (hf.mul (hε.const_add M)).add (hε.mul_const ‖f₀‖)
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h2
  filter_upwards [h1] with n h3
  have hg : ∀ x, |g n x| ≤ M + ε n := fun x => by
    have := abs_add_le (g₀ x) (g n x - g₀ x)
    rw [add_sub_cancel] at this
    linarith [hM x, h3 x]
  have i1 := mul_bdd_int (f n).integrable ⟨(hc n).measurable, M + ε n, hg⟩
  have i2 := mul_bdd_int f₀.integrable ⟨hc₀.measurable, M, hM⟩
  rw [← integral_sub i1 i2]
  refine (norm_integral_le_integral_norm _).trans ?_
  have h4 : ∫ x, (|(f n - f₀).fn x| * (M + ε n) + ε n * |f₀.fn x|) ≤
      ‖f n - f₀‖ * (M + ε n) + ε n * ‖f₀‖ := by
    rw [integral_add ((f n - f₀).integrable.abs.mul_const _) (f₀.integrable.abs.const_mul _),
      integral_const_mul, integral_mul_const]
    refine add_le_add (mul_le_mul_of_nonneg_right (BInt.integral_abs_le _) ?_)
      (mul_le_mul_of_nonneg_left (BInt.integral_abs_le _) ?_)
    · exact (abs_nonneg _).trans (hg 0)
    · exact (abs_nonneg _).trans (h3 0)
  refine le_trans (integral_mono (i1.sub i2).norm
    (((f n - f₀).integrable.abs.mul_const _).add (f₀.integrable.abs.const_mul _)) fun x => ?_) h4
  change |(f n).fn x * g n x - f₀.fn x * g₀ x| ≤
    |(f n).fn x - f₀.fn x| * (M + ε n) + ε n * |f₀.fn x|
  have e : (f n).fn x * g n x - f₀.fn x * g₀ x =
      ((f n).fn x - f₀.fn x) * g n x + (g n x - g₀ x) * f₀.fn x := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h3 x) (abs_nonneg _)

variable {α : ℝ} {a b z : ι → ℝ} {N' : ι → ℕ∞} {b₀ z₀ : ℝ}

/-- Rows of a fixed prefix agree along an approximation and are ordinary there. -/
theorem IsLen.same (hL : IsLen α ⊤) (ha : Tendsto a l (𝓝 α)) (hN : ∀ n, IsLen (a n) (N' n))
    (j : ℕ) : ∀ᶠ n in l, (j:ℕ∞) < N' n ∧ Same (a n) (N' n) α ⊤ j := by
  have h1 : ∀ᶠ n in l, ∀ i ∈ Set.Iic j, Agree (a n) α i :=
    (Filter.eventually_all_finite (Set.finite_Iic j)).2 fun i _ =>
      hL.isInf.agree hL.le_half ha (fun n => (hN n).le_half) i
  filter_upwards [h1] with n h2
  have h3 : (j:ℕ∞) < N' n := lt_len (hN n) fun i _ hi => (h2 i hi).d_pos
  have h4 := h2 j (Set.mem_Iic.2 le_rfl)
  exact ⟨h3, h4.u, h4.v,
    ⟨fun h => absurd h h3.ne, fun h => absurd h (ENat.natCast_ne_top j)⟩,
    ⟨fun h => absurd h h4.d_pos.ne', fun h => absurd h (hL.isInf.d_pos hL.le_half j).ne'⟩⟩

theorem tendsto_spE [l.NeBot] [l.IsCountablyGenerated] (hL : IsLen α ⊤) (ha : Tendsto a l (𝓝 α))
    (hN : ∀ n, IsLen (a n) (N' n)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) (j : ℕ) :
    Tendsto (fun n => spE (N' n) (a n) (b n) (z n) j) l (𝓝 (spE ⊤ α b₀ z₀ j)) := by
  obtain ⟨h1, h2, _⟩ := hL.isInf.tendsto_all hL.pos hL.le_half (fun n => (hN n).pos)
    (fun n => (hN n).le_half) ha hb hz (j := j+1) (by omega)
  have h3 := hL.same ha hN (j+1)
  have h4 := (tendsto_rho (by omega) (h3.mono fun n h => h.2) hz h1 h2).1
  have e : spE ⊤ α b₀ z₀ j = (row α (j+1)).u * ∫ x, rhoE ⊤ α b₀ z₀ (j+1) x :=
    spc_lt (ENat.natCast_lt_top _)
  rw [e]
  refine (h4.const_mul _).congr' ?_
  filter_upwards [h3] with n h5
  have e2 : spE (N' n) (a n) (b n) (z n) j =
      (row (a n) (j+1)).u * ∫ x, rhoE (N' n) (a n) (b n) (z n) (j+1) x := spc_lt h5.1
  rw [e2, h5.2.u]

/-- The particle number converges for z ≤ 0: no mass is lost. -/
theorem tendsto_nuE [l.NeBot] [l.IsCountablyGenerated] (hL : IsLen α ⊤) (ha : Tendsto a l (𝓝 α))
    (hN : ∀ n, IsLen (a n) (N' n)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀))
    (hz' : ∀ᶠ n in l, z n ≤ 0) :
    Tendsto (fun n => nuE (N' n) (a n) (b n) (z n)) l (𝓝 (nuE ⊤ α b₀ z₀)) := by
  have hS : ∀ t, Tendsto (fun n => ∑ j ∈ Finset.range t, spE (N' n) (a n) (b n) (z n) j) l
      (𝓝 (∑ j ∈ Finset.range t, spE ⊤ α b₀ z₀ j)) := fun t =>
    tendsto_finsetSum (Finset.range t) fun j _ => tendsto_spE hL ha hN hb hz j
  have h4 : Tendsto (fun t => ∑ j ∈ Finset.range t, spE ⊤ α b₀ z₀ j) atTop (𝓝 (nuE ⊤ α b₀ z₀)) :=
    (spE_summable hL b₀ z₀).hasSum.tendsto_sum_nat
  have hz0 : z₀ ≤ 0 := le_of_tendsto hz hz'
  rcases hz0.lt_or_eq with h0 | rfl
  · obtain ⟨y, hyd⟩ : ∃ y, y = -z₀/2 := ⟨_, rfl⟩
    have hy : 0 < y := by linarith
    obtain ⟨B, hB⟩ : ∃ B, B = bdC (α/2) := ⟨_, rfl⟩
    have hB0 : 0 < B := hB ▸ bdC_pos _
    obtain ⟨D, hD⟩ : ∃ D, D = 4*π*(|b₀|+1)*B := ⟨_, rfl⟩
    have e1 : ∀ᶠ n in l, z n ≤ -y :=
      (hz.eventually (gt_mem_nhds (show z₀ < -y by linarith))).mono fun n h => h.le
    have e2 : ∀ᶠ n in l, |b n| ≤ |b₀|+1 :=
      (hb.abs.eventually (gt_mem_nhds (lt_add_one |b₀|))).mono fun n h => h.le
    have e3 : ∀ᶠ n in l, bdC (a n) ≤ B :=
      (ha.eventually (lt_mem_nhds (half_lt_self hL.pos))).mono fun n h => by
        rw [hB]; exact bdC_anti (half_pos hL.pos) h.le
    refine tendsto_of_tail (η := fun t => Real.exp D * B / (1 - Real.exp (-y)) * tailB α y t)
      hS (fun t => ?_) (by simpa using (tailB_tendsto hL hy).const_mul _) h4
    filter_upwards [e1, e2, e3, hL.same ha hN t] with n a1 a2 a3 a4
    have hDn : ∀ j, ‖dev (a n) (b n) (z n) j‖ ≤ D := fun j => by
      refine (dev_norm (hN n).pos (hN n).le_half _ _ j).trans ?_
      have s1 : Real.sin (π * a n) ≤ 1 := Real.sin_le_one _
      have s0 : 0 ≤ Real.sin (π * a n) := Real.sin_nonneg_of_nonneg_of_le_pi
        (mul_nonneg Real.pi_pos.le (hN n).pos.le) (by nlinarith [Real.pi_pos, (hN n).le_half])
      have hp := Real.pi_pos
      rw [hD]
      refine mul_le_mul ?_ a3 (bdC_pos _).le (by positivity)
      calc 4 * π * Real.sin (π * a n) * |b n| ≤ 4 * π * 1 * (|b₀|+1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left s1 (by positivity)) a2 (abs_nonneg _)
              (by positivity)
        _ = _ := by ring
    have h5 := nu_tail (hN n) hy a1 hDn a3 t
    have e : tailB (a n) y t = tailB α y t := by unfold tailB; rw [a4.2.v]
    rw [e] at h5
    rw [abs_le]
    constructor <;> linarith [h5.1, h5.2]
  · rw [nuE_zero hL b₀] at h4 ⊢
    refine tendsto_of_lower hS ?_ ?_ h4
    · filter_upwards [hz'] with n h
      exact nuE_le (hN n) (b n) h
    · exact Eventually.of_forall fun n t => (spE_summable (hN n) _ _).sum_le_tsum _
        fun j _ => spE_nonneg (hN n) _ _ j

/-! ### Pressure function and energy -/

/-- The uniform distance of two kernels K_c. -/
theorem KK_dist {c c' : ℝ} (h0 : 0 < c) (h1 : c < 1) (h0' : 0 < c') (h1' : c' < 1) (x : ℝ) :
    |KK c x - KK c' x| ≤ |Real.sin (π*c) - Real.sin (π*c')| / (1 + Real.cos (π*c)) +
      |Real.cos (π*c) - Real.cos (π*c')| / ((1 + Real.cos (π*c)) * (1 + Real.cos (π*c'))) := by
  have p1 := KK_den_pos h0 h1 x
  have p2 := KK_den_pos h0' h1' x
  have q1 := KK_den_pos h0 h1 0
  have q2 := KK_den_pos h0' h1' 0
  rw [Real.cosh_zero] at q1 q2
  have hc := Real.one_le_cosh x
  have hs : |Real.sin (π*c')| ≤ 1 := Real.abs_sin_le_one _
  have h2p : 1 ≤ 2*π := by linarith [Real.two_le_pi]
  unfold KK
  generalize Real.cosh x = C at *
  generalize Real.sin (π*c) = S at *
  generalize Real.sin (π*c') = S' at *
  generalize Real.cos (π*c) = k at *
  generalize Real.cos (π*c') = k' at *
  have hp := Real.pi_pos
  have e : S / (2*π*(C+k)) - S' / (2*π*(C+k')) =
      ((S - S') / (C+k) + S' * (k' - k) / ((C+k)*(C+k'))) / (2*π) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < 2*π)]
  refine (div_le_self (abs_nonneg _) h2p).trans ((abs_add_le _ _).trans (add_le_add ?_ ?_))
  · rw [abs_div, abs_of_pos p1]
    exact div_le_div_of_nonneg_left (abs_nonneg _) q1 (by linarith)
  · rw [abs_div, abs_mul, abs_of_pos (mul_pos p1 p2), abs_sub_comm k k']
    refine div_le_div₀ (abs_nonneg _) ?_ (mul_pos q1 q2) (mul_le_mul (by linarith) (by linarith) q2.le p1.le)
    exact mul_le_of_le_one_left (abs_nonneg _) hs

theorem tendsto_eStar [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (ha0 : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) :
    Tendsto (fun n => eStar (a n)) l (𝓝 (eStar α)) := by
  have h1 : Tendsto (fun n => π * (1 - a n)) l (𝓝 (π * (1 - α))) := (ha.const_sub 1).const_mul π
  have hs : Tendsto (fun n => Real.sin (π * (1 - a n))) l (𝓝 (Real.sin (π * (1 - α)))) :=
    (Real.continuous_sin.tendsto _).comp h1
  have hk : Tendsto (fun n => Real.cos (π * (1 - a n))) l (𝓝 (Real.cos (π * (1 - α)))) :=
    (Real.continuous_cos.tendsto _).comp h1
  have hq := KK_den_pos (show 0 < 1 - α by linarith) (show 1 - α < 1 by linarith) 0
  rw [Real.cosh_zero] at hq
  have hε : Tendsto (fun n => |Real.sin (π*(1 - a n)) - Real.sin (π*(1-α))| /
      (1 + Real.cos (π*(1 - a n))) + |Real.cos (π*(1 - a n)) - Real.cos (π*(1-α))| /
        ((1 + Real.cos (π*(1 - a n))) * (1 + Real.cos (π*(1-α))))) l (𝓝 0) := by
    have t1 := (hs.sub_const (Real.sin (π * (1 - α)))).abs.div (hk.const_add 1) hq.ne'
    have t2 := (hk.sub_const (Real.cos (π * (1 - α)))).abs.div
      ((hk.const_add 1).mul_const (1 + Real.cos (π*(1-α)))) (mul_pos hq hq).ne'
    have t3 := t1.add t2
    simpa using t3
  have h2 := tendsto_pair (srcE_tendsto ha0 h0 ha) (g := fun n => KK (1 - a n)) (g₀ := KK (1-α))
    (fun n => continuous_KK (by linarith [ha2 n]) (by linarith [ha0 n]))
    (continuous_KK (by linarith) (by linarith)) (M := KK (1-α) 0)
    (fun x => by
      rw [abs_of_pos (KK_pos (by linarith) (by linarith) x)]
      exact KK_le (by linarith) (by linarith) x) hε
    (Eventually.of_forall fun n x => KK_dist (by linarith [ha2 n]) (by linarith [ha0 n])
      (by linarith) (by linarith) x)
  unfold eStar
  simp only [conv_zero]
  exact (((Real.continuous_sin.tendsto _).comp (ha.const_mul π)).const_mul (4*π)).mul h2

/-- The energy converges, for every field. -/
theorem tendsto_enE [l.NeBot] [l.IsCountablyGenerated] (hL : IsLen α ⊤) (ha : Tendsto a l (𝓝 α))
    (hN : ∀ n, IsLen (a n) (N' n)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun n => enE (N' n) (a n) (b n) (z n)) l (𝓝 (enE ⊤ α b₀ z₀)) := by
  have ha0 := fun n => (hN n).pos
  have ha2 := fun n => (hN n).le_half
  have h3 := (hL.isInf.tendsto_all hL.pos hL.le_half ha0 ha2 ha hb hz le_rfl).2.2
  have h2 := tendsto_pair (srcE_tendsto ha0 hL.pos ha)
    (g := fun n => (hole (a n) (b n) (z n) 1).fn) (g₀ := (hole α b₀ z₀ 1).fn)
    (fun n => map_continuous _) (map_continuous _) (M := ‖hole α b₀ z₀ 1‖)
    (fun x => BInt.abs_le_norm _ x) (tendsto_iff_norm_sub_tendsto_zero.1 h3)
    (Eventually.of_forall fun n x => (hole (a n) (b n) (z n) 1 - hole α b₀ z₀ 1).abs_le_norm x)
  have h1 := tendsto_eStar hL.pos hL.le_half ha0 ha2 ha
  rw [enE_eq hL, funext fun n => enE_eq (hN n) (b n) (z n)]
  simp only [conv_zero]
  exact h1.sub ((((Real.continuous_sin.tendsto _).comp (ha.const_mul π)).const_mul (4*π)).mul h2)

/-- The pressure function converges, for every field. -/
theorem tendsto_Pr [l.NeBot] [l.IsCountablyGenerated] (hL : IsLen α ⊤) (ha : Tendsto a l (𝓝 α))
    (hN : ∀ n, IsLen (a n) (N' n)) (hb : Tendsto b l (𝓝 b₀)) (hz : Tendsto z l (𝓝 z₀)) :
    Tendsto (fun n => Pr (a n) (b n) (z n)) l (𝓝 (Pr α b₀ z₀)) := by
  have ha0 := fun n => (hN n).pos
  have ha2 := fun n => (hN n).le_half
  have h3 := (hL.isInf.tendsto_all hL.pos hL.le_half ha0 ha2 ha hb hz le_rfl).1
  have h2 := tendsto_pair (srcE_tendsto ha0 hL.pos ha)
    (g := fun n => hE (a n) (b n) (z n) 1) (g₀ := hE α b₀ z₀ 1)
    (fun n => map_continuous _) (map_continuous _) (M := ‖hE α b₀ z₀ 1‖)
    (fun x => (hE α b₀ z₀ 1).norm_coe_le_norm x) (fillDist_tendsto le_rfl hz h3) (by
      filter_upwards [hL.same ha hN 1] with n h4 x
      have d1 : (row α 1).d ≠ 0 := (hL.d_pos 1 le_rfl (ENat.natCast_lt_top 1)).ne'
      have d2 : (row (a n) 1).d ≠ 0 := fun h => d1 (h4.2.d.1 h)
      rw [hE_apply _ _ _ le_rfl, hE_apply _ _ _ le_rfl]
      unfold hP
      rw [ite_eq_right d1, ite_eq_right d2]
      refine (soft_lipschitz _ _).trans ?_
      rw [lE_apply, lE_apply, h4.2.lP0]
      have h5 : |(dev (a n) (b n) (z n) 1).fn x - (dev α b₀ z₀ 1).fn x| ≤
        ‖dev (a n) (b n) (z n) 1 - dev α b₀ z₀ 1‖ := (dev (a n) (b n) (z n) 1 - dev α b₀ z₀ 1).abs_le_norm x
      have h6 := abs_add_le (lP0 α (z n) 1 - lP0 α z₀ 1)
        ((dev (a n) (b n) (z n) 1).fn x - (dev α b₀ z₀ 1).fn x)
      have h7 := abs_nonneg ((row α 1).gam (z n) - (row α 1).gam z₀)
      have e : lP0 α (z n) 1 + (dev (a n) (b n) (z n) 1).fn x - (lP0 α z₀ 1 + (dev α b₀ z₀ 1).fn x) =
        (lP0 α (z n) 1 - lP0 α z₀ 1) + ((dev (a n) (b n) (z n) 1).fn x - (dev α b₀ z₀ 1).fn x) := by
          ring
      rw [e]
      unfold fillDist
      linarith)
  have h1 := tendsto_eStar hL.pos hL.le_half ha0 ha2 ha
  rw [Pr_eq, funext fun n => Pr_eq (a n) (b n) (z n)]
  simp only [conv_zero]
  exact h2.sub (hb.mul h1)

end

/-! ### The field derivative on an infinite table -/

/-- ν - 1/2 = P_z on an infinite table for z ≤ 0. -/
theorem hasDerivAt_Pr_z_inf {α : ℝ} (hL : IsLen α ⊤) (b : ℝ) {z : ℝ} (hz : z ≤ 0) :
    HasDerivAt (fun z => Pr α b z) (nuE ⊤ α b z - 1/2) z := by
  rcases hz.lt_or_eq with h0 | rfl
  · have h1 : ContinuousAt (fun z => nuE ⊤ α b z - 1/2) z := by
      refine Tendsto.sub_const ?_ _
      exact tendsto_nuE (N' := fun _ : ℝ => ⊤) (a := fun _ => α) (b := fun _ => b) (z := fun x => x)
        hL tendsto_const_nhds (fun _ => hL) tendsto_const_nhds tendsto_id
        (Filter.Eventually.mono (gt_mem_nhds h0) fun _ h => h.le)
    have h4 : ∀ᶠ x in 𝓝 z, Pr α b z + (nuE ⊤ α b z - 1/2) * (x - z) ≤ Pr α b x ∧
        Pr α b x + (nuE ⊤ α b x - 1/2) * (z - x) ≤ Pr α b z := by
      filter_upwards [gt_mem_nhds h0] with x hx
      have h2 := Pr_subgradient hL b z b x fun _ => hz
      have h3 := Pr_subgradient hL b x b z fun _ => hx.le
      constructor <;> linarith
    exact hasDerivAt_of_subgradient (f := fun z => Pr α b z) (g := fun z => nuE ⊤ α b z - 1/2) h4 h1
  · obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun z => if z ≤ 0 then nuE ⊤ α b z - 1/2 else
      1/2 - nuE ⊤ α b (-z) := ⟨_, rfl⟩
    have g1 : ∀ x, x ≤ 0 → g x = nuE ⊤ α b x - 1/2 := fun x hx => by
      rw [hg]; exact ite_eq_left hx
    have g2 : ∀ x, 0 < x → g x = 1/2 - nuE ⊤ α b (-x) := fun x hx => by
      rw [hg]; exact ite_eq_right (not_le.2 hx)
    have g0 : g 0 = 0 := by rw [g1 0 le_rfl, nuE_zero hL, sub_self]
    have hν := nuE_zero hL b
    have h1 : Tendsto (fun x : ℝ => |nuE ⊤ α b (-|x|) - 1/2|) (𝓝 0) (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => -|x|) (𝓝 0) (𝓝 0) := by
        have h : Tendsto (fun x : ℝ => -|x|) (𝓝 0) (𝓝 (-|(0:ℝ)|)) :=
          (continuous_abs.neg).tendsto 0
        rwa [abs_zero, neg_zero] at h
      have h3 := tendsto_nuE (N' := fun _ : ℝ => ⊤) (a := fun _ => α) (b := fun _ => b) hL
        tendsto_const_nhds (fun _ => hL) tendsto_const_nhds h2
        (Eventually.of_forall fun x => neg_nonpos.2 (abs_nonneg x))
      rw [hν] at h3
      simpa using (h3.sub_const (1/2)).abs
    have hc : ContinuousAt g 0 := by
      unfold ContinuousAt
      rw [g0]
      refine squeeze_zero_norm (fun x => ?_) h1
      rw [Real.norm_eq_abs]
      rcases le_or_gt x 0 with hx | hx
      · rw [g1 x hx, abs_of_nonpos hx, neg_neg]
      · rw [g2 x hx, abs_of_pos hx, abs_sub_comm]
    have key : ∀ x, Pr α b 0 + g 0 * (x - 0) ≤ Pr α b x ∧ Pr α b x + g x * (0 - x) ≤ Pr α b 0 := by
      intro x
      rw [g0]
      rcases le_or_gt x 0 with hx | hx
      · have h2 := Pr_subgradient hL b 0 b x fun _ => le_rfl
        have h3 := Pr_subgradient hL b x b 0 fun _ => hx
        rw [hν] at h2
        rw [g1 x hx]
        constructor <;> linarith
      · have h2 := Pr_subgradient hL b 0 b (-x) fun _ => le_rfl
        have h3 := Pr_subgradient hL b (-x) b 0 fun _ => by linarith
        rw [hν] at h2
        rw [g2 x hx, ← Pr_neg hL b x]
        constructor <;> linarith
    have h5 := hasDerivAt_of_subgradient (f := fun z => Pr α b z) (g := g)
      (Eventually.of_forall key) hc
    rwa [g1 0 le_rfl] at h5

#print axioms tendsto_nuE
#print axioms tendsto_enE
#print axioms tendsto_Pr
#print axioms hasDerivAt_Pr_z_inf
end XXZ.AnnalsGibbs.TBA.Plane
end
