import AnnalsGibbs.ClaudeTBAPlaneSol

/-!
Continuity of the kernels s_c, κ_{y,x} = C_y/C_x and 𝒟_{c,d} in their parameters.  The masses
are constant, so pointwise convergence of the densities gives convergence in L¹ (Scheffé), hence
in the operator norm on C_b and on L¹ ∩ C_b.  Dominated convergence in L¹ ∩ C_b.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

variable {ι : Type*} {l : Filter ι}

/-! ### Scheffé's lemma and the operator norm -/

theorem Den.pos_part {f g : ℝ → ℝ} (hf : Den f) (hg : Den g) : Den fun x => max (f x - g x) 0 where
  cont := (hf.cont.sub hg.cont).max continuous_const
  int := (hf.int.sub hg.int).pos_part
  nonneg _ := le_max_right _ _
  bdd := by
    obtain ⟨C, hC⟩ := hf.bdd
    refine ⟨C, fun x => ?_⟩
    have h1 := hC x
    have h2 := hg.nonneg x
    have h3 := hf.nonneg x
    first
      | exact max_le (by linarith) (by linarith)
      | (rw [abs_of_nonneg (le_max_right _ _)]; rw [abs_of_nonneg h3] at h1
         exact max_le (by linarith) (by linarith))

theorem integral_abs_sub_eq {f g : ℝ → ℝ} (hf : Den f) (hg : Den g) :
    ∫ x, |f x - g x| = (∫ x, max (f x - g x) 0) + ∫ x, max (g x - f x) 0 := by
  rw [← integral_add (hf.pos_part hg).int (hg.pos_part hf).int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  change |f x - g x| = max (f x - g x) 0 + max (g x - f x) 0
  rcases le_total (f x) (g x) with h | h
  · rw [max_eq_right (by linarith), max_eq_left (by linarith), abs_of_nonpos (by linarith)]; ring
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Densities of equal mass that converge pointwise converge in L¹. -/
theorem tendsto_integral_abs [l.IsCountablyGenerated] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in l, Den (f n)) (hg : Den g) (hm : ∀ᶠ n in l, ∫ x, f n x = ∫ x, g x)
    (hlim : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    Tendsto (fun n => ∫ x, |f n x - g x|) l (𝓝 0) := by
  have h1 : Tendsto (fun n => ∫ x, max (g x - f n x) 0) l (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence g ?_ ?_ hg.int
      (Eventually.of_forall fun x => ?_)
    · filter_upwards [hf] with n hn using (hg.pos_part hn).int.aestronglyMeasurable
    · filter_upwards [hf] with n hn
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hn.nonneg x]) (hg.nonneg x)
    · have := ((tendsto_const_nhds (x := g x)).sub (hlim x)).max (tendsto_const_nhds (x := (0:ℝ)))
      simpa using this
  rw [integral_zero] at h1
  have h2 := h1.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr' ?_
  filter_upwards [hf, hm] with n hn hmn
  rw [integral_abs_sub_eq hn hg]
  have h3 : (∫ x, max (f n x - g x) 0) - ∫ x, max (g x - f n x) 0 =
      (∫ x, f n x) - ∫ x, g x := by
    rw [← integral_sub (hn.pos_part hg).int (hg.pos_part hn).int, ← integral_sub hn.int hg.int]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change max (f n x - g x) 0 - max (g x - f n x) 0 = f n x - g x
    rcases le_total (f n x) (g x) with h | h
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  linarith

section Rep
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] (ρ : Rep E)

theorem Rep.cv_sub_le {ν ν' : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure ν'] {f g : ℝ → ℝ}
    (hf : Den f) (hg : Den g) (hν : ν = dens f) (hν' : ν' = dens g) :
    ‖ρ.cv ν - ρ.cv ν'‖ ≤ ∫ x, |f x - g x| := by
  have h1 := hf.pos_part hg
  have h2 := hg.pos_part hf
  haveI := h1.finite
  haveI := h2.finite
  have e : ν + dens (fun x => max (g x - f x) 0) = ν' + dens (fun x => max (f x - g x) 0) := by
    rw [hν, hν', ← dens_add hf h2, ← dens_add hg h1]
    congr 1
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
  have e2 : ρ.cv ν + ρ.cv (dens fun x => max (g x - f x) 0) =
      ρ.cv ν' + ρ.cv (dens fun x => max (f x - g x) 0) := by
    rw [← ρ.cv_add, ← ρ.cv_add]; exact ρ.cv_congr e
  have e3 : ρ.cv ν - ρ.cv ν' = ρ.cv (dens fun x => max (f x - g x) 0) -
      ρ.cv (dens fun x => max (g x - f x) 0) := by
    rw [sub_eq_sub_iff_add_eq_add, e2, add_comm]
  rw [e3, integral_abs_sub_eq hf hg, ← dens_real h1, ← dens_real h2]
  exact (norm_sub_le (ρ.cv (dens fun x => max (f x - g x) 0))
    (ρ.cv (dens fun x => max (g x - f x) 0))).trans (add_le_add (ρ.cv_norm _) (ρ.cv_norm _))

theorem Rep.tendsto_cv [l.IsCountablyGenerated] {ν : ι → Measure ℝ}
    [∀ n, IsFiniteMeasure (ν n)] {ν' : Measure ℝ} [IsFiniteMeasure ν'] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ᶠ n in l, Den (f n)) (hν : ∀ᶠ n in l, ν n = dens (f n)) (hg : Den g)
    (hν' : ν' = dens g) (hm : ∀ᶠ n in l, ∫ x, f n x = ∫ x, g x)
    (hlim : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    Tendsto (fun n => ρ.cv (ν n)) l (𝓝 (ρ.cv ν')) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
    (tendsto_integral_abs hf hg hm hlim)
  filter_upwards [hf, hν] with n h1 h2 using ρ.cv_sub_le h1 hg h2 hν'

end Rep

/-! ### The kernels -/

theorem tendsto_sP {c : ι → ℝ} {c₀ : ℝ} (hc : 0 < c₀) (h : Tendsto c l (𝓝 c₀)) (x : ℝ) :
    Tendsto (fun n => sP (c n) x) l (𝓝 (sP c₀ x)) := by
  have h1 : Tendsto (fun n => 1 / (4 * π * c n)) l (𝓝 (1 / (4 * π * c₀))) :=
    tendsto_const_nhds.div (h.const_mul _) (by positivity)
  have h2 : Tendsto (fun n => x / (2 * c n)) l (𝓝 (x / (2 * c₀))) :=
    tendsto_const_nhds.div (h.const_mul _) (by positivity)
  exact h1.mul (((Real.continuous_cosh.tendsto _).comp h2).inv₀ (Real.cosh_pos _).ne')

theorem tendsto_kap {y x : ι → ℝ} {y₀ x₀ : ℝ} (hy : 0 ≤ y₀) (hx : y₀ < x₀) (h1 : Tendsto y l (𝓝 y₀))
    (h2 : Tendsto x l (𝓝 x₀)) (w : ℝ) :
    Tendsto (fun n => kap (y n) (x n) w) l (𝓝 (kap y₀ x₀ w)) := by
  have hx0 : 0 < x₀ := hy.trans_lt hx
  have hcos := cos_angle_pos hy hx
  have a1 : Tendsto (fun n => Real.cos (π * y n / (2 * x n))) l (𝓝 (Real.cos (π * y₀ / (2*x₀)))) :=
    (Real.continuous_cos.tendsto _).comp
      ((h1.const_mul _).div (h2.const_mul _) (by positivity))
  have a2 : Tendsto (fun n => w / (2 * x n)) l (𝓝 (w / (2*x₀))) :=
    tendsto_const_nhds.div (h2.const_mul _) (by positivity)
  have a3 := (Real.continuous_cosh.tendsto _).comp a2
  have a4 := (Real.continuous_sinh.tendsto _).comp a2
  exact (a1.mul a3).div ((h2.const_mul _).mul ((a4.pow 2).add (a1.pow 2))) (by positivity)

section Rep
variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [HasSolidNorm E] [IsOrderedAddMonoid E]
  [NormedSpace ℝ E] (ρ : Rep E) [l.IsCountablyGenerated]

theorem Rep.tendsto_sM {c : ι → ℝ} {c₀ : ℝ} (hc : 0 < c₀) (h : Tendsto c l (𝓝 c₀)) :
    Tendsto (fun n => ρ.cv (sM (c n))) l (𝓝 (ρ.cv (sM c₀))) := by
  have hp : ∀ᶠ n in l, 0 < c n := h.eventually (Ioi_mem_nhds hc)
  exact ρ.tendsto_cv (hp.mono fun n hn => den_sP hn) (hp.mono fun n hn => sM_of hn) (den_sP hc)
    (sM_of hc) (hp.mono fun n hn => by rw [integral_sP hn, integral_sP hc]) (tendsto_sP hc h)

theorem Rep.tendsto_kM {y x : ι → ℝ} {y₀ x₀ : ℝ} (hy : 0 ≤ y₀) (hx : y₀ < x₀)
    (h0 : ∀ᶠ n in l, 0 ≤ y n) (h1 : Tendsto y l (𝓝 y₀)) (h2 : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun n => ρ.cv (kM (y n) (x n))) l (𝓝 (ρ.cv (kM y₀ x₀))) := by
  have hp : ∀ᶠ n in l, 0 ≤ y n ∧ y n < x n := h0.and (h1.eventually_lt h2 hx)
  exact ρ.tendsto_cv (hp.mono fun n hn => den_kap hn.1 hn.2) (hp.mono fun n hn => kM_of hn.1 hn.2)
    (den_kap hy hx) (kM_of hy hx)
    (hp.mono fun n hn => by rw [integral_kap hn.1 hn.2, integral_kap hy hx])
    (tendsto_kap hy hx h1 h2)

theorem Rep.tendsto_dM {c d : ι → ℝ} {c₀ d₀ : ℝ} (hc : 0 < c₀) (hd : 0 < d₀)
    (h1 : Tendsto c l (𝓝 c₀)) (h2 : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun n => ρ.cv (dM (c n) (d n))) l (𝓝 (ρ.cv (dM c₀ d₀))) := by
  have e : ∀ c d : ℝ, ρ.cv (dM c d) = ρ.cv (sM (min c d)) * ρ.cv (kM |c - d| (max c d)) :=
    fun c d => ρ.cv_conv _ _
  have h3 := max_parts hc hd
  rw [e, funext fun n => e (c n) (d n)]
  exact (ρ.tendsto_sM (lt_min hc hd) (h1.min h2)).mul (ρ.tendsto_kM h3.2.1 h3.2.2
    (Eventually.of_forall fun n => abs_nonneg _) (h1.sub h2).abs (h1.max h2))

end Rep

/-! ### The source in the supremum norm -/

theorem abs_le_cosh (v : ℝ) : |v| ≤ Real.cosh v := by
  have h1 : |v| ≤ Real.sinh |v| := Real.self_le_sinh_iff.2 (abs_nonneg v)
  have h2 : Real.sinh |v| ≤ Real.cosh |v| := (Real.sinh_lt_cosh _).le
  rw [Real.cosh_abs] at h2
  exact h1.trans h2

theorem sP_lipschitz (c c' x : ℝ) : |sP c x - sP c' x| ≤ |c⁻¹ - c'⁻¹| := by
  set G : ℝ → ℝ := fun r => 1 / (4*π) * (r * (Real.cosh (x/2 * r))⁻¹) with hG
  have e : ∀ c, sP c x = G c⁻¹ := by
    intro c
    have a1 : x / (2*c) = x/2 * c⁻¹ := by rw [div_mul_eq_div_div, div_eq_mul_inv]
    have a2 : 1 / (4*π*c) = 1/(4*π) * c⁻¹ := by rw [one_div, mul_inv, one_div]
    unfold sP
    rw [hG, a1, a2]; ring
  have hd : ∀ r, HasDerivAt G (1/(4*π) * ((Real.cosh (x/2*r))⁻¹ -
      (x/2*r) * Real.sinh (x/2*r) / Real.cosh (x/2*r) ^ 2)) r := by
    intro r
    have h1 : HasDerivAt (fun r => x/2 * r) (x/2) r := by
      simpa using (hasDerivAt_id r).const_mul (x/2)
    have h2 := (h1.cosh).inv (Real.cosh_pos _).ne'
    have h3 := ((hasDerivAt_id r).mul h2).const_mul (1/(4*π))
    refine h3.congr_deriv ?_
    simp only [id, Pi.inv_apply]
    ring
  have hb : ∀ r, ‖1/(4*π) * ((Real.cosh (x/2*r))⁻¹ -
      (x/2*r) * Real.sinh (x/2*r) / Real.cosh (x/2*r) ^ 2)‖ ≤ 1 := by
    intro r
    generalize x/2*r = v
    have hc := Real.cosh_pos v
    have h1 := Real.one_le_cosh v
    have h2 : |(Real.cosh v)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ h1
    have h3 : |v * Real.sinh v / Real.cosh v ^ 2| ≤ 1 := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < Real.cosh v ^ 2),
        div_le_one (by positivity), sq]
      have h6 : |Real.sinh v| ≤ Real.cosh v := abs_le.2
        ⟨by linarith [Real.cosh_add_sinh v, Real.exp_pos v], (Real.sinh_lt_cosh v).le⟩
      exact mul_le_mul (abs_le_cosh v) h6 (abs_nonneg _) hc.le
    have h4 : |(Real.cosh v)⁻¹ - v * Real.sinh v / Real.cosh v ^ 2| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    have h5 : (1:ℝ)/(4*π) ≤ 1/2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [Real.two_le_pi]
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1/(4*π))]
    calc _ ≤ 1/2 * 2 := mul_le_mul h5 h4 (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := univ) (x := c'⁻¹) (y := c⁻¹)
    (C := 1) (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => hb r) convex_univ trivial trivial
  rw [e, e]
  rwa [one_mul] at h

theorem srcE_tendsto [l.IsCountablyGenerated] {a : ι → ℝ} {α : ℝ} (ha : ∀ n, 0 < a n) (hα : 0 < α)
    (h : Tendsto a l (𝓝 α)) : Tendsto (fun n => srcE (ha n)) l (𝓝 (srcE hα)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun n => |(a n)⁻¹ - α⁻¹|) l (𝓝 0) := by
    have := ((h.inv₀ hα.ne').sub_const α⁻¹).abs
    simpa using this
  have h2 : Tendsto (fun n => ∫ x, |sP (a n) x - sP α x|) l (𝓝 0) :=
    tendsto_integral_abs (Eventually.of_forall fun n => den_sP (ha n)) (den_sP hα)
      (Eventually.of_forall fun n => by rw [integral_sP (ha n), integral_sP hα]) (tendsto_sP hα h)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h3
  have h4 : 0 ≤ ∫ x, |sP (a n) x - sP α x| := integral_nonneg fun x => abs_nonneg _
  refine BInt.norm_le ?_ ?_
  · refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x => ?_
    exact (sP_lipschitz (a n) α x).trans (le_add_of_nonneg_right h4)
  · exact le_add_of_nonneg_left (abs_nonneg _)

/-! ### Dominated convergence in L¹ ∩ C_b -/

/-- Uniform convergence together with majorants that converge in L¹ gives convergence in
L¹ ∩ C_b. -/
theorem BInt.tendsto_of_dom [l.IsCountablyGenerated] [l.NeBot] {F G : ι → BInt} {f g : BInt}
    (hF : Tendsto (fun n => (F n).fn) l (𝓝 f.fn)) (hG : Tendsto G l (𝓝 g))
    (hb : ∀ᶠ n in l, ∀ x, |(F n).fn x| ≤ (G n).fn x) : Tendsto F l (𝓝 f) := by
  have hev : ∀ x, Tendsto (fun n => (F n).fn x) l (𝓝 (f.fn x)) := fun x =>
    ((evalCLM ℝ x).continuous.tendsto _).comp hF
  have hevG : ∀ x, Tendsto (fun n => (G n).fn x) l (𝓝 (g.fn x)) := fun x =>
    ((ev x).continuous.tendsto _).comp hG
  have hfg : ∀ x, |f.fn x| ≤ g.fn x := fun x =>
    le_of_tendsto_of_tendsto (hev x).abs (hevG x) (hb.mono fun n hn => hn x)
  have hg0 : ∀ x, 0 ≤ g.fn x := fun x => (abs_nonneg _).trans (hfg x)
  have hi1 : ∀ n, Integrable fun x => |(F n).fn x - f.fn x| := fun n =>
    ((F n).integrable.sub f.integrable).abs
  have hi2 : Integrable fun x => 2 * g.fn x := g.integrable.const_mul 2
  have hmin : Tendsto (fun n => ∫ x, min |(F n).fn x - f.fn x| (2 * g.fn x)) l (𝓝 0) := by
    have h1 : Tendsto (fun n => ∫ x, min |(F n).fn x - f.fn x| (2 * g.fn x)) l
        (𝓝 (∫ _ : ℝ, (0:ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * g.fn x) ?_ ?_ hi2
        (Eventually.of_forall fun x => ?_)
      · exact Eventually.of_forall fun n => ((hi1 n).inf hi2).aestronglyMeasurable
      · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (le_min (abs_nonneg _) (by linarith [hg0 x]))]
        exact min_le_right _ _
      · have h2 := (((hev x).sub_const (f.fn x)).abs).min (tendsto_const_nhds (x := 2 * g.fn x))
        rw [sub_self, abs_zero, min_eq_left (by linarith [hg0 x])] at h2
        exact h2
    rwa [integral_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero] at hF hG ⊢
  have h3 := hF.add (hmin.add hG)
  rw [add_zero, add_zero] at h3
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ h3
  filter_upwards [hb] with n hn
  have h4 : 0 ≤ ∫ x, min |(F n).fn x - f.fn x| (2 * g.fn x) :=
    integral_nonneg fun x => le_min (abs_nonneg _) (by have := hg0 x; positivity)
  refine BInt.norm_le ?_ ?_
  · have h5 := norm_nonneg (G n - g)
    change ‖(F n).fn - f.fn‖ ≤ _
    linarith
  · have h5 : ∫ x, |(F n - f).fn x| ≤ (∫ x, min |(F n).fn x - f.fn x| (2 * g.fn x)) +
        ∫ x, |(G n - g).fn x| := by
      have e := integral_add ((hi1 n).inf hi2) (G n - g).integrable.abs
      refine le_trans ?_ e.le
      refine integral_mono (hi1 n) (((hi1 n).inf hi2).add (G n - g).integrable.abs) fun x => ?_
      change |(F n).fn x - f.fn x| ≤ min |(F n).fn x - f.fn x| (2 * g.fn x) + |(G n).fn x - g.fn x|
      have a1 := hn x
      have a2 := hfg x
      have a3 := abs_sub ((F n).fn x) (f.fn x)
      have a4 := le_abs_self ((G n).fn x - g.fn x)
      rcases le_total |(F n).fn x - f.fn x| (2 * g.fn x) with h | h
      · rw [min_eq_left h]; exact le_add_of_nonneg_right (abs_nonneg _)
      · rw [min_eq_right h]; linarith
    have h6 := (G n - g).integral_abs_le
    have h7 := norm_nonneg ((F n).fn - f.fn)
    linarith

#print axioms Rep.tendsto_dM
#print axioms srcE_tendsto
#print axioms BInt.tendsto_of_dom
end XXZ.AnnalsGibbs.TBA.Plane
end
