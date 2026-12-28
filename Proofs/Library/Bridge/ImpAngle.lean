import Bridge.ImpDisc
import Bridge.ImpUniform

/-!
The functions Z_d(y, b, z) of (6.7) are continuous in the anisotropy, for all real b.

`Dom d` is the set of the pairs (t, y) with sin t ≠ 0 and g_d(y) ≠ 0 at η = it.  The generators J_R and J_R^d defined after
(6.6) are continuous in (t, y) there (`ordinaryJ_cont`, `J_cont`).  Hence the derivatives of b ↦ Z_d(y, b) at b = 0, which are
those of a finite ring, are continuous in (t, y) (`jets_near`).  About each real b the functions extend to one disc with one
bound for all (t, y) near a given pair (`ratio_near`).  So Z_d and its derivatives in b are continuous in (t, y) at every real b
(`Z_angle`).  This is the local uniformity in the anisotropy that is used in 13c_distinct.tex:124-127 for the passage from
rational to irrational angles.
-/

noncomputable section
open Filter Set Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
open Distinct.ColumnTrace Distinct.ColumnTrace.Charge
open Distinct (gFactor Good phi)
open Step61.Site.Fusion.Spin (slot)

/-! ### The local operators as functions of the anisotropy and the rapidity -/

/-- The matrix elements before the division by g_d. -/
theorem ordered_cont {X : Type*} [TopologicalSpace X] {η : X → ℂ} (hη : Continuous η) {s : X → Bool → ℂ}
    (hs : ∀ i, Continuous fun p => s p i) (m k : ℕ) (u : Bool → Bool) (l : List Bool) : ∀ (j : ℕ) (x : Bool → Bool),
    Continuous fun p => ordered Complex.sinh m (η p) (s p) l (slot k (Pi.single u 1)) j x := by
  induction l with
  | nil => intro j x; exact continuous_const
  | cons i l ih =>
    intro j x
    change Continuous fun p => Distinct.ColumnTrace.localAction Complex.sinh m (η p) (s p i) i
      (ordered Complex.sinh m (η p) (s p) l (slot k (Pi.single u 1))) j x
    unfold Distinct.ColumnTrace.localAction
    have h1 : ∀ n : ℕ, Continuous fun p => Complex.sinh (s p i + n * η p) := fun n =>
      Complex.continuous_sinh.comp ((hs i).add (continuous_const.mul hη))
    have h2 : ∀ n : ℕ, Continuous fun p => Complex.sinh (n * η p) := fun n =>
      Complex.continuous_sinh.comp (continuous_const.mul hη)
    split_ifs <;> first
      | exact ((h1 _).mul (ih _ _)).add ((h2 _).mul (ih _ _))
      | exact ((h1 _).mul (ih _ _)).add continuous_const

theorem gFactor_cont (d : ℕ) : Continuous fun p : ℝ × ℂ => gFactor (Q.hyperbolic p.1) d p.2 := by
  change Continuous fun p : ℝ × ℂ =>
    Complex.sinh ((-p.2 + d * (Complex.I * (p.1:ℂ))) / 2) * Complex.sinh ((-p.2 - d * (Complex.I * (p.1:ℂ))) / 2)
  fun_prop

theorem good_open (d : ℕ) : IsOpen {p : ℝ × ℂ | Good (Q.hyperbolic p.1) d p.2} := by
  have h : {p : ℝ × ℂ | Good (Q.hyperbolic p.1) d p.2} = {p | gFactor (Q.hyperbolic p.1) d p.2 ≠ 0} := by
    ext p; exact mul_ne_zero_iff.symm
  rw [h]
  exact isOpen_ne_fun (gFactor_cont d) continuous_const

/-- The matrix elements of B_d(y, λ) in (6.6), d = m + 1, are continuous in (t, y) and λ. -/
theorem B_cont (m j k : ℕ) (x u : Bool → Bool) : ContinuousOn
    (fun p : (ℝ × ℂ) × ℂ => B (Q.hyperbolic p.1.1) m p.1.2 j k x u p.2) {p | Good (Q.hyperbolic p.1.1) (m+1) p.1.2} := by
  have h : Continuous fun p : (ℝ × ℂ) × ℂ => ordered Complex.sinh m (Complex.I * (p.1.1:ℂ))
      (fun i => if i = true then (-p.1.2 - ((m+1 : ℕ):ℂ) * (Complex.I * (p.1.1:ℂ))) / 2 - p.2 / 4 else
        (-p.1.2 - ((m+1 : ℕ):ℂ) * (Complex.I * (p.1.1:ℂ))) / 2 + Complex.I * (p.1.1:ℂ) + p.2 / 4)
      [false, true] (slot k (Pi.single u 1)) j x := by
    refine ordered_cont (by fun_prop) (fun i => ?_) m k u _ j x
    cases i
    · simp only [Bool.false_eq_true, ite_false]; fun_prop
    · simp only [ite_true]; fun_prop
  refine h.continuousOn.div ((gFactor_cont (m+1)).comp continuous_fst).continuousOn fun p hp => ?_
  exact mul_ne_zero hp.1 hp.2

/-- The pairs of the angle t and the rapidity y with g_d(y) ≠ 0 and 𝗌(η) ≠ 0. -/
def Dom (d : ℕ) : Set (ℝ × ℂ) := {p | Good (Q.hyperbolic p.1) d p.2 ∧ Good (Q.hyperbolic p.1) 2 0}

theorem dom_open (d : ℕ) : IsOpen (Dom d) :=
  (good_open d).inter ((good_open 2).preimage (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, (0:ℂ))))

theorem sectionK_cont (x u : Bool) (b c : Bool → Bool) :
    ContinuousOn (fun p : (ℝ × ℂ) × ℂ => sectionK (Q.hyperbolic p.1.1) p.2 x u b c) {p | Good (Q.hyperbolic p.1.1) 2 0} :=
  (B_cont 1 x.toNat u.toNat b c).comp (f := fun p : (ℝ × ℂ) × ℂ => ((p.1.1, (0:ℂ)), p.2))
    (by fun_prop : Continuous _).continuousOn fun _ hp => hp

theorem line_cont {R : ℕ} (x u : Fin R → Bool) (l : List (Fin R)) : ∀ b c : Bool → Bool,
    ContinuousOn (fun p : (ℝ × ℂ) × ℂ => line (Q.hyperbolic p.1.1) p.2 x u l b c) {p | Good (Q.hyperbolic p.1.1) 2 0} := by
  induction l with
  | nil => intro b c; exact continuousOn_const
  | cons i l ih =>
    intro b c
    have h : (fun p : (ℝ × ℂ) × ℂ => line (Q.hyperbolic p.1.1) p.2 x u (i :: l) b c) =
        fun p => ∑ e, sectionK (Q.hyperbolic p.1.1) p.2 (x i) (u i) b e * line (Q.hyperbolic p.1.1) p.2 x u l e c := rfl
    rw [h]
    exact continuousOn_finsetSum _ fun e _ => (sectionK_cont _ _ b e).mul (ih e c)

theorem line_diff (W : Q.Weights) {R : ℕ} (x u : Fin R → Bool) (l : List (Fin R)) : ∀ b c : Bool → Bool,
    Differentiable ℂ fun a => line W a x u l b c := by
  induction l with
  | nil => intro b c; exact differentiable_const _
  | cons i l ih =>
    intro b c
    have h : (fun a => line W a x u (i :: l) b c) = fun a => ∑ e, sectionK W a (x i) (u i) b e * line W a x u l e c := rfl
    rw [h]
    exact Differentiable.fun_sum fun e _ => Differentiable.mul (B_diff W 1 0 (x i).toNat (u i).toNat b e) (ih e c)

/-- The generator J_R^d of the ring with one more site of dimension d = m + 1 is continuous in the anisotropy and the rapidity. -/
theorem J_cont (R m : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) :
    ContinuousAt (fun p : ℝ × ℂ => J (R := R) (d := m+1) (Q.hyperbolic p.1) p.2) p₀ := by
  refine continuousAt_pi.2 fun x => continuousAt_pi.2 fun u => ?_
  have e : ∀ (W : Q.Weights) (y a : ℂ), Charge.transfer W y a x u =
      ∑ i, ∑ j, B W m y x.2 u.2 i j a * line W a x.1 u.1 (List.finRange R).reverse j i := fun W y a => transfer_eq W y a x u
  have h1 := iteratedDeriv_continuousAt (F := fun (p : ℝ × ℂ) a => Charge.transfer (Q.hyperbolic p.1) p.2 a x u) (c := 0)
    one_pos ((dom_open (m+1)).mem_nhds h) ?_ (fun p _ => ?_) 1
  · simp only [iteratedDeriv_one] at h1
    exact ((by fun_prop : Continuous fun p : ℝ × ℂ => 2 * Complex.sinh (Complex.I * (p.1:ℂ))).continuousAt).mul h1
  · have h2 : Function.uncurry (fun (p : ℝ × ℂ) a => Charge.transfer (Q.hyperbolic p.1) p.2 a x u) = fun p : (ℝ × ℂ) × ℂ =>
        ∑ i, ∑ j, B (Q.hyperbolic p.1.1) m p.1.2 x.2 u.2 i j p.2 *
          line (Q.hyperbolic p.1.1) p.2 x.1 u.1 (List.finRange R).reverse j i := funext fun p => e _ _ _
    rw [h2]
    have h3 : Dom (m+1) ×ˢ closedBall (0:ℂ) 1 ⊆ {p | Good (Q.hyperbolic p.1.1) (m+1) p.1.2} := fun p hp => hp.1.1
    have h4 : Dom (m+1) ×ˢ closedBall (0:ℂ) 1 ⊆ {p | Good (Q.hyperbolic p.1.1) 2 0} := fun p hp => hp.1.2
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((B_cont m _ _ i j).mono h3).mul ((line_cont _ _ _ j i).mono h4)
  · simp only [e]
    exact (Differentiable.fun_sum fun i _ => Differentiable.fun_sum fun j _ =>
      Differentiable.mul (B_diff _ m _ _ _ i j) (line_diff _ _ _ _ j i)).differentiableOn

/-- The generator J_R of the ring with R sites is continuous in the anisotropy. -/
theorem ordinaryJ_cont (R : ℕ) {p₀ : ℝ × ℂ} (h : Good (Q.hyperbolic p₀.1) 2 0) :
    ContinuousAt (fun p : ℝ × ℂ => ordinaryJ (R := R) (Q.hyperbolic p.1)) p₀ := by
  refine continuousAt_pi.2 fun x => continuousAt_pi.2 fun u => ?_
  have hV : {p : ℝ × ℂ | Good (Q.hyperbolic p.1) 2 0} ∈ 𝓝 p₀ :=
    ((good_open 2).preimage (by fun_prop : Continuous fun p : ℝ × ℂ => (p.1, (0:ℂ)))).mem_nhds h
  have h2 : {p : ℝ × ℂ | Good (Q.hyperbolic p.1) 2 0} ×ˢ closedBall (0:ℂ) 1 ⊆ {p | Good (Q.hyperbolic p.1.1) 2 0} :=
    fun p hp => hp.1
  have h1 := iteratedDeriv_continuousAt
    (F := fun (p : ℝ × ℂ) a => ∑ i, line (Q.hyperbolic p.1) a x u (List.finRange R).reverse i i) (c := 0)
    one_pos hV (continuousOn_finsetSum _ fun i _ => (line_cont _ _ _ i i).mono h2)
    (fun p _ => (Differentiable.fun_sum fun i _ => line_diff _ _ _ _ i i).differentiableOn) 1
  simp only [iteratedDeriv_one] at h1
  exact ((by fun_prop : Continuous fun p : ℝ × ℂ => 2 * Complex.sinh (Complex.I * (p.1:ℂ))).continuousAt).mul h1

theorem sine_of_good {t : ℝ} (h : Good (Q.hyperbolic t) 2 0) : (Q.hyperbolic t).s (Q.hyperbolic t).η ≠ 0 := by
  have h1 := h.1
  unfold Distinct.phi at h1
  rwa [show (-0 + ((2:ℕ):ℂ) * (Q.hyperbolic t).η) / 2 = (Q.hyperbolic t).η by push_cast; ring] at h1

theorem delta_eq (t : ℝ) : (Q.hyperbolic t).c (Q.hyperbolic t).η = ((Real.cos t : ℝ) : ℂ) := by
  change Complex.cosh (Complex.I * (t:ℂ)) = _
  rw [mul_comm, Complex.cosh_mul_I, Complex.ofReal_cos]

open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity
open XXZ.AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid.Impurity.SeriesEnd
open scoped Matrix.Norms.L2Operator

theorem extend_cont (R d : ℕ) {p₀ : ℝ × ℂ} (h : Good (Q.hyperbolic p₀.1) 2 0) :
    ContinuousAt (fun p : ℝ × ℂ => extend (Fin d) (ordinaryJ (R := R) (Q.hyperbolic p.1))) p₀ := by
  refine continuousAt_pi.2 fun x => continuousAt_pi.2 fun u => ?_
  have h2 := continuousAt_pi.1 (continuousAt_pi.1 (ordinaryJ_cont R h) x.1) u.1
  unfold extend
  simp only [Matrix.blockDiagonal_apply]
  split_ifs
  · exact h2
  · exact continuousAt_const

theorem difference_near (R m : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) :
    ∃ A : ℝ, ∀ᶠ p in 𝓝 p₀, ‖J (R := R) (d := m+1) (Q.hyperbolic p.1) p.2 -
      extend (Fin (m+1)) (ordinaryJ (R := R) (Q.hyperbolic p.1))‖ < A :=
  ⟨_, ((J_cont R m h).sub (extend_cont R (m+1) h.2)).norm.eventually (gt_mem_nhds (lt_add_one _))⟩

/-- The norm of the local perturbation is bounded near a pair (t₀, y₀). -/
theorem perturbation_near (m : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) :
    ∃ A : ℝ, ∀ᶠ p in 𝓝 p₀, ‖perturbation (d := m+1) (Q.hyperbolic p.1) p.2‖ ≤ A := by
  obtain ⟨A, hA⟩ := difference_near (0+2) m h
  refine ⟨A, ?_⟩
  filter_upwards [hA, (dom_open (m+1)).mem_nhds h] with p h3 h4
  exact (norm_difference (Distinct.ColumnTrace.Physical.sinh p.1) (sine_of_good h4.2) h4.1 0).symm.trans_le h3.le

/-- `Disk.shrink` with explicit constants. -/
theorem shrink_const {b ρ C a : ℝ} {V : ℝ → ℕ → ℂ} (h : Disk b ρ V C) (hρ : 0 < ρ) (hC : 0 ≤ C) (ha : 0 < a)
    (hl : ∀ᶠ n in atTop, a ≤ ‖V b n‖) {U : ℝ → ℕ → ℂ} {x : ℝ} (hU : Disk b ρ U x) :
    Disk b (ρ * min 1 (a / (2*(2*C+1)))) (fun t n => U t n / V t n) (x / (a/2)) := by
  obtain ⟨f, hf, hb, ht⟩ := h
  obtain ⟨g, hg, hb', ht'⟩ := hU
  have hs : ball (b:ℂ) (ρ * min 1 (a / (2*(2*C+1)))) ⊆ ball (b:ℂ) ρ :=
    ball_subset_ball (mul_le_of_le_one_right hρ.le (min_le_left ..))
  have h0 : a ≤ ‖f b‖ := ge_of_tendsto (ht b (mem_ball_self hρ)).norm hl
  have h2 : ∀ u ∈ ball (b:ℂ) (ρ * min 1 (a / (2*(2*C+1)))), a/2 ≤ ‖f u‖ := fun u hu => by
    have hm : MapsTo f (ball (b:ℂ) ρ) (closedBall (f b) (2*C+1)) := fun w hw => by
      rw [mem_closedBall, dist_eq_norm]
      linarith [norm_sub_le (f w) (f b), hb w hw, hb b (mem_ball_self hρ)]
    have h3 := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf hm (hs hu)
    have h4 : dist u (b:ℂ) ≤ ρ * (a / (2*(2*C+1))) :=
      (mem_ball.1 hu).le.trans (mul_le_mul_of_nonneg_left (min_le_right ..) hρ.le)
    have h5 : (2*C+1) / ρ * dist u (b:ℂ) ≤ a/2 := by
      refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
      field_simp
    rw [dist_eq_norm] at h3
    have h6 := norm_sub_norm_le (f b) (f u)
    rw [norm_sub_rev] at h6
    linarith
  have hn : ∀ u ∈ ball (b:ℂ) (ρ * min 1 (a / (2*(2*C+1)))), f u ≠ 0 := fun u hu =>
    norm_pos_iff.1 ((half_pos ha).trans_le (h2 u hu))
  refine ⟨fun u => g u / f u, (hg.mono hs).div (hf.mono hs) hn, fun u hu => ?_, fun t h => ?_⟩
  · rw [norm_div]
    exact div_le_div₀ ((norm_nonneg _).trans (hb' u (hs hu))) (hb' u (hs hu)) (half_pos ha) (h2 u hu)
  · exact (ht' t (hs h)).div (ht t (hs h)) (hn t h)

theorem totalCost_eq (K Δ C B : ℝ) {d : ℕ} (v : Fin d → ℂ) :
    totalCost K Δ C B v = expBound K (C + 4 * pairCost Δ) B * costWeight v * 2 := by
  unfold totalCost
  rw [tsum_mul_left, tsum_geometric_two]

theorem totalCost_near (K A B : ℝ) {d : ℕ} (v : Fin d → ℂ) (Δ₀ : ℝ) :
    ∀ᶠ Δ in 𝓝 Δ₀, totalCost K Δ (A + pairCost Δ) B v < totalCost K Δ₀ (A + pairCost Δ₀) B v + 1 := by
  have h : Continuous fun Δ => totalCost K Δ (A + pairCost Δ) B v := by
    simp only [totalCost_eq]
    unfold expBound pairCost
    fun_prop
  exact h.continuousAt.eventually (gt_mem_nhds (lt_add_one _))

theorem lower_cont (b z Δ₀ : ℝ) : ∀ᶠ Δ in 𝓝 Δ₀, Impurity.lower b z Δ₀ / 2 < Impurity.lower b z Δ := by
  have h : Continuous fun Δ => Impurity.lower b z Δ := by
    unfold Impurity.lower Gibbs.uniformCost Gibbs.majorant Gibbs.Bond.bound Gibbs.Bond.size Gibbs.Bond.pairBound
    fun_prop
  exact h.continuousAt.eventually (lt_mem_nhds (half_lt_self (lower_pos ..)))

/-- **`SeriesEnd.ratio` near a given anisotropy**: one disc and one bound for all angles and rapidities near (t₀, y₀). -/
theorem ratio_near {b z ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 ≤ K) (m : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1))
    (hE : ∀ᶠ Δ in 𝓝 (Real.cos p₀.1), Ends b z Δ ρ K) :
    ∃ r C : ℝ, 0 < r ∧ ∀ᶠ p in 𝓝 p₀, Disk b r (fun t R => Chain.ratio (model (Q.hyperbolic p.1)) z R (m+1) p.2 t) C := by
  obtain ⟨A₀, h1⟩ := perturbation_near m h
  obtain ⟨A, hA⟩ := variation_bound (m+1) A₀
  have hcos : Tendsto (fun p : ℝ × ℂ => Real.cos p.1) (𝓝 p₀) (𝓝 (Real.cos p₀.1)) :=
    (by fun_prop : Continuous fun p : ℝ × ℂ => Real.cos p.1).continuousAt
  have ha := half_pos (lower_pos b z (Real.cos p₀.1))
  obtain ⟨C₁, hC₁, h2⟩ : ∃ C₁, 0 ≤ C₁ ∧ ∀ᶠ Δ in 𝓝 (Real.cos p₀.1),
      totalCost K Δ (0 + pairCost Δ) (ρ+|b|) (fun _ : Fin 1 => (1:ℂ)) ≤ C₁ :=
    ⟨_, le_max_right _ 0, (totalCost_near K 0 (ρ+|b|) (fun _ : Fin 1 => (1:ℂ)) _).mono fun Δ h => h.le.trans (le_max_left _ 0)⟩
  obtain ⟨C₂, h3⟩ : ∃ C₂, ∀ᶠ Δ in 𝓝 (Real.cos p₀.1), totalCost K Δ (A + pairCost Δ) (ρ+|b|) (columnWeight z m) ≤ C₂ :=
    ⟨_, (totalCost_near K A (ρ+|b|) (columnWeight z m) _).mono fun Δ h => h.le⟩
  refine ⟨_, C₂ / (Impurity.lower b z (Real.cos p₀.1) / 2 / 2), mul_pos hρ (lt_min one_pos (div_pos ha
    (by positivity : 0 < 2*(2*C₁+1)))), ?_⟩
  filter_upwards [h1, (dom_open (m+1)).mem_nhds h, hcos.eventually (hE.and (h2.and (h3.and (lower_cont b z _))))]
    with p g1 g2 ⟨g3, g4, g5, g6⟩
  have hW := Distinct.ColumnTrace.Physical.sinh p.1
  have hw := sine_of_good g2.2
  have hΔ := delta_eq p.1
  have d1 := (analytic_weighted g3 hK hρ (ordinary_bound hW hw hΔ 1) (ordinary_insertion hW hw hΔ) (fun _ => 1)).replace
    (fun _ => Eventually.of_forall fun _ => rfl) (by simpa only [zero_add] using g4)
  have d2 := (analytic_weighted g3 hK hρ ((extra_bound hW hw hΔ g2.1).le (add_le_add (hA _ g1) (le_refl _)))
    (extra_insertion hW hw hΔ g2.1 g1) (columnWeight z m)).replace (fun _ => Eventually.of_forall fun _ => rfl) g5
  refine (shrink_const d1 hρ hC₁ ha ((eventually_ge_atTop 2).mono fun R hR => ?_) d2).replace (fun t => ?_) le_rfl
  · rw [ordinary_ratio]
    exact g6.le.trans (relativeTrace_lower hW hw hΔ b z hR)
  · filter_upwards with R
    rw [ordinary_ratio, physical_ratio _ t z (Real.cos p.1)]

/-! ### The derivatives at b = 0 -/

theorem partition_cont {X I : Type} [TopologicalSpace X] [Fintype I] [DecidableEq I] {A : X → Matrix I I ℂ} {V : Set X}
    (hA : ContinuousOn A V) (q : I → ℂ) : ContinuousOn (fun p : X × ℂ => partitionC (A p.1) q p.2) (V ×ˢ univ) := by
  have h1 : ContinuousOn (fun p : X × ℂ => evolution (A p.1) p.2) (V ×ˢ univ) := by
    let _ : NormedAlgebra ℚ (Matrix I I ℂ) := NormedAlgebra.restrictScalars ℚ ℂ _
    exact NormedSpace.exp_continuous.comp_continuousOn (continuousOn_snd.smul (hA.comp continuousOn_fst fun p hp => hp.1))
  unfold partitionC
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.diagonal_mul]
  exact continuousOn_finsetSum _ fun x _ => continuousOn_const.mul
    (continuousOn_pi.1 (continuousOn_pi.1 h1 x) x)

theorem ratioC_near (z : ℝ) (R m : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) : ∃ V ∈ 𝓝 p₀, ∃ r : ℝ, 0 < r ∧
    ContinuousOn (Function.uncurry fun (p : ℝ × ℂ) u => ratioC (Q.hyperbolic p.1) z R m p.2 u) (V ×ˢ closedBall 0 r) ∧
    ∀ p ∈ V, DifferentiableOn ℂ (ratioC (Q.hyperbolic p.1) z R m p.2) (ball 0 r) := by
  have hN := partition_cont (V := Dom (m+1)) (A := fun p : ℝ × ℂ => J (R := R) (d := m+1) (Q.hyperbolic p.1) p.2)
    (fun p hp => (J_cont R m hp).continuousWithinAt) (gibbs (jointField R m z))
  have hD := partition_cont (V := Dom (m+1)) (A := fun p : ℝ × ℂ => ordinaryJ (R := R) (Q.hyperbolic p.1))
    (fun p hp => (ordinaryJ_cont R hp.2).continuousWithinAt) (gibbs (Grid.field R z))
  have ho : IsOpen (Dom (m+1) ×ˢ (univ : Set ℂ)) := (dom_open (m+1)).prod isOpen_univ
  have h0 := hD.isOpen_inter_preimage ho (isOpen_ne (x := (0:ℂ)))
  have h1 : (p₀, (0:ℂ)) ∈ (Dom (m+1) ×ˢ (univ : Set ℂ)) ∩ (fun p : (ℝ × ℂ) × ℂ => partitionC (ordinaryJ (R := R)
      (Q.hyperbolic p.1.1)) (gibbs (Grid.field R z)) p.2) ⁻¹' {x | x ≠ 0} := ⟨⟨h, trivial⟩, partition_zero _ _⟩
  obtain ⟨V, hV, U, hU, hs⟩ := mem_nhds_prod_iff.1 (h0.mem_nhds h1)
  obtain ⟨r, hr, hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  have hs' : V ×ˢ closedBall (0:ℂ) r ⊆ _ := (prod_mono_right hr').trans hs
  refine ⟨V, hV, r, hr, ?_, fun p hp u hu => ?_⟩
  · exact (hN.mono fun q hq => (hs' hq).1).div (hD.mono fun q hq => (hs' hq).1) fun q hq => (hs' hq).2
  · have h2 : (p, u) ∈ V ×ˢ closedBall (0:ℂ) r := ⟨hp, ball_subset_closedBall hu⟩
    exact ((partition_entire _ _ u).div (partition_entire _ _ u) (hs' h2).2).differentiableAt.differentiableWithinAt

/-- The derivatives of Z at b = 0 are those of a finite chain. -/
theorem jet_eq (z : ℝ) (m k : ℕ) {p : ℝ × ℂ} (h : p ∈ Dom (m+1)) :
    iteratedDeriv k (fun b => Impurity.Z (Q.hyperbolic p.1) z b (m+1) p.2) 0 =
      iteratedDeriv k (ratioC (Q.hyperbolic p.1) z (k+1) m p.2) 0 := by
  have hW := Distinct.ColumnTrace.Physical.sinh p.1
  have hw := sine_of_good h.2
  have h1 := thermal_series hW hw z h.1 (Finset.univ : Finset (Fin k))
  have h2 := Grid.finite hW hw z h.1 (Finset.univ : Finset (Fin k)) (R := k+1) (by simp)
  rw [← h2, Finset.card_univ, Fintype.card_fin, show Chain.ratio (model (Q.hyperbolic p.1)) z (k+1) (m+1) p.2 = _ from
    funext (ratio_real (Q.hyperbolic p.1) z (k+1) m p.2)] at h1
  rw [h1]
  obtain ⟨V, hV, r, hr, -, hd⟩ := ratioC_near z (k+1) m h
  exact restrict_jet ((hd p (mem_of_mem_nhds hV)).analyticAt (ball_mem_nhds _ hr)) k

/-- **The derivatives of Z at b = 0 are continuous in the anisotropy and the rapidity.** -/
theorem jets_near (z : ℝ) (m k : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) :
    ContinuousAt (fun p : ℝ × ℂ => iteratedDeriv k (fun b => Impurity.Z (Q.hyperbolic p.1) z b (m+1) p.2) 0) p₀ := by
  obtain ⟨V, hV, r, hr, hc, hd⟩ := ratioC_near z (k+1) m h
  refine (iteratedDeriv_continuousAt hr hV hc hd k).congr ?_
  filter_upwards [(dom_open (m+1)).mem_nhds h] with p hp using (jet_eq z m k hp).symm

/-- **Z_d(y, b, z) and its derivatives in b are continuous in the anisotropy and the rapidity y**, for all real b and z. -/
theorem Z_angle (z b : ℝ) (m k : ℕ) {p₀ : ℝ × ℂ} (h : p₀ ∈ Dom (m+1)) :
    ContinuousAt (fun p : ℝ × ℂ => iteratedDeriv k (fun b => Impurity.Z (Q.hyperbolic p.1) z b (m+1) p.2) b) p₀ := by
  refine along (φ := 𝓝 p₀) (F := fun p b => Impurity.Z (Q.hyperbolic p.1) z b (m+1) p.2)
    (G := fun b => Impurity.Z (Q.hyperbolic p₀.1) z b (m+1) p₀.2) (fun b => ?_) (fun k => jets_near z m k h) b k
  obtain ⟨ρ, K, hρ, hK, hE⟩ := ends_near b z (Real.cos p₀.1)
  obtain ⟨r, C, hr, hd⟩ := ratio_near hρ hK m h hE
  have key : ∀ᶠ p in 𝓝 p₀, Local (fun b => Impurity.Z (Q.hyperbolic p.1) z b (m+1) p.2) b r C := by
    filter_upwards [hd] with p ⟨f, hf, hb, ht⟩
    refine ⟨f, ⟨hf, hb⟩, fun t ht' => ?_⟩
    change Impurity.Z (Q.hyperbolic p.1) z t (m+1) p.2 = f t
    rw [Impurity.Z, ite_eq_right (Nat.succ_ne_zero _)]
    exact (ht t (mem_disc.2 ht')).limUnder_eq
  exact ⟨r, C, hr, key.self_of_nhds, key⟩

#print axioms J_cont
#print axioms ratio_near
#print axioms jets_near
#print axioms Z_angle
end XXZ.AnnalsGibbs.TBA.Bridge.ImpZ
end
