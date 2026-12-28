import AnnalsGibbs.ClaudeTBAPlaneEq

/-!
Continuity of the equilibrium quantities in (b, z) and the derivatives P_b = -e for every table and
P_z = ν - 1/2 for finite tables, with (4.27).  The derivatives follow from the subgradient
inequality and the continuity of e and ν.
-/

noncomputable section
open MeasureTheory Set Filter BoundedContinuousFunction
open scoped Topology Real ENNReal Classical ContDiff

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### Subgradients -/

/-- A continuous selection of subgradients is the derivative. -/
theorem hasDerivAt_of_subgradient {f g : ℝ → ℝ} {x₀ : ℝ}
    (h : ∀ᶠ x in 𝓝 x₀, f x₀ + g x₀ * (x - x₀) ≤ f x ∧ f x + g x * (x₀ - x) ≤ f x₀)
    (hg : ContinuousAt g x₀) : HasDerivAt f (g x₀) x₀ := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [h, Metric.continuousAt_iff'.1 hg c hc] with x h1 h2
  rw [Real.dist_eq] at h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul]
  have h3 : |(g x - g x₀) * (x - x₀)| ≤ c * |x - x₀| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2.le (abs_nonneg _)
  have h4 := le_abs_self ((g x - g x₀) * (x - x₀))
  refine abs_le.2 ⟨?_, ?_⟩
  · have := abs_nonneg ((g x - g x₀) * (x - x₀))
    nlinarith [h1.1]
  · nlinarith [h1.2]

/-! ### Fillings -/

theorem inv_exp_lipschitz (x y : ℝ) : |(1 + Real.exp x)⁻¹ - (1 + Real.exp y)⁻¹| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]; exact this y x (le_of_not_ge h)
  have hx := Real.exp_pos x
  have hy := Real.exp_pos y
  have hxy := Real.exp_le_exp.2 h
  have h1 : (1 + Real.exp x)⁻¹ - (1 + Real.exp y)⁻¹ =
      (Real.exp y - Real.exp x) / ((1 + Real.exp x) * (1 + Real.exp y)) := by
    field_simp; ring
  have h2 : 1 - (y - x) ≤ Real.exp (x - y) := by
    have := Real.add_one_le_exp (x - y); linarith
  have h3 : Real.exp x = Real.exp y * Real.exp (x - y) := by rw [← Real.exp_add]; congr 1; ring
  rw [h1, abs_of_nonneg (div_nonneg (by linarith) (by positivity)), abs_of_nonpos (by linarith),
    div_le_iff₀ (by positivity)]
  have h4 : 0 ≤ y - x := by linarith
  have h5 : Real.exp y - Real.exp x ≤ Real.exp y * (y - x) := by
    rw [h3]; nlinarith
  have h6 : Real.exp y ≤ (1 + Real.exp x) * (1 + Real.exp y) := by nlinarith
  calc _ ≤ Real.exp y * (y - x) := h5
    _ ≤ (1 + Real.exp x) * (1 + Real.exp y) * (y - x) := mul_le_mul_of_nonneg_right h6 h4
    _ = _ := by ring

section Limits
variable {ι : Type*} {l : Filter ι}

/-- Products converge in L¹ if the densities converge in L¹ and the fillings uniformly. -/
theorem tendsto_L1 {f : ι → BInt} {f₀ : BInt} (hf : Tendsto f l (𝓝 f₀)) {θ : ι → ℝ → ℝ}
    {θ₀ : ℝ → ℝ} (hc : ∀ n, Continuous (θ n)) (hc₀ : Continuous θ₀)
    (hθ : ∀ n x, 0 < θ n x ∧ θ n x < 1) (hθ₀ : ∀ x, 0 < θ₀ x ∧ θ₀ x < 1) {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (h1 : ∀ᶠ n in l, ∀ x, |θ n x - θ₀ x| ≤ ε n) :
    Tendsto (fun n => ∫ x, |(f n).fn x * θ n x - f₀.fn x * θ₀ x|) l (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hf
  have h2 : Tendsto (fun n => ‖f n - f₀‖ + ε n * ‖f₀‖) l (𝓝 0) := by
    simpa using hf.add (hε.mul_const ‖f₀‖)
  refine squeeze_zero' (Eventually.of_forall fun n => integral_nonneg fun x => abs_nonneg _) ?_ h2
  filter_upwards [h1] with n h3
  have i1 := mul_bdd_int (f n).integrable (bm_of_mem (hc n) (hθ n))
  have i2 := mul_bdd_int f₀.integrable (bm_of_mem hc₀ hθ₀)
  have h4 : ∫ x, (|(f n - f₀).fn x| + ε n * |f₀.fn x|) ≤ ‖f n - f₀‖ + ε n * ‖f₀‖ := by
    rw [integral_add (f n - f₀).integrable.abs (f₀.integrable.abs.const_mul _), integral_const_mul]
    refine add_le_add (BInt.integral_abs_le _) (mul_le_mul_of_nonneg_left (BInt.integral_abs_le _) ?_)
    exact (abs_nonneg _).trans (h3 0)
  refine le_trans (integral_mono (i1.sub i2).abs
    ((f n - f₀).integrable.abs.add (f₀.integrable.abs.const_mul _)) fun x => ?_) h4
  change |(f n).fn x * θ n x - f₀.fn x * θ₀ x| ≤ |(f n).fn x - f₀.fn x| + ε n * |f₀.fn x|
  have e : (f n).fn x * θ n x - f₀.fn x * θ₀ x =
      ((f n).fn x - f₀.fn x) * θ n x + (θ n x - θ₀ x) * f₀.fn x := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (hθ n x).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (hθ n x).2.le
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h3 x) (abs_nonneg _)

/-- Masses converge if the densities converge in L¹ and the fillings uniformly. -/
theorem tendsto_mass {f : ι → BInt} {f₀ : BInt} (hf : Tendsto f l (𝓝 f₀)) {θ : ι → ℝ → ℝ}
    {θ₀ : ℝ → ℝ} (hc : ∀ n, Continuous (θ n)) (hc₀ : Continuous θ₀)
    (hθ : ∀ n x, 0 < θ n x ∧ θ n x < 1) (hθ₀ : ∀ x, 0 < θ₀ x ∧ θ₀ x < 1) {ε : ι → ℝ}
    (hε : Tendsto ε l (𝓝 0)) (h1 : ∀ᶠ n in l, ∀ x, |θ n x - θ₀ x| ≤ ε n) :
    Tendsto (fun n => ∫ x, (f n).fn x * θ n x) l (𝓝 (∫ x, f₀.fn x * θ₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_L1 hf hc hc₀ hθ hθ₀ hε h1)
  rw [← integral_sub (mul_bdd_int (f n).integrable (bm_of_mem (hc n) (hθ n)))
    (mul_bdd_int f₀.integrable (bm_of_mem hc₀ hθ₀))]
  exact abs_integral_le_integral_abs

/-- Rows with the same lengths and the same place in their tables. -/
structure Same (a : ℝ) (N' : ℕ∞) (α : ℝ) (N : ℕ∞) (j : ℕ) : Prop where
  u : (row a j).u = (row α j).u
  v : (row a j).v = (row α j).v
  last : (j:ℕ∞) = N' ↔ (j:ℕ∞) = N
  d : (row a j).d = 0 ↔ (row α j).d = 0

theorem Same.rfl {α : ℝ} {N : ℕ∞} {j : ℕ} : Same α N α N j := ⟨Eq.refl _, Eq.refl _, Iff.rfl, Iff.rfl⟩

variable {α : ℝ} {N : ℕ∞} {j : ℕ}

theorem Same.lP0 {a : ℝ} {N' : ℕ∞} (h : Same a N' α N j) (z : ℝ) : lP0 a z j = lP0 α z j := by
  have e1 : (row a j).refE z = (row α j).refE z := by unfold Step.refE; rw [h.u, h.v]
  have e2 : (row a j).refL z = (row α j).refL z := by unfold Step.refL; rw [h.u, h.v]
  unfold Plane.lP0
  rw [e1, e2]
  by_cases hd : (row α j).d = 0
  · rw [ite_eq_left hd, ite_eq_left (h.d.2 hd)]
  · rw [ite_eq_right hd, ite_eq_right fun h1 => hd (h.d.1 h1)]

theorem Same.gam {a : ℝ} {N' : ℕ∞} (h : Same a N' α N j) (z : ℝ) :
    (row a j).gam z = (row α j).gam z := by unfold Step.gam; rw [h.u, h.v]

theorem continuous_lP0 (α : ℝ) {j : ℕ} (hj : 1 ≤ j) : Continuous fun z => lP0 α z j := by
  have hv := v_pos α j
  have hu := u_pos α j hj
  have hc : ∀ D, Continuous fun z => chi z D := fun D => (chi_contDiff D).continuous
  unfold lP0 Step.refE Step.refL
  split_ifs
  · exact ((hc _).div (hc _) fun z => (chi_pos z hv).ne').log
      fun z => (div_pos (chi_pos z hu) (chi_pos z hv)).ne'
  · exact (((hc _).mul (hc _)).div ((hc _).pow 2) fun z => (pow_pos (chi_pos z hv) 2).ne').log
      fun z => (div_pos (mul_pos (chi_pos z hu) (chi_pos z (by omega)))
        (pow_pos (chi_pos z hv) 2)).ne'

theorem continuous_gam (r : Step) : Continuous fun z => r.gam z := by
  unfold Step.gam; fun_prop

variable {a b z : ι → ℝ} {N' : ι → ℕ∞} {b₀ z₀ : ℝ}

/-- The distance of the potentials that controls the fillings. -/
def fillDist (α : ℝ) (j : ℕ) (z z₀ : ℝ) (w w₀ : BInt) : ℝ :=
  |lP0 α z j - lP0 α z₀ j| + |(row α j).gam z - (row α j).gam z₀| + ‖w - w₀‖

theorem fillDist_tendsto (hj : 1 ≤ j) (hz : Tendsto z l (𝓝 z₀)) {w : ι → BInt} {w₀ : BInt}
    (hw : Tendsto w l (𝓝 w₀)) : Tendsto (fun n => fillDist α j (z n) z₀ (w n) w₀) l (𝓝 0) := by
  have h1 := (((continuous_lP0 α hj).tendsto z₀).comp hz).sub_const (lP0 α z₀ j)
  have h2 := (((continuous_gam (row α j)).tendsto z₀).comp hz).sub_const ((row α j).gam z₀)
  have h3 := tendsto_iff_norm_sub_tendsto_zero.1 hw
  rw [sub_self] at h1 h2
  have := (h1.abs.add h2.abs).add h3
  simpa [fillDist] using this

theorem Same.th_le {a b z b₀ z₀ : ℝ} {N' : ℕ∞} (h : Same a N' α N j) (x : ℝ) :
    |thE N' a b z j x - thE N α b₀ z₀ j x| ≤
        fillDist α j z z₀ (dev a b z j) (dev α b₀ z₀ j) ∧
      |thm a z j (lE a b z j x) - thm α z₀ j (lE α b₀ z₀ j x)| ≤
        fillDist α j z z₀ (dev a b z j) (dev α b₀ z₀ j) := by
  have h1 : |(dev a b z j).fn x - (dev α b₀ z₀ j).fn x| ≤ ‖dev a b z j - dev α b₀ z₀ j‖ :=
    (dev a b z j - dev α b₀ z₀ j).abs_le_norm x
  have a1 := abs_le.1 h1
  have h2 := abs_nonneg (Plane.lP0 α z j - Plane.lP0 α z₀ j)
  have h3 := abs_nonneg ((row α j).gam z - (row α j).gam z₀)
  have a2 := abs_le.1 (le_refl |Plane.lP0 α z j - Plane.lP0 α z₀ j|)
  have a3 := abs_le.1 (le_refl |(row α j).gam z - (row α j).gam z₀|)
  unfold fillDist
  constructor
  · unfold thE thp
    rw [lE_apply, lE_apply, h.lP0, h.gam]
    by_cases h4 : (j:ℕ∞) = N
    · rw [ite_eq_left h4, ite_eq_left (h.last.2 h4)]
      refine (inv_exp_lipschitz _ _).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
    · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h.last.1 h5)]
      refine (inv_exp_lipschitz _ _).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  · unfold thm
    rw [lE_apply, lE_apply, h.lP0, h.gam]
    refine (inv_exp_lipschitz _ _).trans (abs_le.2 ⟨?_, ?_⟩) <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

/-- Convergence of the particle densities of one row in L¹. -/
theorem tendsto_rho_L1 (hj : 1 ≤ j) (hs : ∀ᶠ n in l, Same (a n) (N' n) α N j)
    (hz : Tendsto z l (𝓝 z₀)) (hd : Tendsto (fun n => dev (a n) (b n) (z n) j) l (𝓝 (dev α b₀ z₀ j)))
    (ht : Tendsto (fun n => tot (a n) (b n) (z n) j) l (𝓝 (tot α b₀ z₀ j))) :
    Tendsto (fun n => ∫ x, |rhoE (N' n) (a n) (b n) (z n) j x - rhoE N α b₀ z₀ j x|) l (𝓝 0) :=
  tendsto_L1 ht (fun n => continuous_thE _ _ _ _ _) (continuous_thE _ _ _ _ _)
    (fun n x => thE_mem _ _ _ _ _ _) (fun x => thE_mem _ _ _ _ _ _) (fillDist_tendsto hj hz hd)
    (hs.mono fun n h x => (h.th_le x).1)

/-- Convergence of the particle numbers in one row. -/
theorem tendsto_rho (hj : 1 ≤ j) (hs : ∀ᶠ n in l, Same (a n) (N' n) α N j) (hz : Tendsto z l (𝓝 z₀))
    (hd : Tendsto (fun n => dev (a n) (b n) (z n) j) l (𝓝 (dev α b₀ z₀ j)))
    (ht : Tendsto (fun n => tot (a n) (b n) (z n) j) l (𝓝 (tot α b₀ z₀ j))) :
    Tendsto (fun n => ∫ x, rhoE (N' n) (a n) (b n) (z n) j x) l
      (𝓝 (∫ x, rhoE N α b₀ z₀ j x)) ∧
    Tendsto (fun n => ∫ x, (tot (a n) (b n) (z n) j).fn x *
      thm (a n) (z n) j (lE (a n) (b n) (z n) j x)) l
      (𝓝 (∫ x, (tot α b₀ z₀ j).fn x * thm α z₀ j (lE α b₀ z₀ j x))) :=
  ⟨tendsto_mass ht (fun n => continuous_thE _ _ _ _ _) (continuous_thE _ _ _ _ _)
      (fun n x => thE_mem _ _ _ _ _ _) (fun x => thE_mem _ _ _ _ _ _) (fillDist_tendsto hj hz hd)
      (hs.mono fun n h x => (h.th_le x).1),
    tendsto_mass ht (fun n => continuous_thm _ _ _ _) (continuous_thm _ _ _ _)
      (fun n x => thm_mem _ _ _ _) (fun x => thm_mem _ _ _ _) (fillDist_tendsto hj hz hd)
      (hs.mono fun n h x => (h.th_le x).2)⟩

end Limits

/-! ### Continuity in (b, z) -/

variable {α : ℝ} {N : ℕ∞}

theorem continuous_sol (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Continuous (fun p : ℝ × ℝ => dev α p.1 p.2 j) ∧ Continuous (fun p : ℝ × ℝ => tot α p.1 p.2 j) ∧
      Continuous (fun p : ℝ × ℝ => hole α p.1 p.2 j) := by
  induction N using ENat.recTopCoe with
  | top => exact hL.isInf.continuous_all hL.pos hL.le_half h1
  | coe J =>
    have hN := hL.eq_len
    have hC := hL.complete
    have h3 : j ≤ J := by exact_mod_cast h2
    have key : ∀ p : ℝ × ℝ, dev α p.1 p.2 j = Sys.rowL j (hC.toAdm.W p) ∧
        tot α p.1 p.2 j = Sys.rowL j (hC.toAdm.T p) ∧
          hole α p.1 p.2 j = Sys.rowL j (hC.toAdm.H p) := by
      intro p
      have hP := planeSol hL.pos hL.le_half p.1 p.2
      rw [← hN] at hP
      have hs : PlaneSolAE α J p.1 p.2 (fun j x => lP0 α p.2 j + (dev α p.1 p.2 j).fn x)
          (fun j x => (tot α p.1 p.2 j).fn x) (fun j x => (hole α p.1 p.2 j).fn x) := by
        refine ⟨fun i _ _ => ?_, fun i _ _ => LL.of_bdd _, fun i a b => Eventually.of_forall (hP.nl i a b),
          fun i a b => Eventually.of_forall (hP.lin i a b),
          fun i a b => Eventually.of_forall (hP.hole i a b)⟩
        have e : (fun x => lP0 α p.2 i + (dev α p.1 p.2 i).fn x - lP0 α p.2 i) =
          (dev α p.1 p.2 i).fn := funext fun x => add_sub_cancel_left _ _
        rw [e]; exact LL.of_bdd _
      obtain ⟨a1, a2, a3⟩ := hC.unique hs h1 h3
      have eqv : ∀ {f g : BInt}, (∀ᵐ x, f.fn x = g.fn x) → f = g := fun {f g} h =>
        BInt.ext (DFunLike.coe_injective ((Continuous.ae_eq_iff_eq volume (map_continuous f.fn)
          (map_continuous g.fn)).1 h))
      refine ⟨eqv ?_, eqv a2, eqv a3⟩
      filter_upwards [a1] with x hx
      exact add_left_cancel hx
    have c1 := continuousOn_univ.1 (hC.toAdm.W_analytic j).continuousOn
    have c2 := continuousOn_univ.1 (hC.toAdm.T_analytic j).continuousOn
    have c3 := continuousOn_univ.1 (hC.toAdm.H_analytic j).continuousOn
    exact ⟨c1.congr fun p => (key p).1.symm, c2.congr fun p => (key p).2.1.symm,
      c3.congr fun p => (key p).2.2.symm⟩

theorem IsLen.one_le (hL : IsLen α N) : ((1:ℕ):ℕ∞) ≤ N := by
  induction N using ENat.recTopCoe with
  | top => exact le_top
  | coe J => exact_mod_cast (hL.last J rfl).1

/-- (s_α * f)(0) as a functional. -/
theorem conv_zero_eq (h0 : 0 < α) (f : BInt) : conv (sP α) f.fn 0 = ev 0 (cvE (sM α) f) := by
  rw [conv_sP h0]; rfl

theorem continuous_enE (hL : IsLen α N) : Continuous fun p : ℝ × ℝ => enE N α p.1 p.2 := by
  simp only [enE_eq hL, conv_zero_eq hL.pos]
  have h1 := (continuous_sol hL le_rfl hL.one_le).2.2
  exact continuous_const.sub (continuous_const.mul
    ((ev 0).continuous.comp ((cvE (sM α)).continuous.comp h1)))

/-- e = -P_b. -/
theorem hasDerivAt_Pr_b (hL : IsLen α N) (b z : ℝ) (hz : N = ⊤ → z ≤ 0) :
    HasDerivAt (fun b => Pr α b z) (-enE N α b z) b := by
  have h1 : Continuous fun b => enE N α b z := by
    have h2 : Continuous fun b : ℝ => (b, z) := continuous_id.prodMk continuous_const
    exact Continuous.comp (g := fun p : ℝ × ℝ => enE N α p.1 p.2) (f := fun b => (b, z))
      (continuous_enE hL) h2
  have h4 : ContinuousAt (fun b => -enE N α b z) b := (continuous_neg.comp h1).continuousAt
  have h5 : ∀ x, Pr α b z + -enE N α b z * (x - b) ≤ Pr α x z ∧
      Pr α x z + -enE N α x z * (b - x) ≤ Pr α b z := fun x => by
    have h2 := Pr_subgradient hL b z x z hz
    have h3 := Pr_subgradient hL x z b z hz
    constructor <;> linarith
  exact hasDerivAt_of_subgradient (f := fun b => Pr α b z) (g := fun b => -enE N α b z)
    (Eventually.of_forall h5) h4

/-- Continuity of the particle number of one species. -/
theorem continuous_mass (hL : IsLen α N) {j : ℕ} (h1 : 1 ≤ j) (h2 : (j:ℕ∞) ≤ N) :
    Continuous (fun p : ℝ × ℝ => ∫ x, rhoE N α p.1 p.2 j x) ∧
      Continuous (fun p : ℝ × ℝ => ∫ x, (tot α p.1 p.2 j).fn x * thm α p.2 j (lE α p.1 p.2 j x)) := by
  obtain ⟨c1, c2, _⟩ := continuous_sol hL h1 h2
  have h3 := fun p : ℝ × ℝ => tendsto_rho (l := 𝓝 p) (a := fun _ => α) (N' := fun _ => N)
    (b := Prod.fst) (z := Prod.snd) h1 (Eventually.of_forall fun _ => Same.rfl)
    (continuous_snd.tendsto p) (c1.tendsto p) (c2.tendsto p)
  exact ⟨continuous_iff_continuousAt.2 fun p => (h3 p).1,
    continuous_iff_continuousAt.2 fun p => (h3 p).2⟩

/-! ### The field derivative for finite tables -/

theorem continuous_nuE {J : ℕ} (hL : IsLen α J) : Continuous fun p : ℝ × ℝ => nuE J α p.1 p.2 := by
  obtain ⟨t, rfl⟩ : ∃ t, J = t + 1 := ⟨J - 1, by have := (hL.last J rfl).1; omega⟩
  have e : ∀ p : ℝ × ℝ, nuE ((t+1:ℕ):ℕ∞) α p.1 p.2 =
      (∑ j ∈ Finset.range (t+1), (row α (j+1)).u * ∫ x, rhoE ((t+1:ℕ):ℕ∞) α p.1 p.2 (j+1) x) +
        (row α (t+1)).v * ∫ x, (tot α p.1 p.2 (t+1)).fn x *
          thm α p.2 (t+1) (lE α p.1 p.2 (t+1) x) := fun p => (hasSum_spc t _ _).tsum_eq
  simp only [e]
  refine (continuous_finsetSum _ fun j hj => continuous_const.mul
    (continuous_mass hL (by omega) ?_).1).add
      (continuous_const.mul (continuous_mass hL (by omega) le_rfl).2)
  exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.1 hj)

/-- ν - 1/2 = P_z for a finite table, at every field. -/
theorem hasDerivAt_Pr_z {J : ℕ} (hL : IsLen α J) (b z : ℝ) :
    HasDerivAt (fun z => Pr α b z) (nuE J α b z - 1/2) z := by
  have h1 : Continuous fun z => nuE J α b z - 1/2 :=
    ((continuous_nuE hL).comp (continuous_const.prodMk continuous_id)).sub continuous_const
  refine hasDerivAt_of_subgradient (g := fun z => nuE J α b z - 1/2)
    (Eventually.of_forall fun x => ?_) h1.continuousAt
  have h2 := Pr_subgradient hL b z b x fun h => absurd h (ENat.natCast_ne_top _)
  have h3 := Pr_subgradient hL b x b z fun h => absurd h (ENat.natCast_ne_top _)
  constructor <;> linarith

/-- The second formula of (4.27): P_z = (s/2) ∫ T (θ̄₊ + θ̄₋ - 1) in the terminal row. -/
theorem nuE_terminal {J : ℕ} (hL : IsLen α J) (b z : ℝ) : nuE J α b z - 1/2 =
    ((row α J).u + (row α J).v) / 2 * ∫ x, (tot α b z J).fn x *
      (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1) := by
  have h1 := (eqComp hL b z).nu_terminal hL
  have h2 : ∫ x, (TE α b z J x - rhoE J α b z J x - tauE J α b z x) =
      -∫ x, (tot α b z J).fn x * (thp α z J (lE α b z J x) + thm α z J (lE α b z J x) - 1) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have h3 : thE J α b z J x = thp α z J (lE α b z J x) := ite_eq_left rfl
    simp only [TE, rhoE, tauE, h3, ENat.toNat_natCast]
    ring
  rw [h2] at h1
  unfold nuE
  linear_combination (-(1/2)) * h1

#print axioms hasDerivAt_Pr_b
#print axioms hasDerivAt_Pr_z
#print axioms nuE_terminal
end XXZ.AnnalsGibbs.TBA.Plane
end
