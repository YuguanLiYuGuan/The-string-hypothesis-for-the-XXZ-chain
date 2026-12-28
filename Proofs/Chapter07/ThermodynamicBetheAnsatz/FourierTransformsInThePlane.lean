import AnnalsGibbs.ClaudeTBAScat

/-!
Transforms of signed integrable functions, and the kernels K_y for |y| ≤ 1.  K_y is odd in y and
vanishes at y = 0 and at y = ±1, while S_{±1} = ±1.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Classical

namespace XXZ.AnnalsGibbs.TBA.Plane

/-! ### The transform -/

/-- f̂(k) = ∫ exp(ikw) f(w) dw. -/
def ft (f : ℝ → ℝ) (k : ℝ) : ℂ := ∫ w : ℝ, Complex.exp (k * w * Complex.I) * f w

theorem norm_osc (k w : ℝ) : ‖Complex.exp (k * w * Complex.I)‖ = 1 := by
  rw [show (k * w * Complex.I : ℂ) = ((k * w : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

section FT
variable {f g : ℝ → ℝ}

theorem ft_int (hf : Integrable f) (k : ℝ) :
    Integrable fun w : ℝ => Complex.exp (k * w * Complex.I) * (f w : ℂ) := by
  have hce : Continuous fun w : ℝ => Complex.exp (k * w * Complex.I) := by fun_prop
  exact hf.ofReal.bdd_mul (c := 1) hce.aestronglyMeasurable
    (Eventually.of_forall fun w => (norm_osc k w).le)

theorem ft_add (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    ft (fun x => f x + g x) k = ft f k + ft g k := by
  unfold ft
  rw [← integral_add (ft_int hf k) (ft_int hg k)]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; push_cast; ring)

theorem ft_smul (c : ℝ) (f : ℝ → ℝ) (k : ℝ) : ft (fun x => c * f x) k = c * ft f k := by
  unfold ft
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun w => by simp only; push_cast; ring)

theorem ft_zero (k : ℝ) : ft (fun _ => 0) k = 0 := by unfold ft; simp

theorem ft_sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, Integrable (F i)) (k : ℝ) :
    ft (fun x => ∑ i ∈ s, F i x) k = ∑ i ∈ s, ft (F i) k := by
  unfold ft
  rw [← integral_finsetSum s fun i hi => ft_int (h i hi) k]
  exact integral_congr_ae (Eventually.of_forall fun w => by
    simp only; push_cast; rw [Finset.mul_sum])

theorem ft_ite {p : Prop} [Decidable p] (f : ℝ → ℝ) (k : ℝ) :
    ft (fun x => if p then f x else 0) k = if p then ft f k else 0 := by
  by_cases h : p
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, ft_zero]

/-- The transform of a convolution. -/
theorem ft_conv (hf : Integrable f) (hg : Integrable g) (k : ℝ) :
    ft (conv f g) k = ft f k * ft g k := by
  have h := integral_convolution (μ := volume) (ν := volume) (ContinuousLinearMap.mul ℝ ℂ)
    (ft_int hg k) (ft_int hf k)
  have e : ∀ x : ℝ, (convolution (fun w : ℝ => Complex.exp (k * w * Complex.I) * (g w : ℂ))
      (fun w : ℝ => Complex.exp (k * w * Complex.I) * (f w : ℂ))
      (ContinuousLinearMap.mul ℝ ℂ) volume) x = Complex.exp (k * x * Complex.I) * (conv f g x : ℂ) := by
    intro x
    unfold convolution conv
    rw [← integral_complex_ofReal, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [ContinuousLinearMap.mul_apply']
    have h2 : Complex.exp (k * x * Complex.I) = Complex.exp (k * y * Complex.I) *
        Complex.exp (k * ((x - y : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h2]; push_cast; ring
  unfold ft
  rw [← integral_congr_ae (Eventually.of_forall e), h, ContinuousLinearMap.mul_apply', mul_comm]

/-- Continuous, bounded and integrable functions. -/
structure CI (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  int : Integrable f
  bdd : ∃ C, ∀ x, |f x| ≤ C

theorem Den.ci (h : Den f) : CI f :=
  ⟨h.cont, h.int, by obtain ⟨C, hC⟩ := h.bdd; exact ⟨C, fun x => by rw [abs_of_nonneg (h.nonneg x)]; exact hC x⟩⟩

theorem CI.zero : CI fun _ => 0 := ⟨continuous_const, integrable_zero _ _ _, 0, fun _ => by simp⟩

theorem CI.add (hf : CI f) (hg : CI g) : CI fun x => f x + g x := by
  obtain ⟨C, hC⟩ := hf.bdd
  obtain ⟨D, hD⟩ := hg.bdd
  exact ⟨hf.cont.add hg.cont, hf.int.add hg.int, C + D, fun x =>
    (abs_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

theorem CI.smul (hf : CI f) (c : ℝ) : CI fun x => c * f x := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨continuous_const.mul hf.cont, hf.int.const_mul c, |c| * C, fun x => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)⟩

theorem CI.sum {ι : Type*} (s : Finset ι) {F : ι → ℝ → ℝ} (h : ∀ i ∈ s, CI (F i)) :
    CI fun x => ∑ i ∈ s, F i x := by
  induction s using Finset.induction_on with
  | empty => simpa using CI.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem CI.ite {p : Prop} [Decidable p] (hf : p → CI f) : CI fun x => if p then f x else 0 := by
  by_cases h : p
  · simp only [ite_eq_left h]; exact hf h
  · simp only [ite_eq_right h]; exact CI.zero

theorem CI.pos (hf : CI f) : Den fun x => max (f x) 0 := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.cont.max continuous_const, hf.int.pos_part, fun x => le_max_right _ _, C, fun x =>
    max_le ((le_abs_self _).trans (hC x)) ((abs_nonneg _).trans (hC x))⟩

theorem CI.neg (hf : CI f) : Den fun x => max (-f x) 0 := by
  obtain ⟨C, hC⟩ := hf.bdd
  exact ⟨hf.cont.neg.max continuous_const, hf.int.neg.pos_part, fun x => le_max_right _ _, C,
    fun x => max_le ((neg_le_abs _).trans (hC x)) ((abs_nonneg _).trans (hC x))⟩

/-- The bundled function. -/
def CI.toB (hf : CI f) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup f hf.cont _ hf.bdd.choose_spec

theorem CI.toB_apply (hf : CI f) (x : ℝ) : hf.toB x = f x := rfl

/-- The transform is injective on continuous bounded integrable functions. -/
theorem ft_inj (hf : CI f) (hg : CI g) (h : ∀ k, ft f k = ft g k) : f = g := by
  have split : ∀ {f : ℝ → ℝ}, CI f → ∀ k, ft f k =
      ft (fun x => max (f x) 0) k - ft (fun x => max (-f x) 0) k := by
    intro f hf k
    have h1 : f = fun x => max (f x) 0 + (-1) * max (-f x) 0 := by
      funext x
      rcases le_total 0 (f x) with h2 | h2
      · rw [max_eq_left h2, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h2, max_eq_left (by linarith)]; ring
    calc ft f k = ft (fun x => max (f x) 0 + (-1) * max (-f x) 0) k := congrArg (fun F => ft F k) h1
      _ = _ := by rw [ft_add hf.pos.int (hf.neg.int.const_mul _), ft_smul]; push_cast; ring
  have h1 := dens_ext (hf.pos.add hg.neg) (hg.pos.add hf.neg) fun k => by
    rw [charFun_dens (hf.pos.add hg.neg), charFun_dens (hg.pos.add hf.neg)]
    change ft _ k = ft _ k
    rw [ft_add hf.pos.int hg.neg.int, ft_add hg.pos.int hf.neg.int]
    have := h k
    rw [split hf, split hg] at this
    linear_combination this
  funext x
  have h2 : max (f x) 0 + max (-g x) 0 = max (g x) 0 + max (-f x) 0 := congrFun h1 x
  have h3 : ∀ t : ℝ, max t 0 - max (-t) 0 = t := fun t => by
    rcases le_total 0 t with h2 | h2
    · rw [max_eq_left h2, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h2, max_eq_left (by linarith)]; ring
  linarith [h3 (f x), h3 (g x)]

end FT

/-! ### The kernels K_y for |y| ≤ 1 -/

theorem KK_odd (y x : ℝ) : KK (-y) x = - KK y x := by
  unfold KK; rw [mul_neg, Real.sin_neg, Real.cos_neg, neg_div]

theorem KK_zero' (x : ℝ) : KK 0 x = 0 := by unfold KK; simp

theorem KK_one (x : ℝ) : KK 1 x = 0 := by unfold KK; simp

theorem KK_period (y x : ℝ) (n : ℤ) : KK (y + 2*n) x = KK y x := by
  unfold KK
  rw [show π * (y + 2*n) = π*y + n * (2*π) by ring, Real.sin_add_int_mul_two_pi,
    Real.cos_add_int_mul_two_pi]

theorem Sh_odd (y k : ℝ) : Sh (-y) k = - Sh y k := by
  unfold Sh
  split_ifs
  · rfl
  · rw [show π * -y * k = -(π*y*k) by ring, Real.sinh_neg, neg_div]

/-- Induction over |y| ≤ 1 for odd statements. -/
theorem abs_le_one_cases {P : ℝ → Prop} (h0 : P 0) (h1 : P 1) (hin : ∀ y, 0 < y → y < 1 → P y)
    (hneg : ∀ y, P y → P (-y)) {y : ℝ} (hy : |y| ≤ 1) : P y := by
  have hp : ∀ y, 0 ≤ y → y ≤ 1 → P y := by
    intro y a b
    rcases a.eq_or_lt with rfl | a
    · exact h0
    rcases b.eq_or_lt with rfl | b
    · exact h1
    exact hin y a b
  rcases le_total 0 y with h | h
  · exact hp y h ((le_abs_self y).trans hy)
  · have := hneg _ (hp (-y) (by linarith) ((neg_le_abs y).trans hy))
    rwa [neg_neg] at this

theorem ci_KK {y : ℝ} (hy : |y| ≤ 1) : CI (KK y) := by
  refine abs_le_one_cases (P := fun y => CI (KK y)) ?_ ?_ (fun y h0 h1 => (den_KK h0 h1).ci)
    (fun y h => ?_) hy
  · rw [show KK 0 = fun _ => 0 from funext KK_zero']; exact CI.zero
  · rw [show KK 1 = fun _ => 0 from funext KK_one]; exact CI.zero
  · rw [show KK (-y) = fun x => (-1) * KK y x from funext fun x => by rw [KK_odd]; ring]
    exact h.smul _

/-- For |y| < 1 the transform of K_y is S_y. -/
theorem ft_KK {y : ℝ} (hy : |y| < 1) (k : ℝ) : ft (KK y) k = (Sh y k : ℂ) := by
  have h1 := abs_lt.1 hy
  rcases lt_trichotomy y 0 with h | rfl | h
  · have h2 := fourier_KK (c := -y) (by linarith) (by linarith) k
    have h3 : ft (KK (-y)) k = -ft (KK y) k := by
      rw [show KK (-y) = fun x => (-1) * KK y x from funext fun x => by rw [KK_odd]; ring, ft_smul]
      push_cast; ring
    change ft (KK (-y)) k = _ at h2
    rw [h3, Sh_odd] at h2
    push_cast at h2
    linear_combination -h2
  · rw [show KK 0 = fun _ => 0 from funext KK_zero', ft_zero]
    have h2 := Sh_odd 0 k
    rw [neg_zero] at h2
    have h3 : Sh 0 k = 0 := by linarith
    rw [h3]; rfl
  · exact fourier_KK h h1.2 k

/-- At y = 1 the kernel vanishes, while S_1 = 1. -/
theorem ft_KK_one (k : ℝ) : ft (KK 1) k = 0 := by
  rw [show KK 1 = fun _ => 0 from funext KK_one, ft_zero]

theorem ft_sP {c : ℝ} (hc : 0 < c) (k : ℝ) : ft (sP c) k = ((1 / (2 * Ch c k) : ℝ) : ℂ) := by
  have h := charFun_sM hc k
  rw [sM_of hc, charFun_dens (den_sP hc)] at h
  exact h

theorem ft_dP {c d : ℝ} (hc : 0 < c) (hd : 0 < d) (k : ℝ) :
    ft (dP c d) k = ((Ch (c-d) k / (2 * Ch c k * Ch d k) : ℝ) : ℂ) := fourier_dP hc hd k

/-- The convolution with a kernel of mass 1/2. -/
theorem CI.conv {k f : ℝ → ℝ} (h : Half k) (hf : CI f) : CI (conv k f) := by
  obtain ⟨C, hC⟩ := hf.bdd
  have h1 := h.conv_bm hf.toB
  have h2 : Continuous (Plane.conv k hf.toB) := by
    rw [funext (conv_eq h.den hf.toB)]
    haveI := h.den.finite
    exact map_continuous (cvB (dens k) hf.toB)
  exact ⟨h2, h.int_conv hf.int, h1.bdd⟩

#print axioms ft_conv
#print axioms ft_inj
#print axioms ft_KK
#print axioms CI.conv
end XXZ.AnnalsGibbs.TBA.Plane
end
