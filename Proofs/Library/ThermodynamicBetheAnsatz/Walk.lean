import AnnalsGibbs.ClaudeTBAConvex
import AnnalsGibbs.ClaudeTBAPositive
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convolution

/-!
The operator (K h)_j = s * (h_{j-1} + h_{j+1}), h_0 = 0, on rows j ≥ 1.

The rapidity space X is an abelian group with an invariant measure, so that
the line and the circle are treated together.  The rows are the points of
ℕ × X and row zero is absorbing: no mass leaves it, and rows j ≥ 1 put mass
1/2 on each neighbour j ± 1 except that the step from 1 to 0 is lost.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal

namespace XXZ.AnnalsGibbs.TBA

/-- A positive even kernel of mass one half.  The local domination `dom` makes
convolution with bounded functions continuous. -/
structure HalfKernel (X : Type*) [AddCommGroup X] [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) where
  s : X → ℝ
  cont : Continuous s
  pos : ∀ x, 0 < s x
  even : ∀ x, s (-x) = s x
  int : Integrable s μ
  half : ∫ x, s x ∂μ = 1 / 2
  dom : ∃ G : X → ℝ, Integrable G μ ∧ ∀ᶠ δ in 𝓝 (0:X), ∀ u, s (u + δ) ≤ G u

namespace HalfKernel
variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]
  (S : HalfKernel X μ)

/-- The measure s dμ. -/
def ν : Measure X := μ.withDensity fun x => ENNReal.ofReal (S.s x)

theorem ν_univ : S.ν univ = ENNReal.ofReal (1/2) := by
  rw [ν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal S.int (Eventually.of_forall fun x => (S.pos x).le),
    S.half]

instance : IsFiniteMeasure S.ν := ⟨by rw [S.ν_univ]; exact ENNReal.ofReal_lt_top⟩

theorem ν_real : S.ν.real univ = 1 / 2 := by
  rw [Measure.real, S.ν_univ, ENNReal.toReal_ofReal (by norm_num)]

theorem integral_ν {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) :
    ∫ y, f y ∂S.ν = ∫ y, S.s y • f y ∂μ := by
  rw [ν, integral_withDensity_eq_integral_toReal_smul S.cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun y => by
    simp only [ENNReal.toReal_ofReal (S.pos y).le])

theorem ν_neg : S.ν.map (fun y => -y) = S.ν := by
  have h : MeasurePreserving (fun y : X => -y) μ μ := Measure.measurePreserving_neg μ
  ext t ht
  rw [Measure.map_apply measurable_neg ht, ν, withDensity_apply _ (measurable_neg ht),
    withDensity_apply _ ht, ← h.setLIntegral_comp_preimage ht S.cont.measurable.ennreal_ofReal]
  simp only [S.even]

/-- Convolution with s, written as an integral against ν. -/
def cv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (x : X) : E :=
  ∫ y, f (x - y) ∂S.ν

theorem cv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (x : X) :
    S.cv f x = ∫ y, S.s y • f (x - y) ∂μ := S.integral_ν _

/-- The convolution of Mathlib. -/
theorem cv_eq_convolution (f : X → ℝ) (x : X) :
    S.cv f x = MeasureTheory.convolution S.s f (ContinuousLinearMap.mul ℝ ℝ) μ x :=
  S.cv_eq f x

theorem cv_swap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : X → E) (x : X) :
    S.cv f x = ∫ y, S.s (x - y) • f y ∂μ := by
  rw [S.cv_eq, ← integral_sub_left_eq_self (fun y => S.s y • f (x - y)) μ x]
  simp only [sub_sub_cancel]

theorem cv_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : X → E} (hf : BM f) :
    Continuous (S.cv f) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg
  obtain ⟨G, hG, hd⟩ := S.dom
  have he : S.cv f = fun x => ∫ y, S.s (x - y) • f y ∂μ := funext (S.cv_swap f)
  rw [he, continuous_iff_continuousAt]
  intro x₀
  refine continuousAt_of_dominated (bound := fun y => M * G (x₀ - y))
    (Eventually.of_forall fun x => ?_) ?_ ?_ (Eventually.of_forall fun y => ?_)
  · exact ((S.cont.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable.smul
      hf.meas.aestronglyMeasurable)
  · have ht : Tendsto (fun x => x - x₀) (𝓝 x₀) (𝓝 0) := by
      simpa using (continuous_id.sub continuous_const).tendsto x₀ (f := fun x : X => x - x₀)
    filter_upwards [ht.eventually hd] with x hx
    refine Eventually.of_forall fun y => ?_
    rw [norm_smul, Real.norm_of_nonneg (S.pos _).le, mul_comm]
    have := hx (x₀ - y)
    rw [show x₀ - y + (x - x₀) = x - y by abel] at this
    exact mul_le_mul (hM y) this (S.pos _).le hM0
  · exact (hG.comp_sub_left x₀).const_mul M
  · exact ((S.cont.comp (continuous_id.sub continuous_const)).smul continuous_const).continuousAt

/-- From the point x to row m. -/
def hop (m : ℕ) : Kernel X (ℕ × X) where
  toFun x := S.ν.map fun y => (m, x - y)
  measurable' := by
    have hm : Measurable fun p : X × X => (m, p.1 - p.2) :=
      measurable_const.prodMk (measurable_fst.sub measurable_snd)
    refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
    have he : ∀ x, S.ν.map (fun y => (m, x - y)) t =
        S.ν (Prod.mk x ⁻¹' ((fun p : X × X => (m, p.1 - p.2)) ⁻¹' t)) := fun x =>
      Measure.map_apply (hm.comp measurable_prodMk_left) ht
    simp only [he]
    exact measurable_measure_prodMk_left (hm ht)

theorem hop_apply (m : ℕ) (x : X) : S.hop m x = S.ν.map fun y => (m, x - y) := rfl

theorem hop_meas (m : ℕ) (x : X) : Measurable fun y : X => (m, x - y) :=
  measurable_const.prodMk (measurable_const.sub measurable_id)

instance (m : ℕ) (x : X) : IsFiniteMeasure (S.hop m x) := by
  rw [hop_apply]; infer_instance

theorem hop_univ (m : ℕ) (x : X) : S.hop m x univ = ENNReal.ofReal (1/2) := by
  rw [hop_apply, Measure.map_apply (hop_meas m x) MeasurableSet.univ, preimage_univ, S.ν_univ]

theorem integral_hop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {f : ℕ × X → E} (hf : Measurable f) (m : ℕ) (x : X) :
    ∫ p, f p ∂S.hop m x = S.cv (fun y => f (m, y)) x :=
  integral_map (hop_meas m x).aemeasurable hf.aestronglyMeasurable

/-- The rows j ≥ 1 with an absorbing boundary at zero. -/
def row : ℕ → Kernel X (ℕ × X)
  | 0 => 0
  | 1 => S.hop 2
  | n + 2 => S.hop (n+1) + S.hop (n+3)

/-- The walk on the rows. -/
def walk : Kernel (ℕ × X) (ℕ × X) where
  toFun p := S.row p.1 p.2
  measurable' := measurable_from_prod_countable_right fun n => (S.row n).measurable

theorem walk_zero (x : X) : S.walk (0, x) = 0 := rfl
theorem walk_one (x : X) : S.walk (1, x) = S.hop 2 x := rfl
theorem walk_succ (n : ℕ) (x : X) : S.walk (n+2, x) = S.hop (n+1) x + S.hop (n+3) x := rfl

instance : IsSubMarkov S.walk := ⟨by
  rintro ⟨n, x⟩
  match n with
  | 0 => rw [walk_zero]; simp
  | 1 =>
    rw [walk_one, hop_univ]
    exact ENNReal.ofReal_le_one.2 (by norm_num)
  | n + 2 =>
    rw [walk_succ, add_apply, hop_univ, hop_univ, ← ENNReal.ofReal_add] <;> norm_num⟩

section Integrals
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {f : ℕ × X → E}

theorem integral_walk_zero (x : X) : ∫ p, f p ∂S.walk (0, x) = 0 := by
  rw [walk_zero, integral_zero_measure]

theorem integral_walk_one (hf : Measurable f) (x : X) :
    ∫ p, f p ∂S.walk (1, x) = S.cv (fun y => f (2, y)) x := by
  rw [walk_one, S.integral_hop hf]

theorem integral_walk_succ (hf : Measurable f) (n : ℕ) (x : X)
    (h₁ : Integrable f (S.hop (n+1) x)) (h₂ : Integrable f (S.hop (n+3) x)) :
    ∫ p, f p ∂S.walk (n+2, x) =
      S.cv (fun y => f (n+1, y)) x + S.cv (fun y => f (n+3, y)) x := by
  rw [walk_succ, integral_add_measure h₁ h₂, S.integral_hop hf, S.integral_hop hf]

theorem integral_walk_succ_bm (hf : BM f) (n : ℕ) (x : X) :
    ∫ p, f p ∂S.walk (n+2, x) =
      S.cv (fun y => f (n+1, y)) x + S.cv (fun y => f (n+3, y)) x :=
  S.integral_walk_succ hf.meas n x (hf.integrable _) (hf.integrable _)

theorem bm_row (hf : BM f) (n : ℕ) : BM fun y => f (n, y) := by
  obtain ⟨M, hM⟩ := hf.bdd
  exact ⟨hf.meas.comp measurable_prodMk_left, M, fun y => hM _⟩

/-- Bounded measurable functions become continuous. -/
theorem walk_feller (hf : BM f) : Continuous fun ω => ∫ p, f p ∂S.walk ω := by
  rw [continuous_prod_of_discrete_left]
  intro n
  match n with
  | 0 => simpa only [integral_walk_zero] using continuous_const
  | 1 => simpa only [S.integral_walk_one hf.meas] using S.cv_continuous (bm_row hf 2)
  | n + 2 =>
    simp only [S.integral_walk_succ_bm hf]
    exact (S.cv_continuous (bm_row hf (n+1))).add (S.cv_continuous (bm_row hf (n+3)))
end Integrals

theorem cv_le {f : X → ℝ} (hf : BM f) {M : ℝ} (h : ∀ y, f y ≤ M) (x : X) :
    S.cv f x ≤ M / 2 := by
  have hb : BM fun y => f (x - y) := by
    obtain ⟨N, hN⟩ := hf.bdd
    exact ⟨hf.meas.comp (measurable_const.sub measurable_id), N, fun y => hN _⟩
  have := integral_mono (hb.integrable S.ν) (integrable_const M) fun y => h (x - y)
  rw [integral_const, S.ν_real, smul_eq_mul] at this
  unfold cv
  linarith

/-- Row suprema of a bounded subharmonic function are convex in the row, so the
function vanishes.  This replaces the survival probability of the random walk. -/
theorem walk_absorbs : Absorbs S.walk := by
  intro d hd h0 h
  obtain ⟨M, _, hM⟩ := hd.exists_nonneg
  have hM' : ∀ p, d p ≤ M := fun p => (le_abs_self _).trans (hM p)
  let D : ℕ → ℝ := fun n => ⨆ x, d (n, x)
  have hbdd : ∀ n, BddAbove (range fun x => d (n, x)) := fun n =>
    ⟨M, by rintro _ ⟨x, rfl⟩; exact hM' _⟩
  have hle : ∀ n x, d (n, x) ≤ D n := fun n x => le_ciSup (hbdd n) x
  have hz : ∀ x, d (0, x) ≤ 0 := fun x => by simpa [walk_zero] using h (0, x)
  have hD0 : D 0 = 0 := le_antisymm (ciSup_le hz) ((h0 (0, 0)).trans (hle 0 0))
  have hc : ∀ n, 2 * D (n+1) ≤ D n + D (n+2) := by
    intro n
    have key : ∀ x, d (n+1, x) ≤ (D n + D (n+2)) / 2 := by
      intro x
      match n with
      | 0 =>
        have h1 := h (1, x)
        rw [S.integral_walk_one hd.meas] at h1
        have h2 := S.cv_le (bm_row hd 2) (hle 2) x
        simp only [zero_add, hD0]
        linarith
      | n + 1 =>
        have h1 := h (n+2, x)
        rw [S.integral_walk_succ_bm hd] at h1
        have h2 := S.cv_le (bm_row hd (n+1)) (hle (n+1)) x
        have h3 := S.cv_le (bm_row hd (n+3)) (hle (n+3)) x
        change d (n+2, x) ≤ (D (n+1) + D (n+3)) / 2
        linarith
    have := ciSup_le key
    change D (n+1) ≤ _ at this
    linarith
  rintro ⟨n, x⟩
  refine le_antisymm ((hle n x).trans ?_) (h0 _)
  exact nonpos_of_bounded hD0.le hc (fun n => ciSup_le fun x => hM' _) n

/-- Reflection of the rapidity. -/
def refl (p : ℕ × X) : ℕ × X := (p.1, -p.2)

theorem refl_meas : Measurable (refl : ℕ × X → ℕ × X) := measurable_fst.prodMk measurable_snd.neg

theorem hop_refl (m : ℕ) (x : X) : S.hop m (-x) = (S.hop m x).map refl := by
  rw [hop_apply, hop_apply, Measure.map_map refl_meas (hop_meas m x)]
  conv_lhs => rw [← S.ν_neg]
  rw [Measure.map_map (hop_meas m (-x)) measurable_neg]
  congr 1
  funext y
  simp only [Function.comp_apply, refl]
  congr 1
  abel

theorem walk_refl (ω : ℕ × X) : S.walk (refl ω) = (S.walk ω).map refl := by
  obtain ⟨n, x⟩ := ω
  match n with
  | 0 => simp [refl, walk_zero]
  | 1 => exact S.hop_refl 2 x
  | n + 2 =>
    change S.hop (n+1) (-x) + S.hop (n+3) (-x) = _
    rw [walk_succ, Measure.map_add _ _ refl_meas, S.hop_refl, S.hop_refl]

theorem cv_pos {f : X → ℝ} (hf : BM f) (h : ∀ x, 0 < f x) (x : X) :
    0 < S.cv f x := by
  have hb : BM fun y => f (x - y) := by
    obtain ⟨N, hN⟩ := hf.bdd
    exact ⟨hf.meas.comp (measurable_const.sub measurable_id), N, fun y => hN _⟩
  unfold cv
  rw [integral_pos_iff_support_of_nonneg (fun y => (h _).le) (hb.integrable _)]
  have : Function.support (fun y => f (x - y)) = univ := by
    ext y
    simpa using (h (x - y)).ne'
  rw [this, S.ν_univ]
  norm_num

theorem bm_sub_left {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {f : X → E}
    (hf : BM f) (x : X) : BM fun y => f (x - y) := by
  obtain ⟨N, hN⟩ := hf.bdd
  exact ⟨hf.meas.comp (measurable_const.sub measurable_id), N, fun y => hN _⟩

theorem cv_add {f g : X → ℝ} (hf : BM f) (hg : BM g) (x : X) :
    S.cv (fun y => f y + g y) x = S.cv f x + S.cv g x :=
  integral_add ((bm_sub_left hf x).integrable _) ((bm_sub_left hg x).integrable _)

theorem cv_sub {f g : X → ℝ} (hf : BM f) (hg : BM g) (x : X) :
    S.cv (fun y => f y - g y) x = S.cv f x - S.cv g x :=
  integral_sub ((bm_sub_left hf x).integrable _) ((bm_sub_left hg x).integrable _)

theorem cv_mul_left (c : ℝ) (f : X → ℝ) (x : X) : S.cv (fun y => c * f y) x = c * S.cv f x :=
  integral_const_mul _ _

theorem cv_const (c : ℝ) (x : X) : S.cv (fun _ => c) x = c / 2 := by
  unfold cv
  rw [integral_const, S.ν_real, smul_eq_mul]
  ring

theorem cv_nonneg {f : X → ℝ} (h : ∀ y, 0 ≤ f y) (x : X) : 0 ≤ S.cv f x :=
  integral_nonneg fun y => h _

theorem cv_mono {f g : X → ℝ} (hf : BM f) (hg : BM g) (h : ∀ y, f y ≤ g y) (x : X) :
    S.cv f x ≤ S.cv g x :=
  integral_mono ((bm_sub_left hf x).integrable _) ((bm_sub_left hg x).integrable _) fun y => h _

theorem cv_bm {f : X → ℝ} (hf : BM f) : BM (S.cv f) := by
  obtain ⟨M, hM0, hM⟩ := hf.exists_nonneg
  refine ⟨(S.cv_continuous hf).measurable, M / 2, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_le]
  have h1 := S.cv_le hf (fun y => (le_abs_self _).trans (hM y)) x
  have h2 := S.cv_le ((BM.const (0:ℝ)).sub hf) (M := M) (fun y => by
    have := neg_abs_le (f y)
    have := hM y
    rw [Real.norm_eq_abs] at this
    linarith) x
  rw [S.cv_sub (BM.const (0:ℝ)) hf, S.cv_const] at h2
  constructor <;> linarith

/-- s * f is integrable for integrable f. -/
theorem cv_integrable {f : X → ℝ} (hf : Integrable f μ) : Integrable (S.cv f) μ := by
  have h := (S.int.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hf)
  exact h.congr (Eventually.of_forall fun x => (S.cv_eq_convolution f x).symm)

/-- ∫ s * f = (1/2) ∫ f. -/
theorem integral_cv {f : X → ℝ} (hf : Integrable f μ) :
    ∫ x, S.cv f x ∂μ = (∫ x, f x ∂μ) / 2 := by
  have h := integral_convolution (ContinuousLinearMap.mul ℝ ℝ) S.int hf
  have e : S.cv f = convolution S.s f (ContinuousLinearMap.mul ℝ ℝ) μ :=
    funext (S.cv_eq_convolution f)
  rw [e, h, S.half, ContinuousLinearMap.mul_apply']
  ring

theorem integrable_hop {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {F : ℕ × X → E} (hF : Measurable F) {m : ℕ}
    (hb : BM fun y => F (m, y)) (x : X) : Integrable F (S.hop m x) := by
  rw [hop_apply, integrable_map_measure hF.aestronglyMeasurable (hop_meas m x).aemeasurable]
  exact (bm_sub_left hb x).integrable _

#print axioms walk_absorbs
#print axioms walk_feller
#print axioms walk_refl
#print axioms cv_eq_convolution
#print axioms cv_pos
end HalfKernel
end XXZ.AnnalsGibbs.TBA
end
