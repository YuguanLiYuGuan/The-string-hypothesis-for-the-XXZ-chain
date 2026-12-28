import Bridge.StepsNormAxis
import Bridge.StepsRateAxis

/-!
The general part of `StepsUnif.lean`: one pair of constants C, γ in the estimates of Proposition 3.2 (04_inversion.tex:160-168)
for all joint eigenbases, all numbers of down spins M_L with ε ≤ M_L/L ≤ 1-ε and all b in a bounded interval.

* `one_const`: constants that exist for every sequence of eigenbases can be chosen independently of the sequence.  Otherwise take
  at every length L an eigenbasis at which the largest possible constant k ≤ L fails; the sequence of these eigenbases has no
  constant.
* `lint_change`: the levels of the reduced Hamiltonian are at most κ(L+1) in absolute value (`level_le`).  Hence the mean of a
  nonnegative function at b is at most e^{2κ|b-b₀|(L+1)} times its mean at b₀.
* `mean_core`: the means.  For |b-b₀| small this factor costs only a part of the exponent γL, and a bounded interval of the
  numbers b is covered by finitely many neighbourhoods.
* `uniform_core`: the means and the probabilities.  The probabilities follow from the means on a slightly larger compact set by
  the submean inequality for discs and Markov's inequality, as at the end of the proof in the paper (04_inversion.tex:277-279).
* `norm_core`: the bound for a matrix with the given eigenvalues does not depend on the eigenbases.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator InnerProductSpace

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder (op)
open Gibbs (boltzmann)
open Gibbs.Bond (liftVector lift_unit Interior)
open Q.Generic (spinBasis)

/-! ### One constant for all sequences -/

/-- If every sequence of points y_L with W_L(y_L) for all large L has a constant k with P_k(y_L) for all large L, where P_k
increases with k, then one constant serves for all points: at every L take a point at which the largest possible k ≤ L fails. -/
theorem one_const {Y : Type*} (W : ℕ → Y → Prop) (y₀ : Y) (h₀ : ∀ᶠ L in atTop, W L y₀) (P : ℕ → ℕ → Y → Prop)
    (mono : ∀ k k' L y, k ≤ k' → P k L y → P k' L y)
    (h : ∀ y : ℕ → Y, (∀ᶠ L in atTop, W L (y L)) → ∃ k, ∀ᶠ L in atTop, P k L (y L)) :
    ∃ k : ℕ, ∀ L ≥ k, ∀ y, W L y → P k L y := by
  classical
  by_contra h0
  push Not at h0
  have h1 : ∀ L, ∃ y, (W L y ∨ y = y₀) ∧ ∀ k ≤ L, (∃ x, W L x ∧ ¬ P k L x) → ¬ P k L y := fun L => by
    by_cases h2 : ∃ k ≤ L, ∃ x, W L x ∧ ¬ P k L x
    · obtain ⟨k, hk, hx⟩ := h2
      obtain ⟨y, hy, hy'⟩ := Nat.findGreatest_spec (P := fun k => ∃ x, W L x ∧ ¬ P k L x) hk hx
      exact ⟨y, Or.inl hy, fun l hl hx' h3 => hy' (mono _ _ _ _ (Nat.le_findGreatest hl hx') h3)⟩
    · exact ⟨y₀, Or.inr rfl, fun k hk hx => (h2 ⟨k, hk, hx⟩).elim⟩
  choose y hy hy' using h1
  obtain ⟨k, hk⟩ := h y (h₀.mono fun L h2 => (hy L).elim id fun h3 => h3 ▸ h2)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hk
  obtain ⟨L, hL, x, hx, hx'⟩ := h0 (max N k)
  exact hy' L _ hL ⟨x, hx, hx'⟩ (mono _ _ _ _ (le_max_right _ _) (hN L ((le_max_left _ _).trans hL)))

/-- The bound Ce^{-γL} with C = e^c and γ = e^{-c}; it increases with c. -/
def rho (c : ℝ) (L : ℕ) : ℝ := Real.exp (c - Real.exp (-c) * L)

theorem rho_mono {c c' : ℝ} (h : c ≤ c') (L : ℕ) : rho c L ≤ rho c' L :=
  Real.exp_le_exp.2 (sub_le_sub h (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h)) (Nat.cast_nonneg L)))

theorem le_rho (C : ℝ) {γ : ℝ} (hγ : 0 < γ) : ∃ k : ℕ, ∀ L : ℕ, C * Real.exp (-(γ * L)) ≤ rho k L := by
  obtain ⟨k, hk⟩ := exists_nat_ge (max C (-Real.log γ))
  refine ⟨k, fun L => ?_⟩
  have h1 : C ≤ Real.exp k := by linarith [(le_max_left _ _).trans hk, Real.add_one_le_exp (k:ℝ)]
  have h2 : Real.exp (-(k:ℝ)) ≤ γ := by
    rw [← Real.exp_log hγ]
    exact Real.exp_le_exp.2 (by linarith [(le_max_right C (-Real.log γ)).trans hk])
  unfold rho
  rw [sub_eq_add_neg, Real.exp_add]
  exact mul_le_mul h1 (Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg L)))) (Real.exp_pos _).le
    (Real.exp_pos _).le

/-! ### The change of the law with b -/

theorem boltzmann_le {I : Type} [Fintype I] {e e' : I → ℝ} {δ : ℝ} (h : ∀ i, |e i - e' i| ≤ δ) (i : I) :
    boltzmann e i ≤ Real.exp (2*δ) * boltzmann e' i := by
  have : Nonempty I := ⟨i⟩
  have h1 : Real.exp (e i) ≤ Real.exp δ * Real.exp (e' i) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h i)).2])
  have h2 : ∑ j, Real.exp (e' j) ≤ Real.exp δ * ∑ j, Real.exp (e j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (h j)).1])
  have p2 := Gibbs.sum_weight_pos e'
  unfold Gibbs.boltzmann
  rw [mul_div_assoc', div_le_div_iff₀ (Gibbs.sum_weight_pos e) p2, two_mul, Real.exp_add]
  calc _ ≤ (Real.exp δ * Real.exp (e' i)) * (Real.exp δ * ∑ j, Real.exp (e j)) := mul_le_mul h1 h2 p2.le (by positivity)
    _ = _ := by ring

/-- The levels of the reduced Hamiltonian are at most κ(L+1) in absolute value, where κ depends on Δ and the end fields. -/
theorem level_le (Δ : ℝ) (per : Bool) (a g : ℝ) : ∃ κ : ℝ, 0 ≤ κ ∧ ∀ {m : ℕ → ℕ} (V : ∀ L, Frame L (m L)) (L : ℕ)
    (i : Sector L (m L)), |levelsD Δ per a g V L i| ≤ κ * (L+1) := by
  have h0 := Gibbs.Bond.size_nonneg (-1) 0 Δ
  have h1 := Gibbs.Bond.le_bound (-1) 0 Δ (if per then 0 else a) (if per then 0 else g)
  refine ⟨Gibbs.Bond.bound (-1) 0 Δ (if per then 0 else a) (if per then 0 else g), by linarith, fun {m} V L i => ?_⟩
  have h2 : ‖reducedD Δ per a g L‖ ≤ Gibbs.Bond.bound (-1) 0 Δ (if per then 0 else a) (if per then 0 else g) * (L+1) := by
    have h3 := Gibbs.Bond.exponent_eq 1 0 (if per then 0 else a) (if per then 0 else g) (-1) 0 Δ (if per then a else 0) per
      one_ne_zero L
    simp only [neg_neg, one_smul, zero_smul, add_zero, div_one] at h3
    rw [reducedD_eq, Gibbs.Bond.reduced, ← h3, mul_add, mul_one]
    exact (norm_add_le _ _).trans (add_le_add ((Gibbs.Bond.free_norm _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg L))) (Gibbs.Bond.boundary_norm _ _ _ _ _ _ _ _))
  have h4 := lift_unit (spinBasis (V L)) i
  have h5 : dotProduct (star (liftVector (spinBasis (V L) i)).ofLp)
      ((reducedD Δ per a g L).mulVec (liftVector (spinBasis (V L) i)).ofLp) =
      ⟪liftVector (spinBasis (V L) i), op (reducedD Δ per a g L) (liftVector (spinBasis (V L) i))⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [h5]
  refine (norm_inner_le_norm _ _).trans ?_
  rw [h4, one_mul]
  exact (op_le _ h4).trans h2

/-- The change of a mean with b: if |b-b₀||e_i| ≤ δ, then the mean at b is at most e^{2δ} times the mean at b₀. -/
theorem lint_change {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, Nonempty (ι L)] [∀ L, MeasurableSpace (ι L)]
    [∀ L, DiscreteMeasurableSpace (ι L)] (e : ∀ L, ι L → ℝ) {b b₀ : ℝ} {L : ℕ} {δ : ℝ} (h : ∀ i, |b - b₀| * |e L i| ≤ δ)
    (F : ι L → ℝ≥0∞) : ∫⁻ i, F i ∂lawM (StringsIX.Boundary.thermal b e) L ≤
      ENNReal.ofReal (Real.exp (2*δ)) * ∫⁻ i, F i ∂lawM (StringsIX.Boundary.thermal b₀ e) L := by
  have h1 : ∀ i, boltzmann (fun i => -b * e L i) i ≤ Real.exp (2*δ) * boltzmann (fun i => -b₀ * e L i) i :=
    boltzmann_le fun j => by
      rw [show -b * e L j - -b₀ * e L j = -((b - b₀) * e L j) by ring, abs_neg, abs_mul]
      exact h j
  rw [lint_lawM, lint_lawM, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (h1 i)) _

/-! ### The sequences of joint eigenbases -/

/-- The sequences of joint eigenbases: m_L is the number of down spins, V_L an orthonormal basis of the sector N = m_L and f_L are
the eigenvalue functions.  A is the property of being a joint eigenbasis.  The structure occurs only in the proofs. -/
structure JointSeq (A : ∀ L N, Frame L N → Values L N → Prop) where
  m : ℕ → ℕ
  V : ∀ L, Frame L (m L)
  f : ∀ L, Values L (m L)
  ne : ∀ L, Nonempty (Sector L (m L))
  adm : ∀ L, A L (m L) (V L) (f L)

attribute [instance] JointSeq.ne

variable {A : ∀ L N, Frame L N → Values L N → Prop} (hex : ∀ L N, ∃ V f, A L N V f)

include hex in
theorem exists_seq : ∃ y : JointSeq A, ∀ L : ℕ, 2 ≤ L → 1/4 * (L:ℝ) ≤ y.m L ∧ (y.m L:ℝ) ≤ (1-1/4) * L := by
  choose V f h using fun L => hex L (L/2)
  refine ⟨⟨fun L => L/2, V, f, fun L => Q.Generic.sector_index_nonempty (Nat.div_le_self L 2), h⟩, fun L hL => ?_⟩
  have h1 : (((L/2 : ℕ) : ℝ)) * 2 ≤ L := by exact_mod_cast Nat.div_mul_le_self L 2
  have h2 : (L:ℝ) ≤ ((L/2 : ℕ) : ℝ) * 2 + 1 := by exact_mod_cast (show L ≤ L/2*2+1 by omega)
  have h3 : (2:ℝ) ≤ L := by exact_mod_cast hL
  dsimp only
  constructor <;> linarith

/-- E|F(ζ)| ≤ r for every ζ ∈ K, and |F(ζ)| ≤ r for all ζ ∈ K except on a set of probability at most r. -/
def SmallOn {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Ω → ℂ → ℂ) (K : Set ℂ) (r : ℝ) : Prop :=
  (∀ ζ ∈ K, ∫⁻ ω, ‖F ω ζ‖ₑ ∂P ≤ ENNReal.ofReal r) ∧ P {ω | ¬ ∀ ζ ∈ K, ‖F ω ζ‖ ≤ r} ≤ ENNReal.ofReal r

/-- If these estimates hold with r = Ce^{-γL} for all large L, then the probabilities tend to zero. -/
theorem SmallOn.tendsto {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] {P : ∀ L, Measure (Ω L)} {F : ∀ L, Ω L → ℂ → ℂ} {K : Set ℂ}
    {C γ : ℝ} (hγ : 0 < γ) (h : ∀ᶠ L : ℕ in atTop, SmallOn (P L) (F L) K (C * Real.exp (-(γ * L)))) :
    Tendsto (fun L => P L {ω | ¬ ∀ ζ ∈ K, ‖F L ω ζ‖ ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  have h1 := ENNReal.tendsto_ofReal (Inv.rate_zero C hγ)
  rw [ENNReal.ofReal_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 (Eventually.of_forall fun _ => zero_le)
    (h.mono fun L h2 => h2.2)

theorem sum_le {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
    {w : StringsIX.Prob.Weights ι} {L : ℕ} {F : ι L → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∫⁻ i, ‖F i‖ₑ ∂lawM w L ≤ ENNReal.ofReal C) :
    ∑ i, w.p L i * ‖F i‖ ≤ C := by
  refine (ENNReal.ofReal_le_ofReal_iff hC).1 (le_trans (le_of_eq ?_) h)
  rw [lint_lawM, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (w.pos L i) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (w.pos L i), ofReal_norm]

section Core
variable {Δ : ℝ} {per : Bool} {a g : ℝ} {F : ℕ → (ℂ → ℂ) → ℂ → ℂ} {O : Set ℂ} (hO : IsOpen O)
  (han : ∀ L N V f, A L N V f → ∀ i, DifferentiableOn ℂ (F L (f i)) O)
  (hmean : ∀ (b : ℝ) (K : Set ℂ), IsCompact K → K ⊆ O → ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L))
    (f : Inversion.Reorder.Fusion.Ends.Values m) [∀ L, Nonempty (Sector L (m L))], (∀ L, A L (m L) (V L) (f L)) → Interior m →
    ∃ C γ : ℝ, 0 < γ ∧ ∀ᶠ L : ℕ in atTop, ∀ ζ ∈ K,
      ∫⁻ i, ‖F L (f L i) ζ‖ₑ ∂gibbsD Δ per a g V b L ≤ ENNReal.ofReal (C * Real.exp (-(γ * L))))

include hex hmean in
/-- The means: one constant for all sequences and all b in [-β,β], ε ≤ 1/4. -/
theorem mean_core {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1/4) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ c : ℝ, ∀ b ∈ Icc (-β) β, ∀ L : ℕ, c ≤ L → ∀ y : JointSeq A, ε * L ≤ y.m L ∧ (y.m L:ℝ) ≤ (1-ε) * L → ∀ ζ ∈ K,
      ∫⁻ i, ‖F L (y.f L i) ζ‖ₑ ∂gibbsD Δ per a g y.V b L ≤ ENNReal.ofReal (rho c L) := by
  refine compact_const isCompact_Icc (P := fun c b => ∀ L : ℕ, c ≤ L → ∀ y : JointSeq A, ε * L ≤ y.m L ∧ (y.m L:ℝ) ≤ (1-ε) * L →
      ∀ ζ ∈ K, ∫⁻ i, ‖F L (y.f L i) ζ‖ₑ ∂gibbsD Δ per a g y.V b L ≤ ENNReal.ofReal (rho c L))
    (fun c c' b h1 h2 L hL y hy ζ hζ => (h2 L (h1.trans hL) y hy ζ hζ).trans (ENNReal.ofReal_le_ofReal (rho_mono h1 L)))
    fun b₀ _ => ?_
  obtain ⟨y₀, h₀⟩ := exists_seq hex
  obtain ⟨k, hk⟩ := one_const (fun L (y : JointSeq A) => ε * L ≤ y.m L ∧ (y.m L:ℝ) ≤ (1-ε) * L) y₀
    ((eventually_ge_atTop 2).mono fun L hL => by
      have h1 := h₀ L hL
      have h2 : (0:ℝ) ≤ L := Nat.cast_nonneg L
      constructor <;> nlinarith)
    (fun k L y => ∀ ζ ∈ K, ∫⁻ i, ‖F L (y.f L i) ζ‖ₑ ∂gibbsD Δ per a g y.V b₀ L ≤ ENNReal.ofReal (rho k L))
    (fun k k' L y h1 h2 ζ hζ => (h2 ζ hζ).trans (ENNReal.ofReal_le_ofReal (rho_mono (Nat.cast_le.2 h1) L)))
    fun y hy => by
      obtain ⟨C, γ, hγ, h1⟩ := hmean b₀ K hK hKO (fun L => (y L).m L) (fun L => (y L).V L) (fun L => (y L).f L)
        (fun L => (y L).adm L) ⟨ε, hε, hy⟩
      obtain ⟨k, hk⟩ := le_rho C hγ
      exact ⟨k, h1.mono fun L h2 ζ hζ => (h2 ζ hζ).trans (ENNReal.ofReal_le_ofReal (hk L))⟩
  obtain ⟨κ, hκ, h1⟩ := level_le Δ per a g
  have hδ : 0 < Real.exp (-(k:ℝ)) / (4*(κ+1)) := by positivity
  refine ⟨k+1, ?_⟩
  filter_upwards [Metric.ball_mem_nhds b₀ hδ] with b hb L hL y hy ζ hζ
  rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hb
  have hL' : k ≤ L := by exact_mod_cast (by linarith : (k:ℝ) ≤ L)
  have h2 : ∀ i, |b - b₀| * |levelsD Δ per a g y.V L i| ≤ Real.exp (-(k:ℝ)) / 4 * (L+1) := fun i => by
    have h3 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    calc _ ≤ |b - b₀| * (κ * (L+1)) := mul_le_mul_of_nonneg_left (h1 y.V L i) (abs_nonneg _)
      _ ≤ |b - b₀| * (κ + 1) * (L+1) := by rw [mul_assoc]; gcongr; linarith
      _ ≤ _ := by gcongr; linarith
  refine (lint_change (levelsD Δ per a g y.V) h2 _).trans ((mul_le_mul_right (hk L hL' y hy ζ hζ) _).trans ?_)
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold rho
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have h4 : Real.exp (-((k:ℝ)+1)) * 2 ≤ Real.exp (-(k:ℝ)) := by
    calc _ ≤ Real.exp (-((k:ℝ)+1)) * Real.exp 1 := by gcongr; linarith [Real.add_one_le_exp (1:ℝ)]
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h5 : Real.exp (-(k:ℝ)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (Nat.cast_nonneg k))
  have h6 : Real.exp (-((k:ℝ)+1)) * 2 * L ≤ Real.exp (-(k:ℝ)) * L := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg L)
  linarith

include hO hex han hmean in
/-- The means and the probabilities: one pair C, γ and one length L₀ for all sequences m_L, V_L, f_L of joint eigenbases with
ε ≤ m_L/L ≤ 1-ε and all b with |b| ≤ β. -/
theorem uniform_core {ε : ℝ} (hε : 0 < ε) (β : ℝ) {K : Set ℂ} (hK : IsCompact K) (hKO : K ⊆ O) :
    ∃ C γ : ℝ, 0 < γ ∧ ∃ L₀ : ℕ, ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, A L (m L) (V L) (f L)) → ∀ L ≥ L₀, ε * L ≤ m L → (m L:ℝ) ≤ (1-ε) * L →
      ∀ b : ℝ, |b| ≤ β → SmallOn (gibbsD Δ per a g V b L) (fun i => F L (f L i)) K (C * Real.exp (-(γ * L))) := by
  obtain ⟨K', hK', hKi, hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨c, hc⟩ := mean_core hex hmean (lt_min hε (by norm_num : (0:ℝ) < 1/4)) (min_le_right ε _) β hK' hKO'
  obtain ⟨A₀, hA₀, hA⟩ := Inversion.compact_estimate hK isOpen_interior hKi
  have hcp := Real.exp_pos c
  refine ⟨Real.exp c + 2*A₀*Real.exp c + 1, Real.exp (-c) / 2, by positivity, ⌈c⌉₊, fun m V f _ hF L hL h1 h2 b hb => ?_⟩
  have hn : (0:ℝ) ≤ L := Nat.cast_nonneg L
  have hW : min ε (1/4) * L ≤ m L ∧ (m L:ℝ) ≤ (1 - min ε (1/4)) * L := by
    have := mul_le_mul_of_nonneg_right (min_le_left ε (1/4)) hn
    constructor <;> linarith
  have h3 := hc b (abs_le.1 hb) L (Nat.ceil_le.1 hL) ⟨m, V, f, inferInstance, hF⟩ hW
  set T := Real.exp (-(Real.exp (-c) / 2 * L)) with hT
  have hT0 : 0 < T := Real.exp_pos _
  have hT1 : T ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have h4 : rho c L = Real.exp c * (T * T) := by
    unfold rho; rw [hT, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hC : T ≤ (Real.exp c + 2*A₀*Real.exp c + 1) * T := le_mul_of_one_le_left hT0.le (by nlinarith [mul_nonneg hA₀ hcp.le])
  refine ⟨fun ζ hζ => (h3 ζ (interior_subset (hKi hζ))).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
  · rw [h4]
    have h5 : T * T ≤ T := mul_le_of_le_one_left hT0.le hT1
    nlinarith [mul_nonneg hA₀ hcp.le, mul_le_mul_of_nonneg_left h5 hcp.le, mul_nonneg (mul_nonneg hA₀ hcp.le) hT0.le]
  · let w := StringsIX.Boundary.thermal b (levelsD Δ per a g V)
    have h5 : ∀ ζ ∈ interior K', ∑ i, w.p L i * ‖F L (f L i) ζ‖ ≤ rho c L := fun ζ hζ =>
      sum_le (Real.exp_pos _).le (h3 ζ (interior_subset hζ))
    have h6 := hA (w.p L) (fun i => F L (f L i)) (t := T/2) (w.pos L)
      (fun i => (han _ _ _ _ (hF L) i).mono (interior_subset.trans hKO')) h5
    refine (measure_mono fun i hi => ?_).trans ((lawM_le_bad (w := w) (F := fun i => F L (f L i)) (K := K)
      (half_lt_self hT0)).trans (ENNReal.ofReal_le_ofReal ?_))
    · obtain ⟨ζ, hζ, h7⟩ := not_forall₂.1 hi
      exact ⟨ζ, hζ, hC.trans (not_le.1 h7).le⟩
    · rw [h4] at h6
      have h8 : Inversion.bad (w.p L) (fun i => F L (f L i)) K (T/2) ≤ 2 * A₀ * Real.exp c * T := by
        refine le_of_mul_le_mul_left ?_ (half_pos hT0)
        calc _ ≤ _ := h6
          _ = _ := by ring
      nlinarith [mul_nonneg hA₀ hcp.le]
end Core

include hex in
/-- The norm of a matrix G_L(ζ) that has the eigenvalue F(ζ) at the vectors of every joint eigenbasis: one bound C for all lengths
and all joint eigenbases, without a condition on m_L/L.  Hence |F(ζ)| ≤ C. -/
theorem norm_core {G : ∀ L, ℂ → Product.Physical L} {F : ℕ → (ℂ → ℂ) → ℂ → ℂ} {K : Set ℂ}
    (h : ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m) [∀ L, Nonempty (Sector L (m L))],
      (∀ L, A L (m L) (V L) (f L)) → Interior m → ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖G L ζ‖ ≤ C ∧
        ∀ i, op (G L ζ) (liftVector (lifted V L i)) = F L (f L i) ζ • liftVector (lifted V L i)) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖G L ζ‖ ≤ C ∧ ∀ (m : ℕ → ℕ) (V : ∀ L, Frame L (m L)) (f : Inversion.Reorder.Fusion.Ends.Values m)
      [∀ L, Nonempty (Sector L (m L))], (∀ L, A L (m L) (V L) (f L)) → ∀ i,
        op (G L ζ) (liftVector (lifted V L i)) = F L (f L i) ζ • liftVector (lifted V L i) ∧ ‖F L (f L i) ζ‖ ≤ C := by
  classical
  obtain ⟨y₀, h₀⟩ := exists_seq hex
  obtain ⟨C, hC⟩ := h y₀.m y₀.V y₀.f y₀.adm ⟨1/4, by norm_num, eventually_atTop.2 ⟨2, h₀⟩⟩
  refine ⟨C, fun ζ hζ L => ⟨(hC ζ hζ L).1, fun m V f _ hF i => ?_⟩⟩
  -- the sequence that is equal to m, V, f at the length L and to y₀ at all other lengths
  let y : ℕ → JointSeq A := fun n => if n = L then ⟨m, V, f, inferInstance, hF⟩ else y₀
  obtain ⟨C', hC'⟩ := h (fun n => (y n).m n) (fun n => (y n).V n) (fun n => (y n).f n) (fun n => (y n).adm n) ⟨1/4, by norm_num,
    eventually_atTop.2 ⟨max 2 (L+1), fun n hn => by
      change 1/4 * (n:ℝ) ≤ (y n).m n ∧ ((y n).m n : ℝ) ≤ (1-1/4) * n
      rw [show y n = y₀ from ite_eq_right (by have := (le_max_right _ _).trans hn; omega)]
      exact h₀ n ((le_max_left _ _).trans hn)⟩⟩
  let E : JointSeq A → Prop := fun x => ∀ i,
    op (G L ζ) (liftVector (lifted x.V L i)) = F L (x.f L i) ζ • liftVector (lifted x.V L i)
  have h1 : E (y L) := (hC' ζ hζ L).2
  rw [show y L = ⟨m, V, f, inferInstance, hF⟩ from ite_eq_left rfl] at h1
  exact ⟨h1 i, (eigen_le (lift_unit _ _) (h1 i)).trans (hC ζ hζ L).1⟩

#print axioms uniform_core
#print axioms norm_core
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
