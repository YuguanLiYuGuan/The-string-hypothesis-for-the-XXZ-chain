import AnnalsGibbs.ClaudeTBAPairs

/-!
The density of the available positions (13b_precision.tex:10-13, 60-62, 76-79 and 87-88).

The positions of a type U on a compact interval are the points x at which rL Re p_U(x) ∈ ℤ + 1/2, that is Ψ_U/|Ψ_U| = -1, see
`PosPsi`.  By (6.1) the derivative of Re p_U tends to T_U uniformly.  Therefore the number of positions in an interval [a,b],
divided by rL, tends to ∫_a^b T_U, uniformly in the intervals inside [x₁,x₂], and the distances of the positions are at least c/L.

Main results.
- `card_pos`: a continuous strictly increasing phase P has P(b) - P(a) positions in [a,b], up to an error at most one.
- `density`: P_L'/n_L → f uniformly implies that the number of positions in [a,b] divided by n_L tends to ∫_a^b f.
- `density_psi`, `density_likely`: the same for the positions of Ψ_L under the limit of 𝔇Ψ_L, and in probability.
- `density_isotropic`, `density_easyAxis`, `density_ordinary`: the types with a successor under the premises of (6.1) in
  ClaudeTBAPsiD, for both kinds of ends.  The terminal pair is in ClaudeTBAGapC2.
- `HasDens.per_L`: the density per L is r times the density per rL, r = 2 for open chains.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Pairs

/-! ### One phase -/

/-- A continuous strictly increasing phase P has P(b) - P(a) positions in [a,b], up to an error at most one. -/
theorem card_pos {P : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hc : ContinuousOn P (Icc a b)) (hm : StrictMonoOn P (Icc a b)) :
    (Pos P a b).Finite ∧ |((Pos P a b).ncard : ℝ) - (P b - P a)| ≤ 1 := by
  set A := Finset.Icc ⌈P a - 1/2⌉ ⌊P b - 1/2⌋ with hA
  have e : P '' Pos P a b = (fun m : ℤ => (m:ℝ) + 1/2) '' (A : Set ℤ) := by
    ext y
    constructor
    · rintro ⟨x, ⟨hx, m, hm'⟩, rfl⟩
      have h1 := hm.monotoneOn (left_mem_Icc.2 hab) hx hx.1
      have h2 := hm.monotoneOn hx (right_mem_Icc.2 hab) hx.2
      refine ⟨m, ?_, hm'.symm⟩
      rw [hA, Finset.coe_Icc]
      exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
    · rintro ⟨m, hm', rfl⟩
      rw [hA, Finset.coe_Icc] at hm'
      have h1 := Int.ceil_le.1 hm'.1
      have h2 := Int.le_floor.1 hm'.2
      obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hc (show (m:ℝ) + 1/2 ∈ Icc (P a) (P b) from ⟨by linarith, by linarith⟩)
      exact ⟨x, ⟨hx, m, e⟩, e⟩
  have hinj : InjOn P (Pos P a b) := hm.injOn.mono fun x hx => hx.1
  have hinj2 : Function.Injective fun m : ℤ => (m:ℝ) + 1/2 := fun m m' h => by simpa using h
  refine ⟨Finite.of_finite_image (by rw [e]; exact A.finite_toSet.image _) hinj, ?_⟩
  have h3 : (Pos P a b).ncard = (⌊P b - 1/2⌋ + 1 - ⌈P a - 1/2⌉).toNat := by
    rw [← hinj.ncard_image, e, ncard_image_of_injective _ hinj2, ncard_coe_finset, hA, Int.card_Icc]
  have h4 : P a ≤ P b := hm.monotoneOn (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  have h5 : ⌈P a - 1/2⌉ ≤ ⌊P b - 1/2⌋ + 1 := Int.ceil_le.2 (by
    push_cast; linarith [Int.lt_floor_add_one (P b - 1/2)])
  have h6 : ((Pos P a b).ncard : ℝ) = ⌊P b - 1/2⌋ + 1 - ⌈P a - 1/2⌉ := by
    have h7 : (((⌊P b - 1/2⌋ + 1 - ⌈P a - 1/2⌉).toNat : ℤ) : ℝ) = ((⌊P b - 1/2⌋ + 1 - ⌈P a - 1/2⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [h3]
    push_cast at h7
    exact h7
  rw [h6, abs_le]
  constructor <;> linarith [Int.floor_le (P b - 1/2), Int.lt_floor_add_one (P b - 1/2), Int.le_ceil (P a - 1/2),
    Int.ceil_lt_add_one (P a - 1/2)]

/-- The points of A have distances at least δ. -/
def Sep (A : Set ℝ) (δ : ℝ) : Prop := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|

/-- The set A has the density f on [u,v] per n up to ε: for every interval [a,b] inside [u,v] the number of points of A in [a,b]
divided by n differs from ∫_a^b f by at most ε. -/
def HasDens (A : Set ℝ) (n ε : ℝ) (f : ℝ → ℝ) (u v : ℝ) : Prop :=
  ∀ a ∈ Icc u v, ∀ b ∈ Icc u v, a ≤ b → (A ∩ Icc a b).Finite ∧ |((A ∩ Icc a b).ncard : ℝ) / n - ∫ x in a..b, f x| ≤ ε

/-- The density per L is r times the density per rL (13b_precision.tex:12-13: doubled per L on the open half line, r = 2). -/
theorem HasDens.per_L {A : Set ℝ} {r L : ℕ} {ε u v : ℝ} {f : ℝ → ℝ} (hr : 0 < r) (h : HasDens A (r * L : ℕ) ε f u v) :
    HasDens A L (r * ε) (fun x => r * f x) u v := fun a ha b hb hab => by
  obtain ⟨h1, h2⟩ := h a ha b hb hab
  refine ⟨h1, ?_⟩
  have hr0 : (0:ℝ) < r := by exact_mod_cast hr
  have e : ((A ∩ Icc a b).ncard : ℝ) / L - ∫ x in a..b, (r:ℝ) * f x =
      r * (((A ∩ Icc a b).ncard : ℝ) / (r * L : ℕ) - ∫ x in a..b, f x) := by
    rw [intervalIntegral.integral_const_mul, mul_sub, Nat.cast_mul, div_mul_eq_div_div_swap, mul_div_cancel₀ _ hr0.ne']
  rw [e, abs_mul, abs_of_pos hr0]
  exact mul_le_mul_of_nonneg_left h2 hr0.le

theorem pos_inter {P : ℝ → ℝ} {u v a b : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) : Pos P u v ∩ Icc a b = Pos P a b := by
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨ha.1.trans h.1.1, h.1.2.trans hb.2⟩, h.2⟩, h.1⟩⟩

theorem posPsi_inter {Ψ : ℂ → ℂ} {u v a b s : ℝ} (ha : a ∈ Icc u v) (hb : b ∈ Icc u v) :
    PosPsi Ψ u v s ∩ Icc a b = PosPsi Ψ a b s := by
  ext x
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨⟨ha.1.trans h.1.1, h.1.2.trans hb.2⟩, h.2⟩, h.1⟩⟩

section Limit
variable {ι : Type*} {F : Filter ι} {n : ι → ℝ} {f : ℝ → ℝ} {u v s σ : ℝ}

/-- **The density of the positions** (13b_precision.tex:87-88).  If P_L'/n_L → f uniformly on [u,v], where f is continuous and
positive and n_L → ∞, then the number of positions of P_L in [a,b] divided by n_L tends to ∫_a^b f, uniformly in the intervals
[a,b] inside [u,v]. -/
theorem density {P : ι → ℝ → ℝ} (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) (hn : Tendsto n F atTop)
    (hP : Phases F n P f u v) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L in F, HasDens (Pos (P L) u v) (n L) ε f u v := by
  obtain ⟨c, C, hc, hC, hb⟩ := exists_bounds hf hf0
  have hη : 0 < min c (ε / (2 * (|v - u| + 1))) := lt_min hc (by positivity)
  filter_upwards [hP.near hη, hn.eventually_ge_atTop (max 1 (2/ε))] with L h1 h2 a ha b hb' hab
  set η := min c (ε / (2 * (|v - u| + 1))) with hηd
  have hn0 : 0 < n L := one_pos.trans_le ((le_max_left _ _).trans h2)
  obtain ⟨P', h3, h4⟩ := h1.bd hn0 (min_le_left _ _) hb
  have hs : Icc a b ⊆ Icc u v := Icc_subset_Icc ha.1 hb'.2
  have hmono : StrictMonoOn (P L) (Icc a b) := fun x hx y hy hxy => by
    have h5 := (h3.incr (hs hx) (hs hy) hxy.le).1
    have h6 : 0 < c * n L * (y - x) := mul_pos (mul_pos hc hn0) (sub_pos.2 hxy)
    linarith
  obtain ⟨g1, g2⟩ := card_pos hab (fun x hx => (h3.der x (hs hx)).continuousWithinAt.mono hs) hmono
  rw [pos_inter ha hb']
  refine ⟨g1, ?_⟩
  -- the mean value theorem for P/n - ∫ f
  have hint : ∀ x ∈ Icc u v, IntervalIntegrable f volume u x := fun x hx =>
    (hf.mono (by rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2)).intervalIntegrable
  have hG : ∀ x ∈ Icc u v, HasDerivWithinAt (fun x => P L x / n L - ∫ t in u..x, f t) (P' x / n L - f x) (Icc u v) x :=
    fun x hx => by
      have : Fact (x ∈ Icc u v) := ⟨hx⟩
      exact ((h3.der x hx).div_const _).sub (intervalIntegral.integral_hasDerivWithinAt_right (t := Icc u v) (hint x hx)
        ⟨Icc u v, self_mem_nhdsWithin, hf.aestronglyMeasurable measurableSet_Icc⟩ (hf x hx))
  have key := (convex_Icc u v).norm_image_sub_le_of_norm_hasDerivWithin_le hG
    (fun x hx => by rw [Real.norm_eq_abs]; exact h4 x hx) ha hb'
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hab)] at key
  have e1 : ∫ x in a..b, f x = (∫ t in u..b, f t) - ∫ t in u..a, f t :=
    (intervalIntegral.integral_interval_sub_left (hint b hb') (hint a ha)).symm
  have e2 : ((Pos (P L) a b).ncard : ℝ) / n L - ∫ x in a..b, f x =
      (((Pos (P L) a b).ncard : ℝ) - (P L b - P L a)) / n L +
        ((P L b / n L - ∫ t in u..b, f t) - (P L a / n L - ∫ t in u..a, f t)) := by rw [e1]; ring
  have h5 : |(((Pos (P L) a b).ncard : ℝ) - (P L b - P L a)) / n L| ≤ ε / 2 := by
    rw [abs_div, abs_of_pos hn0, div_le_iff₀ hn0]
    have h6 := mul_le_mul_of_nonneg_left ((le_max_right 1 (2/ε)).trans h2) (half_pos hε).le
    have h7 : ε / 2 * (2 / ε) = 1 := by field_simp
    linarith
  have h6 : η * (b - a) ≤ ε / 2 := by
    have h7 : b - a ≤ |v - u| + 1 := by linarith [ha.1, hb'.2, le_abs_self (v - u)]
    have h8 : η * (b - a) ≤ ε / (2 * (|v - u| + 1)) * (|v - u| + 1) :=
      mul_le_mul (min_le_right _ _) h7 (sub_nonneg.2 hab) (by positivity)
    have h9 : ε / (2 * (|v - u| + 1)) * (|v - u| + 1) = ε / 2 := by
      have : |v - u| + 1 ≠ 0 := by positivity
      field_simp
    linarith
  rw [e2]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- **The density and the spacing of the positions of Ψ_L** (13b_precision.tex:60-62, 76-79 and 87-88).  Let σ = ±1, let Ψ_L be
holomorphic without zeros near the segment [u,v] - is for large L, and let 𝔇Ψ_L = (πn_L)⁻¹ ∂_y log|Ψ_L| converge to -2σf uniformly
on it.  Then the positions of Ψ_L have distances at least c/n_L, and their number in [a,b] divided by n_L tends to ∫_a^b f,
uniformly in the intervals [a,b] inside [u,v]. -/
theorem density_psi {Ψ : ι → ℂ → ℂ} (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x) (hn : Tendsto n F atTop)
    (hσ : σ = 1 ∨ σ = -1) (h : ∀ᶠ L in F, Regular (Ψ L) u v s)
    (h' : TendstoUniformlyOn (fun L (x : ℝ) => Har.DD (n L) (Ψ L) ((x:ℂ) - s * Complex.I)) (fun x => -2 * σ * f x) F (Icc u v)) :
    (∃ c : ℝ, 0 < c ∧ ∀ᶠ L in F, Sep (PosPsi (Ψ L) u v s) (c / n L)) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ L in F, HasDens (PosPsi (Ψ L) u v s) (n L) ε f u v := by
  obtain ⟨P, hP, e⟩ := phases_psi hσ h h'
  obtain ⟨c, C, hc, -, h1⟩ := positions hf hf0 hn hP
  refine ⟨⟨c, hc, ?_⟩, fun ε hε => ?_⟩
  · filter_upwards [h1, e] with L h2 h3
    rw [← h3.1]; exact h2.1
  · filter_upwards [density hf hf0 hn hP hε, e] with L h2 h3
    rw [← h3.1]; exact h2

open Raw (likely)
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) {N : ℕ → ℝ}

/-- `density_psi` in probability: with probability tending to one the positions of the random functions Ψ_L have distances at
least c/N_L, and their numbers divided by N_L differ from the integrals of f by at most ε in all intervals inside [u,v]. -/
theorem density_likely {Ψ : ∀ L, Ω L → ℂ → ℂ} (hf : ContinuousOn f (Icc u v)) (hf0 : ∀ x ∈ Icc u v, 0 < f x)
    (hN : Tendsto N atTop atTop) (hσ : σ = 1 ∨ σ = -1)
    (h1 : Tendsto (fun L => ℙ L {ω | ¬ Regular (Ψ L ω) u v s}) atTop (𝓝 0))
    (h2 : ∀ η : ℝ, 0 < η → Tendsto (fun L => ℙ L {ω | ∃ x ∈ Icc u v,
      η ≤ |Har.DD (N L) (Ψ L ω) ((x:ℂ) - s * Complex.I) - -2 * σ * f x|}) atTop (𝓝 0)) :
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => ℙ L {ω | ¬ Sep (PosPsi (Ψ L ω) u v s) (c / N L)}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => ℙ L {ω | ¬ HasDens (PosPsi (Ψ L ω) u v s) (N L) ε f u v}) atTop (𝓝 0) :=
  density_psi (F := likely ℙ) (n := fun a : Σ L, Ω L => N a.1) (Ψ := fun a => Ψ a.1 a.2) hf hf0 (tendsto_fst_likely ℙ hN) hσ h1
    (unif_likely ℙ (X := fun L ω x => Har.DD (N L) (Ψ L ω) ((x:ℂ) - s * Complex.I)) h2)

end Limit

/-! ### The positions of Ψ_U -/

section PsiU
open Har Seg Lim Axis InnerProductSpace

variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)] {F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ} {x₁ x₂ τ : ℝ}

/-- **The density of the available positions at Δ = 1** (13b_precision.tex:10-13, 76-79, 87-88).  With probability tending to
one the positions of Ψ_{j+1} in [x₁,x₂] have distances at least c/(rL), and their number in every interval [a,b] inside [x₁,x₂],
divided by rL, differs from ∫_a^b T_{j+1} by at most ε. Premises: l, T solve (4.2), (4.3) at (b,z); I_j are functions with the
data (3.16), harmonic in the strip, zero at y = 0 and with the normal derivative πX_j; the number of roots divided by rL
converges in probability to a constant ν; (3.15); with probability tending to one the functions F_ij in Ψ_{j+1} are holomorphic
without zeros near the interval (from Proposition 3.2); (x₁-τ,x₂+τ) does not contain 0. -/
theorem density_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0) (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) w.re w.im) {w | |w.im| < 1})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * lineModel.XAx (holes l T) (n+2) x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1) (j : ℕ) (hτ : 0 < τ)
    (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h id (fun _ => 1) Complex.I L) (Qline (r L ω)) 1 (arcsO (j+1) 1)
      (Rect x₁ x₂ ((j+3:ℕ)*1) τ) (F L ω)}) atTop (𝓝 0)) :
    let A := fun L ω => PosPsi (PsiO (e.h id (fun _ => 1) Complex.I L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*1)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (T (j+1)) x₁ x₂}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hl' := hl
  have hT' := hT
  rw [← hs] at hl' hT'
  have hj := dens_isotropic hl' hT' (show 1 ≤ j+1 by omega)
  obtain ⟨a1, a2⟩ := DPsi_isotropic hl hT h1 hI h0 hd e P r hν h315 j hτ hx hZ
  exact density_likely P (N := fun L => ((e.r * L : ℕ) : ℝ)) hj.1.continuousOn (fun x _ => hj.2 x)
    (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Or.inl rfl)
    (prob_mono hZ fun L ω => psiO_regular (s := id) (c := fun _ => 1) (η := Complex.I) e differentiable_id
      (differentiable_const _) Complex.I_re hτ fun w hw => reg_line (hx _ hw.1))
    (fun η hη => by simpa only [a1, mul_one] using a2 η hη)

/-- **The density of the available positions for Δ > 1**: the statement of `density_isotropic` with the same
premises on the circle, for an interval (x₁-τ,x₂+τ) in (0,2π) that does not contain π. -/
theorem density_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (h1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, HarmonicOnNhd (fun w : ℂ => I (n+2) (w.re : Circ) w.im) {w | |w.im| < Real.arcosh Δ})
    (h0 : ∀ n x, I (n+2) x 0 = 0) (hd : ∀ n x, HasDerivAt (I (n+2) x) (π * (circleModel Δ hΔ).XAx (holes l T) (n+2) x) 0)
    (e : Ends) {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π)))
      (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (j : ℕ) (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), 0 < x ∧ x < 2*π ∧ x ≠ π)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (Qcirc (r L ω))
      (Real.arcosh Δ) (arcsO (j+1) 1) (Rect x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ) τ) (F L ω)}) atTop (𝓝 0)) :
    let A := fun L ω =>
      PosPsi (PsiO (e.h Complex.sin Complex.cos (Real.arcosh Δ * Complex.I) L) (F L ω) (j+1) 1) x₁ x₂ ((j+3:ℕ)*Real.arcosh Δ)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (fun x => T (j+1) (x : Circ)) x₁ x₂})
        atTop (𝓝 0) := by
  have hj := dens_easyAxis hΔ hl hT (show 1 ≤ j+1 by omega)
  obtain ⟨a1, a2⟩ := DPsi_easyAxis hΔ hl hT h1 hI h0 hd e P r hν h315 j hτ hx hZ
  exact density_likely P (N := fun L => ((e.r * L : ℕ) : ℝ)) hj.1.continuousOn (fun x _ => hj.2 x)
    (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Or.inl rfl)
    (prob_mono hZ fun L ω => psiO_regular e Complex.differentiable_sin Complex.differentiable_cos (sin_eta _) hτ fun w hw =>
      reg_circ (Har.sin_ne (hx _ hw.1).1 (hx _ hw.1).2.1 (hx _ hw.1).2.2))
    (fun η hη => by simpa only [a1, mul_one] using a2 η hη)

open Ang Plane in
/-- **The density of the available positions for 0 ≤ Δ < 1, rows with a successor**: the statement of `density_isotropic` for a
row R of a table of length Λ ≤ ∞, R + 1 ≤ Λ.  Rational and irrational angles are included.  Premises: T solves (4.22), (4.23) at
(b,z); I_j are functions with the data (3.16), harmonic in the strip, zero at y = 0 and with the normal derivative πX_j; the roots
are invariant under conjugation with multiplicity; the number of roots divided by rL converges in probability to a constant ν;
(3.15); with probability tending to one the functions F_ij in Ψ_R are holomorphic without zeros near the interval (from
Proposition 3.2); (x₁-τ,x₂+τ) does not contain 0. -/
theorem density_ordinary {α : ℝ} {Λ : ℕ∞} (hL : IsLen α Λ) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, I j x 0 = 0)
    (hId : ∀ j : ℕ, 1 ≤ j → (j:ℕ∞) ≤ Λ → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i))) {ν : ℝ}
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp Λ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    {R : ℕ} (h1 : 1 ≤ R) (h2 : ((R+1:ℕ):ℕ∞) ≤ Λ) (hτ : 0 < τ) (hx : ∀ x ∈ Ioo (x₁ - τ) (x₂ + τ), x ≠ 0)
    (hZ : Tendsto (fun L => P L {ω | ¬ ZeroFree (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)
      (arcsO (row α R).u (row α R).v) (Rect x₁ x₂ (hgtO α R) τ) (F L ω)}) atTop (𝓝 0)) :
    let A := fun L ω =>
      PosPsi (PsiO (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (F L ω) (row α R).u (row α R).v) x₁ x₂ (hgtO α R)
    (∃ c : ℝ, 0 < c ∧ Tendsto (fun L => P L {ω | ¬ Sep (A L ω) (c / (e.r * L : ℕ))}) atTop (𝓝 0)) ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ¬ HasDens (A L ω) (e.r * L : ℕ) ε (TE α b z R) x₁ x₂}) atTop (𝓝 0) := by
  obtain ⟨a1, a2⟩ := DPsi_ordinary P hL b z hI hI0 hId e r hr hν h315 h1 h2 hτ hx hZ
  exact density_likely P (N := fun L => ((e.r * L : ℕ) : ℝ)) (Plane.tot α b z R).fn.continuous.continuousOn
    (fun x _ => (pos_all hL.pos hL.le_half b z R h1 (hL.eq_len ▸ ((by exact_mod_cast Nat.le_succ R :
      (R:ℕ∞) ≤ ((R+1:ℕ):ℕ∞)).trans h2)) x).1)
    (tendsto_natCast_atTop_atTop.comp e.tendsto_rL) (Ang.sg_cases α R)
    (prob_mono hZ fun L ω => psiO_regular e Complex.differentiable_sinh Complex.differentiable_cosh (sinh_eta _) hτ fun w hw =>
      reg_plane (hx _ hw.1))
    (fun η hη => by simpa only [a1, neg_mul] using a2 η hη)

end PsiU

#print axioms card_pos
#print axioms density
#print axioms density_psi
#print axioms density_likely
#print axioms HasDens.per_L
#print axioms density_isotropic
#print axioms density_easyAxis
#print axioms density_ordinary
end XXZ.AnnalsGibbs.TBA.Pairs
end
