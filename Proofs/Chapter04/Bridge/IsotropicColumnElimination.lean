import Bridge.PairAxisResp

/-!
The common neighbourhood and the elimination of Section 4.2 for the columns of Section 3.3 with Δ ≥ 1 (07_thermal.tex:4-56,
05_column.tex:89-118).

`ColLine` (Δ = 1, η = i) and `ColCirc` (Δ > 1, η = it, t = arcosh Δ) are the two kinds of columns that the paper uses, with
their transfer eigenvalues 𝒯_D on the leading eigenline and the reduced ones 𝒯̃_D of (3.22): n ≥ 1 temperature pairs, or one extra
pair of dimension k + 1 ≥ 2 and real centre x₀ with n ≥ 0 temperature pairs.  All phases are zero and the field z is any real
number.  The extra pair exists for x₀ ≠ 0 (Δ = 1) and sin(x₀/2) ≠ 0 (Δ > 1): `exists_pair_isotropic`, `exists_pair_easyAxis`.

* `common_isotropic`, `common_easyAxis`: the product (4.11), the absence of zeros in the closed strip, and one neighbourhood of
  λ = 0 in which 𝒯̃_D is holomorphic in λ and all ratios 𝒯̃_D(x; λ)/𝒯̃_D(x; 0) with D ≥ 1, |Im x| ≤ t are within 1/2 of one, so
  that their logarithms G_D(x) are holomorphic in x and at most 3/4.
* `growth_isotropic`, `growth_easyAxis`: the two bounds of 07_thermal.tex:25-27.
* `elim_isotropic`, `elim_easyAxis`: the definitions of l_j, h_j with their initial values, and the four relations (4.12).
There is no premise on the columns.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open AxisPair ExtraAxis
open Column (el GD dh dl RP BP LamV resid ChainData FusionData Elim onCirc phiR_diff phiR_im phiT_diff phiT_im)
open Raw (phiR phiT)

/-- The columns of Section 3.3 at Δ = 1 and field z.  The pairs ν have the dimension k_ν + 1, the centre c_ν, the phase zero and
the displacement λ_ν; T D λ x = 𝒯_D(x; λ) is the transfer eigenvalue on the leading eigenline and Tr D λ x = 𝒯̃_D(x; λ) the
reduced one.  Either there are n ≥ 1 temperature pairs (dimension 2, centre 0), or one extra pair of dimension k + 1 ≥ 2 and real
centre x₀ ≠ 0 and n ≥ 0 temperature pairs. -/
inductive ColLine (z : ℝ) :
    ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℝ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → Prop
  | thermal {n : ℕ} (hn : 1 ≤ n) : ColLine z (fun _ : Fin n => 1) (fun _ => 0) (colT Physical.linear Complex.I_ne_zero z n)
      (redT n (colT Physical.linear Complex.I_ne_zero z n))
  | pair {n k : ℕ} {x₀ : ℝ} (hk : 1 ≤ k) (hx : x₀ ≠ 0) (A : PairLine Q.rational n k z x₀) :
      ColLine z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (pairT A) (pairR A)

/-- The columns for Δ > 1, with η = it, t = arcosh Δ: the two kinds of `ColLine`, the extra pair at a real centre x₀ with
sin(x₀/2) ≠ 0. -/
inductive ColCirc {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) :
    ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℝ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → Prop
  | thermal {n : ℕ} (hn : 1 ≤ n) : ColCirc hΔ z (fun _ : Fin n => 1) (fun _ => 0)
      (colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n)
      (redT n (colT (Physical.sin (Real.arcosh Δ)) (trig_ne (Real.arcosh_pos hΔ)) z n))
  | pair {n k : ℕ} {x₀ : ℝ} (hk : 1 ≤ k) (hx : Real.sin (x₀/2) ≠ 0) (A : PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀) :
      ColCirc hΔ z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (pairT A) (pairR A)

/-- The leading eigenline of the column with an extra pair at x₀ ≠ 0 exists for all n ≥ 0, k ≥ 1 and real z, Δ = 1
(05_column.tex:37-46). -/
theorem exists_pair_isotropic (z : ℝ) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} (hx : x₀ ≠ 0) (n : ℕ) :
    Nonempty (PairLine Q.rational n k z x₀) :=
  line_isotropic (PairAxis.simple_isotropic hk (by simp) (by simpa using hx) z) n

/-- The same for Δ > 1 and sin(x₀/2) ≠ 0. -/
theorem exists_pair_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) (z : ℝ) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} (hx : Real.sin (x₀/2) ≠ 0) (n : ℕ) :
    Nonempty (PairLine (Q.trigonometric (Real.arcosh Δ)) n k z x₀) :=
  line_easyAxis (Real.arcosh_pos hΔ) (PairAxis.simple_easyAxis hk (by simpa using Real.arcosh_pos hΔ) (by simpa using hx) z) n

variable {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {c : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

theorem eta_one : ((1:ℝ):ℂ) * Complex.I = Complex.I := by rw [Complex.ofReal_one, one_mul]

theorem ColLine.dims (h : ColLine z k c T Tr) : ∀ ν, 1 ≤ k ν := by
  cases h with
  | thermal hn => exact fun _ => le_rfl
  | pair hk hx A => exact Column.dims_pos hk

theorem ColCirc.dims {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) : ∀ ν, 1 ≤ k ν := by
  cases h with
  | thermal hn => exact fun _ => le_rfl
  | pair hk hx A => exact Column.dims_pos hk

/-- (3.20)-(3.23), holomorphy in λ and the bound of 07_thermal.tex:26 for the columns at Δ = 1. -/
theorem chain_isotropic (h : ColLine z k c T Tr) : ∃ ρ : ℝ, ChainData phiR 1 z k c (fun D y => D + |y.re|) ρ T Tr := by
  cases h with
  | thermal hn => exact chainData_isotropic z hn
  | @pair n k x₀ hk hx A =>
    exact chainData_pair A (ϕ := phiR) rfl eta_line.symm Physical.linear Complex.I_ne_zero hk
      (fun _ => regular_ne one_pos eta_line real_line) (abs_pos.2 hx) (apart_line x₀) (growthR_line (by positivity))

/-- The same for Δ > 1, with the period 2π of every 𝒯_D. -/
theorem chain_easyAxis {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) :
    (∃ ρ : ℝ, ChainData phiT (Real.arcosh Δ) z k c (fun D _ => Real.exp (D * Real.arcosh Δ / 2)) ρ T Tr) ∧
      ∀ lam (D : ℕ) y, T D lam (y + 2*π) = T D lam y := by
  have ht := Real.arcosh_pos hΔ
  cases h with
  | thermal hn =>
    obtain ⟨ρ, h1, h2⟩ := chainData_easyAxis ht z hn
    exact ⟨⟨ρ, h1⟩, h2⟩
  | @pair n k x₀ hk hx A =>
    exact ⟨chainData_pair A (ϕ := phiT) rfl (eta_circle _).symm (Physical.sin _) (trig_ne ht) hk
      (fun _ => regular_ne ht (eta_circle _) (real_circle _)) (mul_pos two_pos (abs_pos.2 hx)) (apart_circle _ x₀)
      (growthR_circle ht (by positivity)), fun lam D y => period_easyAxis A D lam y⟩

/-! ### The common neighbourhood -/

/-- **(4.11) and the common neighbourhood, Δ = 1** (07_thermal.tex:4-33).  At zero displacement 𝒯̃_D is χ_D times the product over
the pairs and over 1 ≤ l < min(d,D) of φ(c - x ± (d+D-2l)η), without zeros for |Im x| ≤ 1.  On one neighbourhood U of λ = 0, for
all D ≥ 1, λ ↦ 𝒯̃_D(x; λ) is holomorphic for every x, |𝒯̃_D(x; λ)/𝒯̃_D(x; 0) - 1| ≤ 1/2 for |Im x| ≤ 1, and the logarithm G_D of
this ratio is holomorphic at every point of the closed strip and at most 3/4 there. -/
theorem common_isotropic (h : ColLine z k c T Tr) :
    (∀ D, 1 ≤ D → ∀ y : ℂ, Tr D 0 y = chi z D * ∏ ν, resid phiR Complex.I (k ν + 1) D (c ν - y) ∧
      (|y.im| ≤ 1 → Tr D 0 y ≠ 0)) ∧
    ∃ U ∈ 𝓝 (0 : Fin n → ℂ), ∀ D, 1 ≤ D → (∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) ∧
      ∀ lam ∈ U, ∀ y : ℂ, |y.im| ≤ 1 → ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 ∧
        DifferentiableAt ℂ (GD Tr D lam) y ∧ ‖GD Tr D lam y‖ ≤ 3/4 := by
  obtain ⟨ρ, H⟩ := chain_isotropic h
  obtain ⟨U, -, F, hA⟩ := Column.fusionData_isotropic one_pos H
  have h1 := fun D (hD : 1 ≤ D) y => H.residual phiR_diff phiR_im hD y
  rw [eta_one] at h1
  exact ⟨fun D hD y => ⟨h1 D hD y, fun hy => H.Tr_ne phiR_diff phiR_im one_pos hD hy⟩, U, F.nhds, fun D hD => ⟨hA D hD,
    fun lam hl y hy => ⟨F.near lam hl D hD y hy, F.GD_diff phiR_diff phiR_im one_pos hl hD hy, F.GD_le hl hD hy⟩⟩⟩

/-- **(4.11) and the common neighbourhood for Δ > 1**, on the closed strip |Im x| ≤ t = arcosh Δ. -/
theorem common_easyAxis {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) :
    (∀ D, 1 ≤ D → ∀ y : ℂ, Tr D 0 y = chi z D * ∏ ν, resid phiT (Real.arcosh Δ * Complex.I) (k ν + 1) D (c ν - y) ∧
      (|y.im| ≤ Real.arcosh Δ → Tr D 0 y ≠ 0)) ∧
    ∃ U ∈ 𝓝 (0 : Fin n → ℂ), ∀ D, 1 ≤ D → (∀ y, DifferentiableOn ℂ (fun lam => Tr D lam y) U) ∧
      ∀ lam ∈ U, ∀ y : ℂ, |y.im| ≤ Real.arcosh Δ → ‖Tr D lam y / Tr D 0 y - 1‖ ≤ 1/2 ∧
        DifferentiableAt ℂ (GD Tr D lam) y ∧ ‖GD Tr D lam y‖ ≤ 3/4 := by
  have ht := Real.arcosh_pos hΔ
  obtain ⟨⟨ρ, H⟩, hp⟩ := chain_easyAxis h
  obtain ⟨U, -, F, hA⟩ := Column.fusionData_easyAxis ht H fun lam _ D _ y => hp lam D y
  exact ⟨fun D hD y => ⟨H.residual phiT_diff phiT_im hD y, fun hy => H.Tr_ne phiT_diff phiT_im ht hD hy⟩, U, F.nhds,
    fun D hD => ⟨hA D hD, fun lam hl y hy =>
      ⟨F.near lam hl D hD y hy, F.GD_diff phiT_diff phiT_im ht hl hD hy, F.GD_le hl hD hy⟩⟩⟩

/-- **The bounds of 07_thermal.tex:25-27, Δ = 1**, with U_D = D + |Re x| and n = 2Σ(d-1): |𝒯_D(x; λ)| ≤ χ_D (C'U_D)^n for
|λ| < ρ and every D ≥ 1, and |𝒯_D(x; 0)| ≥ χ_D (c'U_D)^n for every D that is at least the dimension of each pair, |Im x| ≤ 1. -/
theorem growth_isotropic (h : ColLine z k c T Tr) : ∃ ρ C' c' : ℝ, 0 < ρ ∧ 0 < c' ∧ ∀ D : ℕ, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ 1 →
    (∀ lam, ‖lam‖ < ρ → ‖T D lam y‖ ≤ chi z D * (C' * (D + |y.re|)) ^ (2 * ∑ ν, k ν)) ∧
    ((∀ ν, k ν + 1 ≤ D) → chi z D * (c' * (D + |y.re|)) ^ (2 * ∑ ν, k ν) ≤ ‖T D 0 y‖) := by
  obtain ⟨ρ, H⟩ := chain_isotropic h
  obtain ⟨C', hC⟩ := H.upper
  obtain ⟨c', hc, h1⟩ := Column.vacuum_lower_isotropic one_pos z k c
  refine ⟨ρ, C', c', H.pos, hc, fun D hD y hy => ⟨fun lam hl => hC D hD lam (mem_ball_zero_iff.2 hl) y hy, fun hk => ?_⟩⟩
  rw [H.vacuum D hD y]
  exact h1 D hD hk y hy

/-- **The bounds of 07_thermal.tex:25-27 for Δ > 1**, with U_D = e^{Dt/2}, in |Im x| ≤ t = arcosh Δ. -/
theorem growth_easyAxis {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) :
    ∃ ρ C' c' : ℝ, 0 < ρ ∧ 0 < c' ∧ ∀ D : ℕ, 1 ≤ D → ∀ y : ℂ, |y.im| ≤ Real.arcosh Δ →
      (∀ lam, ‖lam‖ < ρ → ‖T D lam y‖ ≤ chi z D * (C' * Real.exp (D * Real.arcosh Δ / 2)) ^ (2 * ∑ ν, k ν)) ∧
      ((∀ ν, k ν + 1 ≤ D) → chi z D * (c' * Real.exp (D * Real.arcosh Δ / 2)) ^ (2 * ∑ ν, k ν) ≤ ‖T D 0 y‖) := by
  obtain ⟨⟨ρ, H⟩, -⟩ := chain_easyAxis h
  obtain ⟨C', hC⟩ := H.upper
  obtain ⟨c', hc, h1⟩ := Column.vacuum_lower_easyAxis (Real.arcosh_pos hΔ) z k c
  refine ⟨ρ, C', c', H.pos, hc, fun D hD y hy => ⟨fun lam hl => hC D hD lam (mem_ball_zero_iff.2 hl) y hy, fun hk => ?_⟩⟩
  rw [H.vacuum D hD y]
  exact h1 D hD hk y hy

/-! ### The elimination -/

section Limits
variable {ϕ : ℂ → ℂ} {t : ℝ} {U : Set (Fin n → ℂ)}

/-- The definitions of l_j and h_j at a real x for small λ: e^{l_j} and 1 + e^{l_j} are the limits at x of the two quotients of
transfer eigenvalues, that is their values after cancellation of the common factors, and e^{l_j} = χ_j χ_{j+2} at λ = 0. -/
theorem levels (H : FusionData ϕ t z k c U T Tr) (hd : Differentiable ℂ ϕ) (hz : ∀ u : ℂ, u.im ≠ 0 → ϕ u ≠ 0) (ht : 0 < t)
    {lam : Fin n → ℂ} (hl : lam ∈ U) (hS : Column.SmallLam ϕ t k lam) {j : ℕ} (hj : 1 ≤ j) (x : ℝ) :
    Tendsto (fun y => T j lam y * T (j+2) lam y /
        (T 1 lam (y + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (t * Complex.I)))) (𝓝[≠] (x:ℂ))
      (𝓝 (el ϕ (t * Complex.I) k c Tr j lam x)) ∧
    Tendsto (fun y => T (j+1) lam (y + t * Complex.I) * T (j+1) lam (y - t * Complex.I) /
        (T 1 lam (y + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (t * Complex.I)))) (𝓝[≠] (x:ℂ))
      (𝓝 (1 + el ϕ (t * Complex.I) k c Tr j lam x)) ∧
    el ϕ (t * Complex.I) k c Tr j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ) := by
  have h1 := H.el_tendsto hd hz hl hj (hS.denP_ne (c := c) hz j x)
  refine ⟨h1, (h1.const_add 1).congr' ?_, H.el_zero hd hz hj (Column.denP_zero_ne hz ht j x)⟩
  filter_upwards [Column.punct (Column.FusionData.edge_diff hd j lam) (H.edge_up hd hz j lam) x] with y hy
  have h2 : T 1 lam (y + (j+1:ℕ) * (t * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (t * Complex.I)) ≠ 0 := by
    rw [H.first lam hl, H.first lam hl]; exact hy
  rw [← H.one_add_el_quot hl hj h2, H.el_quot hl hj h2]
end Limits

/-- **(4.12) at Δ = 1** (07_thermal.tex:35-56).  For all λ in a neighbourhood of 0, every j ≥ 1 and real x, D = j+1:
e^{l_j} is the value at x of 𝒯_{D-1}𝒯_{D+1}/(𝒯_1(x+Dη)𝒯_1(x-Dη)) after the cancellation of common factors, 1 + e^{l_j} is the
value of the quotient with the numerator 𝒯_D(x+η)𝒯_D(x-η), and l_j^0 = log(χ_jχ_{j+2}).  With G_D = δlog 𝒯̃_D and the terms R_j,
B_j of the removed factors, G_D = s*(δh_j - R_j), G_1 = 0, δl_j = G_{D-1} + G_{D+1} + B_j, δl = 𝒦δh + B - 𝒦R and
δlog Λ = (s*(δh_1 - R_1))(0); at λ = 0, Λ = 2cosh(z/2). -/
theorem elim_isotropic (h : ColLine z k c T Tr) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    (∀ j, 1 ≤ j → ∀ x : ℝ,
      Tendsto (fun y => T j lam y * T (j+2) lam y / (T 1 lam (y + (j+1:ℕ) * Complex.I) * T 1 lam (y - (j+1:ℕ) * Complex.I)))
        (𝓝[≠] (x:ℂ)) (𝓝 (el phiR Complex.I k c Tr j lam x)) ∧
      Tendsto (fun y => T (j+1) lam (y + Complex.I) * T (j+1) lam (y - Complex.I) /
        (T 1 lam (y + (j+1:ℕ) * Complex.I) * T 1 lam (y - (j+1:ℕ) * Complex.I)))
        (𝓝[≠] (x:ℂ)) (𝓝 (1 + el phiR Complex.I k c Tr j lam x)) ∧
      el phiR Complex.I k c Tr j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ)) ∧
    Elim lineModel (fun D x => GD Tr D lam x) (fun j x => dh phiR Complex.I k c z Tr j lam x)
      (fun j x => dl phiR Complex.I k c z Tr j lam x) (fun j x => RP phiR Complex.I k c j lam x)
      (fun j x => BP phiR Complex.I k c j lam x)
      (Complex.log (LamV phiR Complex.I k c Tr lam / LamV phiR Complex.I k c Tr 0)) ∧
    LamV phiR Complex.I k c Tr 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
  obtain ⟨ρ, H⟩ := chain_isotropic h
  obtain ⟨U, -, F, -⟩ := Column.fusionData_isotropic one_pos H
  have h1 := fun {lam} (hl : lam ∈ U) (hS : Column.SmallLam phiR 1 k lam) {j} (hj : 1 ≤ j) x =>
    levels F phiR_diff phiR_im one_pos hl hS hj x
  have h2 := F.Lam_zero phiR_diff phiR_im h.dims one_pos
  simp only [eta_one] at h1 h2
  filter_upwards [F.nhds, Column.smallLam one_pos (Column.small_R one_pos) k, Column.elimination_isotropic F] with lam hl hS hE
  exact ⟨fun j hj x => h1 hl hS hj x, hE, h2⟩

/-- **(4.12) for Δ > 1**: the statement of `elim_isotropic` with η = it, t = arcosh Δ.  The functions G_D, δh_j, δl_j, R_j, B_j of
the real variable x have the period 2π, and (4.12) holds on the circle ℝ/2πℤ. -/
theorem elim_easyAxis {Δ : ℝ} {hΔ : 1 < Δ} (h : ColCirc hΔ z k c T Tr) : ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
    (∀ j, 1 ≤ j → ∀ x : ℝ,
      Tendsto (fun y => T j lam y * T (j+2) lam y /
        (T 1 lam (y + (j+1:ℕ) * (Real.arcosh Δ * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (Real.arcosh Δ * Complex.I))))
        (𝓝[≠] (x:ℂ)) (𝓝 (el phiT (Real.arcosh Δ * Complex.I) k c Tr j lam x)) ∧
      Tendsto (fun y => T (j+1) lam (y + Real.arcosh Δ * Complex.I) * T (j+1) lam (y - Real.arcosh Δ * Complex.I) /
        (T 1 lam (y + (j+1:ℕ) * (Real.arcosh Δ * Complex.I)) * T 1 lam (y - (j+1:ℕ) * (Real.arcosh Δ * Complex.I))))
        (𝓝[≠] (x:ℂ)) (𝓝 (1 + el phiT (Real.arcosh Δ * Complex.I) k c Tr j lam x)) ∧
      el phiT (Real.arcosh Δ * Complex.I) k c Tr j 0 x = ((chi z j * chi z (j+2) : ℝ) : ℂ)) ∧
    (∀ j, 1 ≤ j → Function.Periodic (fun x : ℝ => GD Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => RP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π) ∧
      Function.Periodic (fun x : ℝ => BP phiT (Real.arcosh Δ * Complex.I) k c j lam x) (2 * π)) ∧
    Elim (circleModel Δ hΔ) (fun D => onCirc fun x => GD Tr D lam x)
      (fun j => onCirc fun x => dh phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x)
      (fun j => onCirc fun x => dl phiT (Real.arcosh Δ * Complex.I) k c z Tr j lam x)
      (fun j => onCirc fun x => RP phiT (Real.arcosh Δ * Complex.I) k c j lam x)
      (fun j => onCirc fun x => BP phiT (Real.arcosh Δ * Complex.I) k c j lam x)
      (Complex.log (LamV phiT (Real.arcosh Δ * Complex.I) k c Tr lam / LamV phiT (Real.arcosh Δ * Complex.I) k c Tr 0)) ∧
    LamV phiT (Real.arcosh Δ * Complex.I) k c Tr 0 = ((2 * Real.cosh (z/2) : ℝ) : ℂ) := by
  have ht := Real.arcosh_pos hΔ
  obtain ⟨⟨ρ, H⟩, hp⟩ := chain_easyAxis h
  obtain ⟨U, -, F, -⟩ := Column.fusionData_easyAxis ht H fun lam _ D _ y => hp lam D y
  filter_upwards [F.nhds, Column.smallLam ht (Column.small_T ht) k,
    Column.elimination_easyAxis hΔ F fun lam _ D _ y => hp lam D y] with lam hl hS hE
  exact ⟨fun j hj x => levels F phiT_diff phiT_im ht hl hS hj x, hE.1, hE.2, F.Lam_zero phiT_diff phiT_im h.dims ht⟩

#print axioms exists_pair_isotropic
#print axioms exists_pair_easyAxis
#print axioms common_isotropic
#print axioms common_easyAxis
#print axioms growth_isotropic
#print axioms growth_easyAxis
#print axioms elim_isotropic
#print axioms elim_easyAxis
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
