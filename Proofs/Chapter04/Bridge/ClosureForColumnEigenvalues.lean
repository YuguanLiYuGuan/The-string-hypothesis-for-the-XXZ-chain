import Bridge.Boundary

/-!
The closure (4.29) and the elimination of (4.22) for the columns of Section 3.3 at a rational angle α = p/s, 0 < α ≤ 1/2
(08_easyplane.tex:171-243, 05_column.tex:89-184).

`ColPlane` lists the columns that the paper uses, with their transfer eigenvalues 𝒯_D on the leading eigenline and the reduced
ones 𝒯̃_D of (3.22): n ≥ 0 temperature pairs, or one extra pair of a dimension D_k of the table, centred at x₀ + iφ_{D_k}, x₀ ≠ 0,
with n ≥ 0 temperature pairs.  The field z is any real number and η = iπα.  The extra pair exists: `exists_pair_plane`.  The table
of α has J rows (`Complete α J`), its last dimension is s = D_J (`angle_table`), and M' = Σ(d-1) is the number of down spins.

* `closure_plane`: 𝒯_1 and the values at zero displacement of (3.20), (3.23), the entire quotients (3.22), (3.21) for all
  1 ≤ v < D, the periods 2πi and 2sη, and (4.29) for 1 ≤ v < s.
* `strips_plane`: (4.11) with the phases, no zeros in the closed strips |Im y - φ_{D_j}| ≤ πc_j, and the logarithmic differences
  G_{D_j} for small displacements: holomorphic in the closed strip and of the order o(1)e^{-|Re y|/2}.
* `rows_plane`: e^{l_j} and e^{h_j} as quotients of transfer eigenvalues, (4.23), and the initial values (4.24).
* `elim_plane`: the relations of w_j, δl_j with the G_l, δl = 𝒦δh + B - 𝒦R and δlog Λ = (s_α * (δh_1 - R_1))(0).
All statements hold on one neighbourhood of λ = 0 for all rows and all rapidities.  There is no premise on the columns.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Distinct.ColumnTrace
open Plane Src
open StringsIX.QtmClose (Angle)
open StringsIX.QtmClose.Expansion
open Step61.Site.Fusion.Spin.MetricForm (Line.phase)
open ExtraPair (extT extR)

/-- The columns of Section 3.3 at the angle a = πp/s of the model, the field z and the table of α, for a.t = πα.  The pair ν has
the dimension D_{k_ν}, the centre c_ν + iφ_{D_{k_ν}} and the displacement λ_ν; T D λ y = 𝒯_D(y; λ) is the transfer eigenvalue on
the leading eigenline and Tr D λ y = 𝒯̃_D(y; λ) the reduced one.  Either there are n temperature pairs (dimension 2, centre 0),
or one extra pair of dimension D_k, k ≤ J_*, with x₀ ≠ 0 and n temperature pairs.  The phase φ_{D_k} is 0 or π modulo 2π, and
the extra pair is placed at the representative in {0, π}. -/
inductive ColPlane (α : ℝ) (a : Angle) (z : ℝ) :
    ∀ {n : ℕ}, (Fin n → ℕ) → (Fin n → ℝ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → (ℕ → (Fin n → ℂ) → ℂ → ℂ) → Prop
  | thermal (n : ℕ) : ColPlane α a z (fun _ : Fin n => 1) (fun _ => 0) (colT (Physical.sinh a.t) a.nonzero z n)
      (redT n (colT (Physical.sinh a.t) a.nonzero z n))
  | pair {n k m : ℕ} {x₀ : ℝ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) (hd : dimD α k = m+1) (hx : x₀ ≠ 0)
      (A : Extra.Line n m a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) :
      ColPlane α a z (Fin.cons k fun _ => 1) (Fin.cons x₀ fun _ => 0) (extT A) (extR A α k x₀)

/-! ### The columns -/

section Data
variable {α : ℝ} {J : ℕ} {a : Angle}

/-- For α = p/s in lowest terms the last dimension of the table is s, and D_J α = p. -/
theorem angle_table (hC : Complete α J) (ha : a.t = π * α) : dimD α J = a.s ∧ (dimD α J : ℝ) * α = a.p := by
  obtain ⟨J', p, hC', h3⟩ := exists_numerator hC.pos hC.le_half (complete_rational hC)
  obtain rfl : J' = J := by exact_mod_cast hC'.isLen.eq_len.trans hC.isLen.eq_len.symm
  obtain ⟨a', hp, hs, ht⟩ := angle_of hC h3
  obtain rfl := ExtraPair.angle_unique (ha.trans ht.symm)
  exact ⟨hs.symm, by rw [h3, hp]⟩

/-- The representative of the phase φ_{D_k} in {0, π}. -/
theorem centre_phase (α : ℝ) (k : ℕ) (x₀ : ℝ) : ∃ j : ℤ, (x₀:ℂ) + phD α k * Complex.I =
    ((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I) + j * (2 * π * Complex.I) := by
  obtain ⟨j, hj⟩ := phase_parity α k
  exact ⟨j, by rw [(Inv.centre_eq α k).1, hj]; push_cast; ring⟩

/-- **The leading eigenline of the column with an extra pair** exists for every row k of the table, x₀ ≠ 0, every real z and every
number n ≥ 0 of temperature pairs (05_column.tex:33-46). -/
theorem exists_pair_plane (h0 : 0 < α) (h1 : α ≤ 1/2) (ha : a.t = π * α) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {x₀ : ℝ}
    (hx : x₀ ≠ 0) (z : ℝ) (n : ℕ) :
    ∃ m, dimD α k = m+1 ∧ Nonempty (Extra.Line n m a z (x₀ + (Line.phase (parityD α k) : ℂ) * Complex.I)) := by
  obtain ⟨J, p, hC, -⟩ := exists_numerator h0 h1 (ExtraPair.angle_rational ha)
  obtain ⟨M, hM, -, -⟩ := row_conditions h0 h1 hk hk2
  have hA := (isLen_len h0 h1).adm hk hk2
  obtain ⟨j, hj⟩ := phase_parity α k
  have hb : phD α k = Line.phase (parityD α k) + 2 * π * j := by rw [(Inv.centre_eq α k).1, hj]; ring
  have h2 := admissible_row hA hk le_rfl (M := M) hM.symm hb (y := 0)
    (by rw [abs_zero]; have := (hA.inv k le_rfl).c_pos; positivity)
  have hu : ((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I).re ≠ 0 := by simpa using hx
  have h3 : Product.PassNorm.Admissible (M+1) (parityD α k) a.t
      (((x₀:ℂ) + (Line.phase (parityD α k) : ℂ) * Complex.I).im - Line.phase (parityD α k)) := by
    rw [ha]; simpa using h2
  have hkJ : k ≤ J := by
    have h4 := hC.isLen.eq_len
    rw [← h4] at hk2
    exact_mod_cast hk2
  have hd : dimD α k = (M+1)+1 := hM
  have hms : M+1 < a.s := by
    have := dimD_mono (α := α) hk hkJ
    have := (angle_table hC ha).1
    omega
  obtain ⟨A, -, -⟩ := Extra.closure (Nat.succ_pos M) hms hu (PairCol.extraSimple a z hu h3 n)
  exact ⟨M+1, hd, ⟨A⟩⟩

variable {n : ℕ} {z : ℝ} {k : Fin n → ℕ} {x₀ : Fin n → ℝ} {T Tr : ℕ → (Fin n → ℂ) → ℂ → ℂ}

theorem ColPlane.dims (hC : Complete α J) (h : ColPlane α a z k x₀ T Tr) : ∀ ν, 1 ≤ k ν ∧ k ν ≤ J := by
  cases h with
  | thermal n => exact fun _ => ⟨le_rfl, hC.one_le⟩
  | pair hk hk2 hd hx A =>
    have h2 := hC.isLen.eq_len
    rw [← h2] at hk2
    exact Fin.cases ⟨hk, by exact_mod_cast hk2⟩ fun _ => ⟨le_rfl, hC.one_le⟩

/-- (3.20)-(3.23), (4.29) with v = 1 and the degree in e^{y/2} for every column of `ColPlane`. -/
theorem fusion_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    ∃ U, FusionP α J a.p z k x₀ U T Tr := by
  have hs := (angle_table hC ha).1
  have hd2 := h.dims hC
  cases h with
  | thermal n => exact fusionP a hs ha z n
  | @pair n k m x₀ hk hk2 hd hx A =>
    obtain ⟨j, hj⟩ := centre_phase α k x₀
    have h2 : 2 ≤ dimD α k := dimD_mono (α := α) le_rfl hk
    have h3 : dimD α k ≤ dimD α J := dimD_mono hk (hd2 0).2
    exact ⟨_, ExtraPair.fusionP_extra A hs ha hd (by omega) (by omega) (by simpa using hx) hj⟩

/-! ### The closure -/

/-- **(3.20)-(3.23) and (4.29)** (08_easyplane.tex:171-191, 05_column.tex:89-172) for α = p/s and all y ∈ ℂ.  At zero displacement
𝒯_D is χ_D times the product (3.23) over the pairs.  For all λ near 0: 𝒯_1 is the product of the scalars Q*_{d-1}(r); every 𝒯_D,
D ≥ 1, has the periods 2πi and 2sη and is the product of the entire function 𝒯̃_D and of the factors Q*_{d-D}(r) of the pairs with
d > D; (3.21) holds for all 1 ≤ v < D; and 𝒯_{s+v}(y) = 𝒯_{s-v}(y) + 2ε_* cosh(γ) 𝒯_v(y + sη) for 1 ≤ v < s, with
ε_* = (-1)^{pM'}, M' = Σ(d-1), γ = sz/2. -/
theorem closure_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    (∀ D : ℕ, 1 ≤ D → ∀ y, T D 0 y = chi z D * ∏ ν,
      Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y + D * etaP α) *
        Column.Qs Raw.phiH (etaP α) (dimD α (k ν) - 1) (x₀ ν + phD α (k ν) * Complex.I - y - D * etaP α)) ∧
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ),
      (∀ y, T 1 lam y = remS α k x₀ 1 lam y) ∧
      (∀ D : ℕ, 1 ≤ D → (∀ y, T D lam (y + 2 * π * Complex.I) = T D lam y) ∧
        (∀ y, T D lam (y + 2 * a.s * etaP α) = T D lam y) ∧ Differentiable ℂ (Tr D lam) ∧
        ∀ y, T D lam y = Tr D lam y * remS α k x₀ D lam y) ∧
      (∀ D v : ℕ, 1 ≤ v → v < D → ∀ y, T D lam (y + v * etaP α) * T D lam (y - v * etaP α) =
        T (D+v) lam y * T (D-v) lam y + T v lam (y + D * etaP α) * T v lam (y - D * etaP α)) ∧
      ∀ v : ℕ, 1 ≤ v → v < a.s → ∀ y, T (a.s+v) lam y = T (a.s-v) lam y +
        2 * (-1) ^ (a.p * ∑ ν, (dimD α (k ν) - 1)) * Real.cosh (a.s * z / 2) * T v lam (y + a.s * etaP α) := by
  obtain ⟨hs, hp⟩ := angle_table hC ha
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  refine ⟨H.vacuum, ?_⟩
  filter_upwards [H.nhds] with lam hl
  refine ⟨H.first lam hl, fun D hD => ⟨H.period_all hl hD, fun y => ?_, H.entire lam hl D hD, H.reduced lam hl D hD⟩,
    fun D v hv hD y => H.plucker hl hv hD y, fun v hv hvs y => ?_⟩
  · have e : (2 * a.s * etaP α : ℂ) = 2 * π * (a.p : ℤ) * Complex.I := by
      have h1 : ((a.s : ℝ) * α : ℝ) = a.p := by rw [← hs]; exact hp
      have h2 : (a.s : ℂ) * α = a.p := by exact_mod_cast h1
      unfold etaP
      push_cast
      linear_combination (2 * π * Complex.I) * h2
    rw [e]
    exact H.period_int hl hD a.p y
  · have h1 := H.closure hp hl hv (by rw [hs]; exact hvs) y
    rw [hs] at h1
    exact h1

/-! ### The closed strips -/

/-- **(4.11) with the phases, and the closed strips** (08_easyplane.tex:207-221). At zero displacement 𝒯̃_D is χ_D times the
product (4.11) over the pairs with centres c_ν + iφ_{D_{k_ν}}, and 𝒯̃_{D_j}(·; 0) has no zero with |Im y - φ_{D_j}| ≤ πc_j. As λ →
0 the ratio 𝒯̃_{D_j}(y; λ)/𝒯̃_{D_j}(y; 0) - 1 is o(1)e^{-|Re y|/2}, uniformly in this closed strip and in j. For all λ in one
neighbourhood of 0, 𝒯̃_{D_j}(·; λ) has no zero there, and G_{D_j} = log(𝒯̃_{D_j}(·; λ)/𝒯̃_{D_j}(·; 0)) is holomorphic at every
point of the closed strip and at most (3/8)e^{-|Re y|/2}. -/
theorem strips_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    (∀ D : ℕ, 1 ≤ D → ∀ y, Tr D 0 y = chi z D *
      ∏ ν, Column.resid Raw.phiH (etaP α) (dimD α (k ν)) D (x₀ ν + phD α (k ν) * Complex.I - y)) ∧
    (∀ j, 1 ≤ j → j ≤ J → ∀ y : ℂ, |y.im - phD α j| ≤ π * (row α j).c → Tr (dimD α j) 0 y ≠ 0) ∧
    (∀ ε > 0, ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ j, 1 ≤ j → j ≤ J → ∀ y : ℂ, |y.im - phD α j| ≤ π * (row α j).c →
      ‖Tr (dimD α j) lam y / Tr (dimD α j) 0 y - 1‖ ≤ ε * Real.exp (-(|y.re| / 2))) ∧
    ∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ j, 1 ≤ j → j ≤ J → ∀ y : ℂ, |y.im - phD α j| ≤ π * (row α j).c →
      Tr (dimD α j) lam y ≠ 0 ∧
      Tr (dimD α j) lam y = Tr (dimD α j) 0 y * Complex.exp (Column.GD Tr (dimD α j) lam y) ∧
      DifferentiableAt ℂ (Column.GD Tr (dimD α j) lam) y ∧
      ‖Column.GD Tr (dimD α j) lam y‖ ≤ 3/8 * Real.exp (-(|y.re| / 2)) := by
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  have hk := h.dims hC
  have hw : ∀ y : ℂ, Fus.wt (-1) y = Real.exp (-(|y.re| / 2)) := fun y => by unfold Fus.wt; rw [neg_one_mul]
  refine ⟨fun D hD => H.residual hD, fun j hj hJ y hy => H.Tr_ne hC.toAdm hk hj hJ hy, fun ε hε => ?_, ?_⟩
  · filter_upwards [H.near hC.toAdm hk hε] with lam hl j hj hJ y hy
    rw [← hw]; exact hl j hj hJ y hy
  · filter_upwards [H.good hC.isLen hk] with lam hl j hj hJ y hy
    obtain ⟨-, h2, h3, h4, h5⟩ := H.strip_exp hC.toAdm hk hl.1 hl.2 (Fit.dim hj hJ) hy
    rw [← hw]; exact ⟨h2, h3, h5, h4⟩

/-! ### The rows and the elimination -/

/-- **The functions l_j and h_j of the columns, (4.23) and (4.24)** (08_easyplane.tex:193-205).  For all λ in one neighbourhood
of 0, all rows j ≤ J_* and real x: e^{l_j(x)} (`elP`) is the value at x, after the cancellation of common factors, of
F_uF_{D+v}/(F_v(x+iπd)F_v(x-iπd)) for j < J_* and of ε_*F_u/F_v for j = J_*, where F_l(x) = 𝒯_l(x + iφ_l) (`quoL`); the quotient
F_D(x+iπc)F_D(x-iπc)/(F_v(x+iπd)F_v(x-iπd)) (`quoH`) has the value 1 + e^{l_j} for j < J_* and 1 + 2cosh(γ)e^{l_j} + e^{2l_j} for
j = J_*, γ = sz/2.  At λ = 0, for all real x: e^{l_j} = χ_uχ_{D+v}/χ_v² (j < J_*), χ_u/χ_v (j = J_*) and e^{h_j} = (χ_D/χ_v)². -/
theorem rows_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    (∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ,
      Tendsto (quoL α J a.p k T j lam) (𝓝[≠] (x:ℂ)) (𝓝 (elP α J a.p k x₀ Tr j lam x)) ∧
      Tendsto (quoH α T j lam) (𝓝[≠] (x:ℂ)) (𝓝 (if j < J then 1 + elP α J a.p k x₀ Tr j lam x else
        1 + 2 * Real.cosh (a.s * z / 2) * elP α J a.p k x₀ Tr j lam x + elP α J a.p k x₀ Tr j lam x ^ 2))) ∧
    ∀ j, 1 ≤ j → j ≤ J → ∀ x : ℝ,
      elP α J a.p k x₀ Tr j 0 x = (if j < J then chi z (row α j).u * chi z (dimD α j + (row α j).v) / chi z (row α j).v ^ 2
        else chi z (row α j).u / chi z (row α j).v : ℝ) ∧
      ehP α z j (elP α J a.p k x₀ Tr j 0 x) = ((chi z (dimD α j) / chi z (row α j).v) ^ 2 : ℝ) := by
  obtain ⟨hs, hp⟩ := angle_table hC ha
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  have hk := h.dims hC
  refine ⟨?_, fun j hj hJ x => ?_⟩
  · filter_upwards [elimination_plane H hC.isLen hp hk] with lam E j hj hJ x
    obtain ⟨h1, h2⟩ := E.quot j hj hJ x
    refine ⟨h1, ?_⟩
    convert h2 using 2
    unfold ehP
    rcases Nat.lt_or_eq_of_le hJ with h3 | rfl
    · rw [ite_eq_left h3, ite_eq_right (d_ne hC.isLen hj h3)]
    · rw [ite_eq_right (lt_irrefl _), ite_eq_left hC.d_last, ← hs]
      rfl
  · obtain ⟨h1, h2⟩ := zero_line H hC.isLen hp hk hj hJ x
    refine ⟨by rw [h1, lP0_exp hC.isLen hj hJ], ?_⟩
    rw [h2, Step.exp_refH z (v_pos α j), div_pow]
    rfl

/-- **The elimination at a rational angle** (08_easyplane.tex:223-243), for all λ in one neighbourhood of 0, all rows j ≤ J_* and
all real x.  The fields of `ElimP` are: the quotients of `rows_plane`; G_1 = 0; w_j = δh_j - R_j = 2C_{c_j}G_D - 2C_{d_j}G_v;
δl_j - B_j = G_u + G_{D+v} - 2C_{d_j}G_v for j < J_* and G_u - G_v for j = J_*; continuity and decay e^{-|x|/2} of
δh_j, δl_j, R_j, B_j; δl = 𝒦δh + B - 𝒦R with the operator 𝒦 of (4.21); δlog Λ = (s_α * (δh_1 - R_1))(0).  Λ (`LamP`) is the
value of 𝒯_2/(∏ Q*_{m-1}(r) ∏ G_d(ζ)) at y = 0 after the cancellation of common factors, and Λ = 2cosh(z/2) at λ = 0. -/
theorem elim_plane (hC : Complete α J) (ha : a.t = π * α) (h : ColPlane α a z k x₀ T Tr) :
    (∀ᶠ lam in 𝓝 (0 : Fin n → ℂ), ElimP α J a.p z k x₀ T Tr lam ∧
      Tendsto (fun y => T 2 lam y / (remS α k x₀ 2 lam y *
        ∏ ν, Raw.phiH (x₀ ν + phD α (k ν) * Complex.I + dimD α (k ν) * etaP α) *
          Raw.phiH (x₀ ν + phD α (k ν) * Complex.I - dimD α (k ν) * etaP α))) (𝓝[≠] 0) (𝓝 (LamP α k x₀ Tr lam))) ∧
    LamP α k x₀ Tr 0 = (2 * Real.cosh (z/2) : ℝ) := by
  obtain ⟨-, hp⟩ := angle_table hC ha
  obtain ⟨U, H⟩ := fusion_plane hC ha h
  have hk := h.dims hC
  refine ⟨?_, H.Lam_zero hC.isLen hk⟩
  filter_upwards [H.nhds, elimination_plane H hC.isLen hp hk] with lam hl E
  exact ⟨E, H.Lam_tendsto hl⟩
end Data

#print axioms exists_pair_plane
#print axioms closure_plane
#print axioms strips_plane
#print axioms rows_plane
#print axioms elim_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
