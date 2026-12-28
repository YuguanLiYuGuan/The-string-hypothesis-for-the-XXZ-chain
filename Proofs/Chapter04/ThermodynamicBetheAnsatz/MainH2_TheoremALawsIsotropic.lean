import AnnalsGibbs.ClaudeTBAMainHf

/-!
Statement file for Theorem A(i), (ii) (thm:main, 01_statement.tex, l. 122-143) for Δ ≥ 1, for an arbitrary sequence of laws, and
for the functions I_D of (3.15): their data (3.16) and the identities (4.14) (eq:axisX, 07_thermal.tex, l. 130-149).

The kernels s, a_j, the equations (4.2)-(4.4) and the pressure P of (4.8) are those of `ClaudeTBAMainA` and `ClaudeTBAMainB`.
The objects of the finite chain, the measures (1.3), (1.6) and the assertions (i), (ii) are defined in `ClaudeTBAMainH`.
The laws P_n are probability measures on discrete sample spaces.  The roots satisfy Lemma 2.1, their number is νrL + o(L) in
probability, and (3.15) holds.  These are the only facts about the chain that are used.  `ClaudeTBAMainI2` applies the theorems
to the two Gibbs laws of Theorem A.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Main
open Raw Axis Lim Regime

universe u

theorem sub_fill (e T ρ : ℝ) (hρ : ρ = T / (1 + Real.exp e)) : T - ρ = Real.exp e / (1 + Real.exp e) * T := by
  have : 1 + Real.exp e ≠ 0 := by positivity
  rw [hρ]; field_simp; ring

/-! ### The functions I_D of (3.15) for Δ ≥ 1 -/

/-- **(3.16), with X_{n+1} of the first identity of (4.14), Δ = 1** (04_inversion.tex, l. 367-376, and 07_thermal.tex,
l. 134-139).  Let H_n = T_n - ρ_n with ρ_n = T_n/(1 + e^{l_n}) and X_{n+1} = 2s*(a_n - H_n).  There are functions I_1 = 0 and
I_{n+1}, n ≥ 1, harmonic in |y| < 1, zero for y = 0 and with π⁻¹∂_yI_{n+1}(x,0) = X_{n+1}(x), and these properties determine
I_{n+1} in the strip. -/
theorem midline_isotropic {l T : ℕ → ℝ → ℝ} {b z : ℝ} (hl : Class44 z l ∧ Eq42 sLin 1 b l) (hT : BddRows T ∧ Eq43 sLin l T)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) :
    (∃ I : ℕ → ℝ → ℝ → ℝ, (∀ x y, I 1 x y = 0) ∧
      ∀ n, 1 ≤ n → NormalData 1 (fun x => 2 * ∫ y, sLin (x - y) * (aLin n y - (T n y - ρ n y))) (I (n+1))) ∧
    ∀ (X : ℝ → ℝ) (I J : ℝ → ℝ → ℝ), NormalData 1 X I → NormalData 1 X J → ∀ x y, |y| < 1 → I x y = J x y := by
  have e1 : ∀ n y, T n y - ρ n y = holes l T n y := fun n y => sub_fill _ _ _ (hρ n y)
  have hH : ∀ n, BM (holes l T (n+1)) := fun n => (line_holes (nonlinear_iff.2 hl) (linear_iff.2 hT) n).2
  have h1 := (dataLine_iff hH).2 (lineHeights.IM_momentum hH)
  refine ⟨⟨lineHeights.IM (holes l T), h1.one, fun n hn => ?_⟩, fun X I J h2 h3 x y hy => h2.unique one_pos h3 x hy⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  refine ⟨h1.harm n, h1.zero n, fun x => ?_⟩
  have h2 := h1.normal n x
  simp only [e1]
  rwa [lineModel.XAx_eq (by omega) (hH n), HalfKernel.cv_swap, ← sLin_eq] at h2

/-- **(3.16), with X_{n+1} of the first identity of (4.14), Δ > 1**: the same in the strip |y| < arcosh Δ, with 2π-periodic
functions of x. -/
theorem midline_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → AddCircle (2 * π) → ℝ} {b z : ℝ}
    (hl : Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l)
    (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) :
    (∃ I : ℕ → ℝ → ℝ → ℝ, (∀ x y, I 1 x y = 0) ∧ (∀ D x y, I D (x + 2 * π) y = I D x y) ∧
      ∀ n, 1 ≤ n → NormalData (Real.arcosh Δ) (fun x : ℝ => 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) *
        (aCir (Real.arcosh Δ) n y - (T n y - ρ n y))) (I (n+1))) ∧
    ∀ (X : ℝ → ℝ) (I J : ℝ → ℝ → ℝ), NormalData (Real.arcosh Δ) X I → NormalData (Real.arcosh Δ) X J →
      ∀ x y, |y| < Real.arcosh Δ → I x y = J x y := by
  have e1 : ∀ n y, T n y - ρ n y = holes l T n y := fun n y => sub_fill _ _ _ (hρ n y)
  rw [sCir_eq] at hl hT ⊢
  have hH : ∀ n, Continuous (holes l T (n+1)) := fun n => circ_holes hΔ (nonlinear_iff.2 hl) (linear_iff.2 hT) n
  have hb : ∀ n, BM (holes l T (n+1)) := fun n => (Reg.of_circ (hH n)).bm
  have h1 := (dataCirc_iff hΔ hH).2 ((circHeights Δ hΔ).IM_momentum hb)
  refine ⟨⟨fun D x y => (circHeights Δ hΔ).IM (holes l T) D (x : Circ) y, fun x y => h1.one _ y, fun D x y => ?_, fun n hn => ?_⟩,
    fun X I J h2 h3 x y hy => h2.unique (Real.arcosh_pos hΔ) h3 x hy⟩
  · exact congrArg (fun u : Circ => (circHeights Δ hΔ).IM (holes l T) D u y) (AddCircle.coe_add_period (2 * π) x)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
    refine ⟨h1.harm n, fun x => h1.zero n x, fun x => ?_⟩
    have h2 := h1.normal n (x : Circ)
    simp only [e1]
    rwa [(circleModel Δ hΔ).XAx_eq (by omega) (hb n), HalfKernel.cv_swap] at h2

/-! ### The identities (4.14) -/

/-- Two functions that agree for |y| < t have the same derivatives there and the same limits of the derivatives at the edges. -/
theorem deriv_of_eq_strip {t : ℝ} (ht : 0 < t) {f g : ℝ → ℝ} (h : ∀ y, |y| < t → f y = g y) {L : ℝ} :
    (∀ y v, |y| < t → HasDerivAt g v y → HasDerivAt f v y) ∧
    (Tendsto (deriv g) (𝓝[<] t) (𝓝 L) → Tendsto (deriv f) (𝓝[<] t) (𝓝 L)) ∧
    (Tendsto (deriv g) (𝓝[>] (-t)) (𝓝 L) → Tendsto (deriv f) (𝓝[>] (-t)) (𝓝 L)) := by
  have e1 : ∀ y, |y| < t → f =ᶠ[𝓝 y] g := fun y hy =>
    Filter.eventually_of_mem ((isOpen_lt continuous_abs continuous_const).mem_nhds hy) fun v hv => h v hv
  refine ⟨fun y v hy hg => hg.congr_of_eventuallyEq (e1 y hy), fun hg => hg.congr' ?_, fun hg => hg.congr' ?_⟩
  · filter_upwards [Ioo_mem_nhdsLT (show -t < t by linarith)] with y hy using ((e1 y (abs_lt.2 hy)).deriv_eq).symm
  · filter_upwards [Ioo_mem_nhdsGT (show -t < t by linarith)] with y hy using ((e1 y (abs_lt.2 hy)).deriv_eq).symm

/-- **(4.14) (eq:axisX, 07_thermal.tex, l. 130-149), Δ = 1.**  Let l, T solve (4.2)-(4.4) at b, z, H_n = T_n - ρ_n with
ρ_n = T_n/(1 + e^{l_n}), n ≥ 1, and f_{n+1} = s*(a_n - a_{n+2}) - 2s*H_n.  Then X_{n+1} = 2s*(a_n - H_n) = a_{n+1} + f_{n+1}.
Every function I with the data (3.16), harmonic for |y| < 1, zero for y = 0 and with π⁻¹∂_yI(x,0) = X_{n+1}(x), satisfies
∂_yI(x,y) = π(C_yX_{n+1})(x) for |y| < 1.  Here C_yX_{n+1}(x) is the mean of the values at x ± iy of the holomorphic
continuation F of X_{n+1}; it is real, because F is real on ℝ.  For y → ±1 the derivative ∂_yI(x,y) tends to
π(a_n(x) - H_n(x)), that is, CX_{n+1} = a_n - H_n. -/
theorem eq_4_14_isotropic {l T : ℕ → ℝ → ℝ} {b z : ℝ} (hl : Class44 z l ∧ Eq42 sLin 1 b l) (hT : BddRows T ∧ Eq43 sLin l T)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) {n : ℕ} (hn : 1 ≤ n) {X : ℝ → ℝ}
    (hX : ∀ x, X x = 2 * ∫ y, sLin (x - y) * (aLin n y - (T n y - ρ n y))) :
    (∀ x, X x = aLin (n+1) x +
      ((∫ y, sLin (x - y) * (aLin n y - aLin (n+2) y)) - 2 * ∫ y, sLin (x - y) * (T n y - ρ n y))) ∧
    ∃ F : ℂ → ℂ, (∀ w, |w.im| < 1 → DifferentiableAt ℂ F w) ∧ (∀ x : ℝ, F x = X x) ∧
      ∀ I, NormalData 1 X I → ∀ x : ℝ,
        (∀ y : ℝ, |y| < 1 → HasDerivAt (I x) (π * ((F (x + y * Complex.I) + F (x - y * Complex.I)) / 2).re) y) ∧
        Tendsto (deriv (I x)) (𝓝[<] 1) (𝓝 (π * (aLin n x - (T n x - ρ n x)))) ∧
        Tendsto (deriv (I x)) (𝓝[>] (-1)) (𝓝 (π * (aLin n x - (T n x - ρ n x)))) := by
  have e1 : ∀ n y, T n y - ρ n y = holes l T n y := fun n y => sub_fill _ _ _ (hρ n y)
  have hl' := nonlinear_iff.2 hl
  have hT' := linear_iff.2 hT
  have hH : ∀ n, BM (holes l T (n+1)) := fun n => (line_holes hl' hT' n).2
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e2 : ∀ x, X x = lineModel.XAx (holes l T) (n+2) x := fun x => by
    rw [hX x]; simp only [e1]
    rw [lineModel.XAx_eq (by omega) (hH n), HalfKernel.cv_swap, ← sLin_eq]; rfl
  obtain ⟨d1, -, d3⟩ := second_identity_isotropic hl' hT'
  obtain ⟨⟨F, f1, f2, f3⟩, f4⟩ := d3 n
  refine ⟨fun x => ?_, F, f1, fun x => by rw [f2 x, e2 x], fun I hI x => ?_⟩
  · rw [e2 x]; simp only [e1]
    unfold Model.XAx Model.fAx
    rw [ite_eq_right (by omega), HalfKernel.cv_swap, HalfKernel.cv_swap, ← sLin_eq]; rfl
  · have k0 : NormalData 1 X (lineHeights.IM (holes l T) (n+2)) :=
      ⟨d1.harm n, d1.zero n, fun x => by rw [e2 x]; exact d1.normal n x⟩
    have k := fun (L : ℝ) => deriv_of_eq_strip (L := L) one_pos fun y hy => hI.unique one_pos k0 x hy
    simp only [e1]
    exact ⟨fun y hy => (k 0).1 y _ hy (f3 x y hy).2, (k _).2.1 (f4 x).1, (k _).2.2 (f4 x).2⟩

/-- **(4.14) for Δ > 1**, with t = arcosh Δ, the strip |y| < t and 2π-periodic functions of x; the assertions are those of
`eq_4_14_isotropic`. -/
theorem eq_4_14_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → AddCircle (2 * π) → ℝ} {b z : ℝ}
    (hl : Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l)
    (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) {n : ℕ} (hn : 1 ≤ n) {X : ℝ → ℝ}
    (hX : ∀ x : ℝ, X x = 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) * (aCir (Real.arcosh Δ) n y - (T n y - ρ n y))) :
    (∀ x : ℝ, X x = aCir (Real.arcosh Δ) (n+1) x +
      ((∫ y, sCir (Real.arcosh Δ) (x - y) * (aCir (Real.arcosh Δ) n y - aCir (Real.arcosh Δ) (n+2) y)) -
        2 * ∫ y, sCir (Real.arcosh Δ) (x - y) * (T n y - ρ n y))) ∧
    ∃ F : ℂ → ℂ, (∀ w, |w.im| < Real.arcosh Δ → DifferentiableAt ℂ F w) ∧ (∀ x : ℝ, F x = X x) ∧
      ∀ I, NormalData (Real.arcosh Δ) X I → ∀ x : ℝ,
        (∀ y : ℝ, |y| < Real.arcosh Δ →
          HasDerivAt (I x) (π * ((F (x + y * Complex.I) + F (x - y * Complex.I)) / 2).re) y) ∧
        Tendsto (deriv (I x)) (𝓝[<] (Real.arcosh Δ)) (𝓝 (π * (aCir (Real.arcosh Δ) n x - (T n x - ρ n x)))) ∧
        Tendsto (deriv (I x)) (𝓝[>] (-Real.arcosh Δ)) (𝓝 (π * (aCir (Real.arcosh Δ) n x - (T n x - ρ n x)))) := by
  have ht := Real.arcosh_pos hΔ
  have e1 : ∀ n y, T n y - ρ n y = holes l T n y := fun n y => sub_fill _ _ _ (hρ n y)
  rw [sCir_eq] at hl hT hX ⊢
  have hl' := nonlinear_iff.2 hl
  have hT' := linear_iff.2 hT
  have hH : ∀ n, Continuous (holes l T (n+1)) := fun n => circ_holes hΔ hl' hT' n
  have hb : ∀ n, BM (holes l T (n+1)) := fun n => (Reg.of_circ (hH n)).bm
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have e2 : ∀ x : ℝ, X x = (circleModel Δ hΔ).XAx (holes l T) (n+2) (x : Circ) := fun x => by
    rw [hX x]; simp only [e1]
    rw [(circleModel Δ hΔ).XAx_eq (by omega) (hb n), HalfKernel.cv_swap]; rfl
  obtain ⟨d1, -, d3⟩ := second_identity_easyAxis hΔ hl' hT'
  obtain ⟨⟨F, f1, f2, f3⟩, f4⟩ := d3 n
  refine ⟨fun x => ?_, F, f1, fun x => by rw [f2 x, e2 x], fun I hI x => ?_⟩
  · rw [e2 x]; simp only [e1]
    unfold Model.XAx Model.fAx
    rw [ite_eq_right (by omega), HalfKernel.cv_swap, HalfKernel.cv_swap]; rfl
  · have k0 : NormalData (Real.arcosh Δ) X fun x y => (circHeights Δ hΔ).IM (holes l T) (n+2) (x : Circ) y :=
      ⟨d1.harm n, fun x => d1.zero n x, fun x => by rw [e2 x]; exact d1.normal n x⟩
    have k := fun (L : ℝ) => deriv_of_eq_strip (L := L) ht fun y hy => hI.unique ht k0 x hy
    simp only [e1]
    exact ⟨fun y hy => (k 0).1 y _ hy (f3 x y hy).2, (k _).2.1 (f4 x).1, (k _).2.2 (f4 x).2⟩

/-! ### The equilibrium densities -/

/-- The densities ρ_j are integrable and nonnegative, with Σ_j j∫ρ_j < ∞. -/
theorem dens_isotropic {l T : ℕ → ℝ → ℝ} {b z : ℝ} (hl : Class44 z l ∧ Eq42 sLin 1 b l) (hT : BddRows T ∧ Eq43 sLin l T)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) : Raw.Dn volume (fun j : ℕ => j) ρ := by
  have e2 : (fun j x => T j x - holes l T j x) = ρ := by
    funext j x
    have e1 : T j x - ρ j x = holes l T j x := sub_fill _ _ _ (hρ j x)
    rw [← e1]; ring
  rw [← e2]
  exact Raw.Dn.of_competitor (M := lineModel) (equilibrium_competitor lineModel
    (by rw [← sLin_eq]; exact nonlinear_iff.2 hl) (by rw [← sLin_eq]; exact linear_iff.2 hT))

theorem dens_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℕ → AddCircle (2 * π) → ℝ} {b z : ℝ}
    (hl : Class44 z l ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b l)
    (hT : BddRows T ∧ Eq43 (sCir (Real.arcosh Δ)) l T)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T j x / (1 + Real.exp (l j x))) :
    Raw.Dn volume (fun j : ℕ => j) ρ ∧ ∀ j, 1 ≤ j → Measurable (ρ j) := by
  have e2 : (fun j x => T j x - holes l T j x) = ρ := by
    funext j x
    have e1 : T j x - ρ j x = holes l T j x := sub_fill _ _ _ (hρ j x)
    rw [← e1]; ring
  have h2 := dens_circ hΔ (by rw [← sCir_eq]; exact nonlinear_iff.2 hl) (by rw [← sCir_eq]; exact linear_iff.2 hT)
  have e3 : ∀ j, (fun x => T j x - holes l T j x) = ρ j := fun j => congrFun e2 j
  rw [e2] at h2
  exact ⟨h2.1, fun j hj => by rw [← e3 j]; exact h2.2 j hj⟩

/-! ### Theorem A(i), (ii) -/

section Laws
variable {Ω : ℕ → Type u} [∀ n, MeasurableSpace (Ω n)] [∀ n, DiscreteMeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {m : ∀ n, Ω n → ℕ}

/-- **Theorem A(i), (ii), Δ = 1** (01_statement.tex, l. 126-142, (1.6)).  Let l, T solve (4.2)-(4.4) for all z, b, let z ≤ 0 with
P_z(b,z) = ν - 1/2, and ρ_j = T_j/(1 + e^{l_j}).  Let the roots w_n(ω) of a sequence of laws P_n be invariant under conjugation
(Lemma 2.1), with νrL + o(L) roots, and let the first limit (3.15) hold for every dimension D ≥ 1, with η = i, the phase
φ_D = 0, the strip |y| < 1 and the functions I_D of (3.16) and (4.14); for D = 1, where F_{01} = h_0 and I_1 = 0, it always
holds (`limit_315_isotropic` in `ClaudeTBAMainH5`).  Then Σ_j j∫ρ_j = ν, in probability
μ_L ⟹ Σ_j Σ_{k=1}^j (x ↦ x + i(2k-j-1))_*(ρ_j dx) without loss of mass to infinity, and there are disjoint strings of the
lengths j = 1, 2, … that cover all but o(L) physical roots with maximum deviation tending to zero, whose centres
of type j have the limit density ρ_j, or 2ρ_j on x > 0 for open ends. -/
theorem theorem_A_laws_isotropic {l T : ℝ → ℝ → ℕ → ℝ → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 sLin 1 b (l z b)) (hT : ∀ z b, BddRows (T z b) ∧ Eq43 sLin (l z b) (T z b))
    {b z ν : ℝ} (hz : z ≤ 0) (hd : HasDerivAt (fun z => pressureP sLin aLin 1 b (l z b)) (ν - 1 / 2) z)
    {ρ : ℕ → ℝ → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData 1 (fun x => 2 * ∫ y, sLin (x - y) * (aLin n y - (T z b n y - ρ n y))) (I (n+1)))
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Unit} (hw : rational.ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → rational.Limit315A P e w D 0 1 (I D)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    rational.RootsConverge P e w (rational.target (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ) ∧
    ∃ S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω),
      rational.StringsCover P e w (fun j : ℕ => j) (fun j k => (2 * (k:ℝ) - j - 1) * 1) ρ S := by
  have e1 : ∀ n y, T z b n y - ρ n y = hole (l z b) (T z b) n y := fun n y => sub_fill _ _ _ (hρ n y)
  have e2 : (fun j x => T z b j x - hole (l z b) (T z b) j x) = ρ := by
    funext j x; rw [← e1]; ring
  have e3 : ∀ j y, T z b j y - hole (l z b) (T z b) j y = ρ j y := fun j y => congrFun (congrFun e2 j) y
  simp only [e1] at hI
  obtain ⟨h0, h1⟩ := weak_isotropic hl hT hz hd hI1 hI hw hν h
  simp only [e3] at h0 h1
  exact ⟨h0, h1, strings_line (dens_isotropic (hl z b) (hT z b) hρ) h1⟩

/-- **Theorem A(i), (ii), Δ > 1**: the same on ℂ/2πℤ with η = i arcosh Δ, the strip |y| < arcosh Δ, the angles
θ_{j,k} = (2k-j-1) arcosh Δ and densities on ℝ/2πℤ; for open ends the physical roots have 0 < x < π. -/
theorem theorem_A_laws_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {l T : ℝ → ℝ → ℕ → AddCircle (2 * π) → ℝ}
    (hl : ∀ z b, Class44 z (l z b) ∧ Eq42 (sCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
    (hT : ∀ z b, BddRows (T z b) ∧ Eq43 (sCir (Real.arcosh Δ)) (l z b) (T z b)) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => pressureP (sCir (Real.arcosh Δ)) (aCir (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b (l z b))
      (ν - 1 / 2) z)
    {ρ : ℕ → AddCircle (2 * π) → ℝ} (hρ : ∀ j x, ρ j x = T z b j x / (1 + Real.exp (l z b j x)))
    {I : ℕ → ℝ → ℝ → ℝ} (hI1 : ∀ x y, I 1 x y = 0)
    (hI : ∀ n, 1 ≤ n → NormalData (Real.arcosh Δ) (fun x : ℝ => 2 * ∫ y, sCir (Real.arcosh Δ) (x - y) *
      (aCir (Real.arcosh Δ) n y - (T z b n y - ρ n y))) (I (n+1)))
    {e : Bdry} {w : ∀ n ω, Fin (m n ω) → ℂ ⊕ Bool} (hw : (trigonometric Δ).ConjInv w) (hν : RootNumber P e m ν)
    (h : ∀ D, 1 ≤ D → (trigonometric Δ).Limit315A P e w D 0 (Real.arcosh Δ) (I D)) :
    HasSum (fun j : ℕ => (j:ℝ) * ∫ x, ρ j x) ν ∧
    (trigonometric Δ).RootsConverge P e w ((trigonometric Δ).target (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) fun j x => ρ j x) ∧
    ∃ S : ∀ n ω, Choice (fun j : ℕ => j) (m n ω), (trigonometric Δ).StringsCover P e w (fun j : ℕ => j)
      (fun j k => (2 * (k:ℝ) - j - 1) * Real.arcosh Δ) (fun j x => ρ j x) S := by
  have e1 : ∀ n y, T z b n y - ρ n y = hole (l z b) (T z b) n y := fun n y => sub_fill _ _ _ (hρ n y)
  have e2 : (fun j x => T z b j x - hole (l z b) (T z b) j x) = ρ := by
    funext j x; rw [← e1]; ring
  have e3 : ∀ j y, T z b j y - hole (l z b) (T z b) j y = ρ j y := fun j y => congrFun (congrFun e2 j) y
  simp only [e1] at hI
  obtain ⟨h0, h1⟩ := weak_easyAxis hΔ hl hT hz hd hI1 hI hw hν h
  simp only [e3] at h0 h1
  have h2 := dens_easyAxis hΔ (hl z b) (hT z b) hρ
  exact ⟨h0, h1, strings_circ h2.1 h2.2 h1⟩

end Laws

#print axioms midline_isotropic
#print axioms midline_easyAxis
#print axioms eq_4_14_isotropic
#print axioms eq_4_14_easyAxis
#print axioms theorem_A_laws_isotropic
#print axioms theorem_A_laws_easyAxis
end XXZ.AnnalsGibbs.TBA.Main
end
