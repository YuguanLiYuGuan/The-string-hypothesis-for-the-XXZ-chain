import AnnalsGibbs.ClaudeTBAHot
import AnnalsGibbs.ClaudeTBASecB
import AnnalsGibbs.ClaudeTBARaw

/-!
Small statements of Sections 1.1, 1.2 and 7.1.

The function φ(w) = w/2 of the isotropic chain is the limit of sin(tw/2)/t as t → 0 (01_statement.tex, l. 52-54).  The
configuration without down spins is an eigenvector of 𝐇 with the eigenvalue g_- + g_+ for open ends and 0 for the twisted
periodic chain; this is the vacuum term of the energy formula (14_limits.tex, l. 87).  Two families of empirical distributions
whose points differ by at most δ_L → 0 have the same weak limits, and the limit of one of them exists if and only if that of the
other does (01_introduction.tex, l. 69-71).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real Matrix BoundedContinuousFunction

namespace XXZ.AnnalsGibbs.TBA

/-- **The rational limit** (01_statement.tex, l. 52-54).  With φ(w) = sin(w/2) on the circle, φ(tw)/t → w/2 as t → 0, and the
derivatives with respect to w converge to 1/2. -/
theorem Raw.rational_limit (w : ℂ) : Tendsto (fun t : ℝ => phiT (t * w) / t) (𝓝[≠] 0) (𝓝 (phiR w)) ∧
    Tendsto (fun t : ℝ => deriv (fun w : ℂ => phiT (t * w) / t) w) (𝓝[≠] 0) (𝓝 (deriv phiR w)) := by
  have hR : HasDerivAt phiR (1/2) w := by unfold phiR; exact (hasDerivAt_id w).div_const 2
  constructor
  · have h2 : HasDerivAt (fun s : ℂ => Complex.sin (s * w / 2)) (Complex.cos (0 * w / 2) * (1 * w / 2)) ((0:ℝ):ℂ) := by
      rw [Complex.ofReal_zero]
      exact (((hasDerivAt_id (0:ℂ)).mul_const w).div_const 2).csin
    rw [zero_mul, zero_div, Complex.cos_zero, one_mul, one_mul] at h2
    have h1 : HasDerivAt (fun t : ℝ => Complex.sin ((t:ℂ) * w / 2)) (w / 2) 0 := h2.comp_ofReal
    have h4 := h1.tendsto_slope_zero
    refine h4.congr fun t => ?_
    unfold phiT
    rw [zero_add, Complex.ofReal_zero, zero_mul, zero_div, Complex.sin_zero, sub_zero, Complex.real_smul, Complex.ofReal_inv]
    ring
  · rw [hR.deriv]
    have h1 : ∀ᶠ t : ℝ in 𝓝[≠] 0, Complex.cos ((t:ℂ) * w / 2) / 2 = deriv (fun w : ℂ => phiT (t * w) / t) w := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
      have h2 : HasDerivAt (fun w : ℂ => phiT (t * w) / t) (Complex.cos ((t:ℂ) * w / 2) * (t * 1 / 2) / t) w := by
        unfold phiT
        exact ((((hasDerivAt_id w).const_mul (t:ℂ)).div_const 2).csin).div_const _
      rw [h2.deriv]
      field_simp
    refine Tendsto.congr' h1 ?_
    have h3 : Continuous fun t : ℝ => Complex.cos ((t:ℂ) * w / 2) / 2 := by fun_prop
    have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h4

namespace Chain

/-- The interaction of two different sites vanishes on the configuration without down spins. -/
theorem bond_vacuum {n : ℕ} (Δ φ : ℝ) {j k : Fin n} (h : j ≠ k) (σ : Conf n) : bond Δ φ j k σ (fun _ => false) = 0 := by
  have h1 : ((1/2 : ℂ) • (pauliX + Complex.I • pauliY)) (σ j) false = 0 := by cases σ j <;> simp [pauliX, pauliY]
  have h1' : ((1/2 : ℂ) • (pauliX + Complex.I • pauliY)) (σ k) false = 0 := by cases σ k <;> simp [pauliX, pauliY]
  have e1 : (sp j * sm k : Matrix (Conf n) (Conf n) ℂ) σ (fun _ => false) = 0 := by
    unfold sp sm
    rw [site_mul h, h1, zero_mul, ite_self]
  have e2 : (sm j * sp k : Matrix (Conf n) (Conf n) ℂ) σ (fun _ => false) = 0 := by
    unfold sp sm
    rw [site_mul h, h1', mul_zero, ite_self]
  unfold bond
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, e1, e2, zz_diag,
    Matrix.smul_apply]
  have e3 : Matrix.diagonal (fun σ : Conf n => (((if σ j = σ k then 0 else -(1/2) : ℝ)) : ℂ)) σ (fun _ => false) = 0 := by
    by_cases e : σ = fun _ => false
    · subst e; rw [Matrix.diagonal_apply_eq]; simp
    · rw [Matrix.diagonal_apply_ne _ e]
  rw [e3]; simp

/-- **The vacuum term** (14_limits.tex, l. 87).  The configuration without down spins is an eigenvector of 𝐇, with the eigenvalue
g_- + g_+, g_± = h_±/J, for open ends and 0 for periodic ends. -/
theorem vacuum (J h hL hR Δ φ : ℝ) (per : Bool) (n : ℕ) :
    bH J h hL hR Δ φ per n *ᵥ Pi.single (fun _ => false) 1 =
      ((if per then 0 else hL / J + hR / J : ℝ) : ℂ) • Pi.single (fun _ => false) 1 := by
  have h0 : (Fin.last (n+1)) ≠ (0 : Fin (n+2)) := (Fin.last_pos).ne'
  have hz : ∀ (i : Fin (n+2)) (σ : Conf (n+2)), sz i σ (fun _ => false) = (1/2) * (1 : Matrix (Conf (n+2)) (Conf (n+2)) ℂ) σ
      (fun _ => false) := fun i σ => by
    rw [sz_diag]
    by_cases e : σ = fun _ => false
    · subst e; rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq]; simp
    · rw [Matrix.diagonal_apply_ne _ e, Matrix.one_apply_ne e, mul_zero]
  have hs : ∀ σ : Conf (n+2), (∑ j : Fin (n+1), bond Δ 0 j.castSucc j.succ) σ (fun _ => false) = 0 := fun σ => by
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => bond_vacuum Δ 0 (Fin.castSucc_lt_succ).ne σ
  ext σ
  rw [Matrix.mulVec_single_one, bH_core]
  have e1 : (Pi.single (fun _ => false) 1 : Conf (n+2) → ℂ) σ = (1 : Matrix (Conf (n+2)) (Conf (n+2)) ℂ) σ (fun _ => false) := by
    by_cases e : σ = fun _ => false
    · subst e; rw [Pi.single_eq_same, Matrix.one_apply_eq]
    · rw [Pi.single_eq_of_ne e, Matrix.one_apply_ne e]
  rw [Pi.smul_apply, e1]
  change ((-2 / J : ℂ) • core J hL hR Δ φ per n) σ (fun _ => false) = _
  unfold core
  rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, hs, smul_zero, zero_add]
  cases per
  · simp only [Bool.false_eq_true, ite_false]
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, hz, hz]
    simp only [smul_eq_mul]
    push_cast
    ring
  · simp only [ite_true]
    rw [Matrix.smul_apply, bond_vacuum Δ φ h0]
    simp

/-- **Weak limits exist simultaneously and agree** (01_introduction.tex, l. 69-71).  Let the points at x_j ± ia be moved to x_j ±
i(a+1/L).  The empirical distributions of the former converge weakly to μ if and only if those of the latter do. -/
theorem weak_iff (a : ℝ) {m : ℕ → ℕ} (x : ∀ L, Fin (m L) → ℝ) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] :
    (∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun L => (∑ j, (f (x L j, a) + f (x L j, -a))) / (2 * m L)) atTop (𝓝 (∫ q, f q ∂μ))) ↔
    ∀ f : ℝ × ℝ →ᵇ ℝ, Tendsto (fun L : ℕ => (∑ j, (f (x L j, a + 1 / L) + f (x L j, -(a + 1 / L)))) / (2 * m L)) atTop
      (𝓝 (∫ q, f q ∂μ)) := by
  refine ⟨fun h => (weak_not_enough a x μ h).1, fun h f => ?_⟩
  have hc : ∀ L, (Fintype.card (Fin (m L) × Bool) : ℝ) = 2 * m L := fun L => by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; push_cast; ring
  have h2 := weak_shift μ (κ := fun L => Fin (m L) × Bool) (p := fun L j => (x L j.1, if j.2 then a + 1 / L else -(a + 1 / L)))
    (p' := fun L j => (x L j.1, if j.2 then a else -a)) tendsto_one_div_atTop_nhds_zero_nat (fun L => by positivity)
    (fun L j => ?_) (fun f => ?_) f
  · refine h2.congr fun L => ?_
    rw [Fintype.sum_prod_type, hc]
    simp
  · have h1 : (0:ℝ) ≤ 1 / L := by positivity
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_le h1 ?_
    cases j.2
    · change |-a - -(a + 1 / (L:ℝ))| ≤ 1 / L
      rw [show -a - -(a + 1 / (L:ℝ)) = 1 / L by ring, abs_of_nonneg h1]
    · change |a - (a + 1 / (L:ℝ))| ≤ 1 / L
      rw [show a - (a + 1 / (L:ℝ)) = -(1 / L) by ring, abs_neg, abs_of_nonneg h1]
  · refine (h f).congr fun L => ?_
    rw [Fintype.sum_prod_type, hc]
    simp

end Chain

#print axioms Raw.rational_limit
#print axioms Chain.vacuum
#print axioms Chain.weak_iff
end XXZ.AnnalsGibbs.TBA
end
