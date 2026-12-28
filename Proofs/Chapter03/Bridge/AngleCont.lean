import Bridge.Analytic
import Bridge.ExtraDefs
import StringsIX.AcrossIXResponse
import StringsIX.OppFiniteLimit

/-!
Continuity of the thermal mean d_D in the angle (04_inversion.tex:284-298, "continuous in the real parameters";
08_easyplane.tex:464-466).

`dMean M t ph b z ζ` is d_D(ζ; b, z) of (3.12) for D = M + 2, η = it and the phase `ph`.  On a compact set of angles, spectral
parameters, inverse temperatures and fields inside the strip of Section 3.1 the bounds of the pass, of its derivative and of the
quotient hold with the same constants (`caps_compact`).  With common clustering constants the finite means converge uniformly at
the rate n^{-1/2} (`finite_error_bound`).  They are continuous in all parameters (`finiteMean_continuous`), and so is the limit
(`dMean_joint`).  The dimension D_k and the parity of φ_{D_k} are constant near an irrational angle (`row_constant`).  So d_{D_k}
is continuous there jointly in the angle, b, z and ζ.  This gives the field `cont` of `Plane.RespAngle`, and (P3) at the
irrational angles follows from the second line of (3.19) at the rational ones.
-/

set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Bridge
open StringsIX StringsIX.Resonance StringsIX.Resonance.Opp
open Inversion.Reorder Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Product Product.ScalarQuotient Resonance.Model
open Gibbs Gibbs.Bond Gibbs.Centered
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped Matrix Matrix.Norms.L2Operator

section Matrices
variable {T : Type} [TopologicalSpace T] {M : ℕ} {η u : T → ℂ}

theorem wt_continuous (hη : Continuous η) (hp : ∀ s, Interior M (η s)) {k : ℕ} (hk : k ≤ M) :
    Continuous fun s => Spin.wt M (η s) k :=
  continuous_iff_continuousAt.2 fun s => Inversion.Reorder.Interior.wt_continuousAt hη (hp s) hk

theorem unitLine_continuous (hη : Continuous η) (hp : ∀ s, Interior M (η s)) (i : Aux M) :
    Continuous fun s => unitLine M (η s) i :=
  continuous_const.mul (wt_continuous hη hp (Nat.lt_succ_iff.1 i.2.rev.isLt))

theorem single_pack {η : ℂ} (hp : Interior M η) (j : Aux M) :
    (Pi.single j 1 : Before M) = (Spin.wt M η j.2.rev.val)⁻¹ • Spin.pack M η (Matrix.single j.1 j.2.rev 1) := by
  rw [Inversion.Reorder.pack_unit, smul_smul,
    inv_mul_cancel₀ (wt_ne_interior hp (Nat.lt_succ_iff.1 j.2.rev.isLt)), one_smul]

theorem trWeight_apply {η : ℂ} (hp : Interior M η) (j : Aux M) :
    trWeight hp j = (Spin.wt M η j.2.rev.val)⁻¹ * ((Matrix.single j.1 j.2.rev (1:ℂ)).trace / ((M:ℂ)+1)) := by
  unfold trWeight
  rw [single_pack hp, map_smul, dualLine_apply, smul_eq_mul]

theorem trWeight_continuous (hη : Continuous η) (hp : ∀ s, Interior M (η s)) (i : Aux M) :
    Continuous fun s => trWeight (hp s) i := by
  simp only [trWeight_apply]
  have hk : i.2.rev.val ≤ M := Nat.lt_succ_iff.1 i.2.rev.isLt
  exact ((wt_continuous hη hp hk).inv₀ fun s => wt_ne_interior (hp s) hk).mul continuous_const

theorem coeff_continuous (hη : Continuous η) (hp : ∀ s, Interior M (η s)) (i j : Aux M) (a b : Coord M) :
    Continuous fun s => Opp.coeff (hp s) i j a b := by
  have hk : j.2.rev.val ≤ M := Nat.lt_succ_iff.1 j.2.rev.isLt
  have h1 : ∀ s, fromPair (hp s) (Pi.single j 1) b =
      (Spin.wt M (η s) j.2.rev.val)⁻¹ * coords M (Matrix.single j.1 j.2.rev 1) b := fun s => by
    rw [single_pack (hp s), map_smul, fromPair_pack, Pi.smul_apply, smul_eq_mul]
  unfold Opp.coeff
  simp only [h1]
  refine (((wt_continuous hη hp hk).inv₀ fun s => wt_ne_interior (hp s) hk).mul continuous_const).mul ?_
  exact continuous_const.mul (wt_continuous hη hp (Nat.lt_succ_iff.1 i.2.rev.isLt))

/-- One site of the pass before normalization, as a function of η, the spectral parameter and the displacement. -/
def oneSite (M : ℕ) (a : Model.Letter) (i j : Aux M) (p : ℂ × ℂ × ℂ) : ℂ :=
  (∑ e : Bool, Pass.pair (Pass.block M p.1 (p.2.1+p.1+p.2.2/4) a.1 e) (Pass.block M p.1 (p.2.1-p.2.2/4) e a.2)) i j

theorem oneSite_contDiff (M : ℕ) (a : Model.Letter) (i j : Aux M) : ContDiff ℂ 1 (oneSite M a i j) := by
  unfold oneSite
  simp only [Matrix.sum_apply, Pass.pair, Pass.block, Spin.L, Matrix.of_apply, Spin.S, Spin.p]
  fun_prop

theorem localK_eq (M : ℕ) (η u G : ℂ) (a : Model.Letter) (z : ℂ) (i j : Aux M) :
    localK M η u G a z i j = G⁻¹ * oneSite M a i j (η, u, z) := rfl

theorem localK_continuous (hη : Continuous η) (hu : Continuous u) {G : T → ℂ} (hG : Continuous G) (h0 : ∀ s, G s ≠ 0)
    (a : Model.Letter) : Continuous fun s => localK M (η s) (u s) (G s) a 0 :=
  continuous_matrix fun i j => by
    simp only [localK_eq]
    exact (hG.inv₀ h0).mul ((oneSite_contDiff M a i j).continuous.comp (hη.prodMk (hu.prodMk continuous_const)))

theorem derivK_continuous (hη : Continuous η) (hu : Continuous u) {G : T → ℂ} (hG : Continuous G) (h0 : ∀ s, G s ≠ 0)
    (a : Model.Letter) : Continuous fun s => derivM (localK M (η s) (u s) (G s) a) :=
  continuous_matrix fun i j => by
    have h1 : ∀ s, derivM (localK M (η s) (u s) (G s) a) i j =
        (G s)⁻¹ * fderiv ℂ (oneSite M a i j) (η s, u s, 0) (0, 0, 1) := fun s => by
      have h2 : HasDerivAt (fun z : ℂ => ((η s, u s, z) : ℂ × ℂ × ℂ)) (0, 0, 1) 0 :=
        (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' _))
      have h3 := ((oneSite_contDiff M a i j).differentiable (by norm_num) (η s, u s, 0)).hasFDerivAt.comp_hasDerivAt (0:ℂ) h2
      exact (h3.const_mul (G s)⁻¹).deriv
    simp only [h1]
    exact (hG.inv₀ h0).mul ((((oneSite_contDiff M a i j).continuous_fderiv (by norm_num)).comp
      (hη.prodMk (hu.prodMk continuous_const))).clm_apply continuous_const)

theorem chainK_continuous (hη : Continuous η) (hu : Continuous u) {G : T → ℂ} (hG : Continuous G) (h0 : ∀ s, G s ≠ 0)
    (w : List Model.Letter) : Continuous fun s => chainK (localK M (η s) (u s) (G s)) w 0 := by
  induction w with
  | nil => simp only [chainK_nil]; exact continuous_const
  | cons a w ih =>
    simp only [chainK_cons]
    exact ih.matrix_mul (localK_continuous hη hu hG h0 a)

theorem chainError_continuous (hη : Continuous η) (hu : Continuous u) {G : T → ℂ} (hG : Continuous G) (h0 : ∀ s, G s ≠ 0)
    (w : List Model.Letter) : Continuous fun s => chainError (localK M (η s) (u s) (G s)) 0 w := by
  induction w with
  | nil => simp only [chainError_nil]; exact continuous_const
  | cons a w ih =>
    have h1 : ∀ s, chainError (localK M (η s) (u s) (G s)) 0 (a :: w) =
        chainError (localK M (η s) (u s) (G s)) 0 w * localK M (η s) (u s) (G s) a 0 +
          chainK (localK M (η s) (u s) (G s)) w 0 * derivM (localK M (η s) (u s) (G s) a) := fun s => by
      rw [chainError_cons 0 (localK_smooth M _ _ _), wordSite_zero, zero_smul, sub_zero]
    simp only [h1]
    exact (ih.matrix_mul (localK_continuous hη hu hG h0 a)).add
      ((chainK_continuous hη hu hG h0 w).matrix_mul (derivK_continuous hη hu hG h0 a))

theorem scalar_continuous (hη : Continuous η) (hu : Continuous u) : Continuous fun s => Spin.scalar M (η s) (u s) := by
  unfold Spin.scalar Spin.S
  fun_prop

theorem derivPass_continuous (hη : Continuous η) (hu : Continuous u) (h0 : ∀ s, Spin.scalar M (η s) (u s) ≠ 0) (n : ℕ)
    (i j : Aux M) : Continuous fun s => derivPass M (η s) (u s) 0 n i j :=
  continuous_matrix fun x y => by
    unfold derivPass
    simp only [error_entry]
    exact (chainError_continuous hη hu (scalar_continuous hη hu) h0 (path false x y)).matrix_elem i j

theorem traceD_continuous (hη : Continuous η) (hu : Continuous u) (h0 : ∀ s, Spin.scalar M (η s) (u s) ≠ 0)
    (hp : ∀ s, Interior M (η s)) (n : ℕ) : Continuous fun s => traceD (hp s) (u s) 0 n := by
  unfold Opp.traceD Opp.columnD
  exact continuous_finsetSum _ fun i _ => (trWeight_continuous hη hp i).smul
    (continuous_finsetSum _ fun j _ => (unitLine_continuous hη hp j).smul (derivPass_continuous hη hu h0 n i j))

/-- The finite mean of the differentiated pass is continuous in η, the spectral parameter, b, z and Δ. -/
theorem finiteMean_continuous (hη : Continuous η) (hu : Continuous u) (h0 : ∀ s, Spin.scalar M (η s) (u s) ≠ 0)
    (hp : ∀ s, Interior M (η s)) {b z Δ : T → ℝ} (hb : Continuous b) (hz : Continuous z) (hΔ : Continuous Δ) (n : ℕ) :
    Continuous fun s => finiteMean (hp s) (b s) (z s) (Δ s) n (u s) := by
  have h1 := Gibbs.state_continuous (free_continuous hb hz hΔ n) fun s => free_self (b s) (z s) (Δ s) n
  have h2 := h1.matrix_mul (traceD_continuous hη hu h0 hp n)
  simp only [finiteMean, mean, Matrix.trace, Matrix.diag_apply]
  exact (continuous_finsetSum _ fun i _ => h2.matrix_elem i i).div_const _

end Matrices

section Caps
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {M : ℕ}

theorem bounded_family {ι : Type*} [Finite ι] {f : ι → T → ℂ} (hf : ∀ i, Continuous (f i)) :
    ∃ W : ℝ, 0 < W ∧ ∀ i s, ‖f i s‖ ≤ W := by
  choose W hW using fun i => isCompact_univ.exists_bound_of_continuousOn (hf i).continuousOn
  obtain ⟨B, hB⟩ := (Set.finite_range W).bddAbove
  exact ⟨max B 1, lt_max_of_lt_right one_pos, fun i s =>
    (hW i s (Set.mem_univ s)).trans ((hB (Set.mem_range_self i)).trans (le_max_left _ _))⟩

/-- The free norms of the part `rem` of the pass that contains the quotient, from those of the quotient, with a constant given by
a bound of the coefficients `coeff`. -/
theorem rem_both {η u : ℂ} (hp : Interior M η) {W : ℝ} (hW : 0 ≤ W) (hc : ∀ i j a b, ‖Opp.coeff hp i j a b‖ ≤ W) {n : ℕ}
    {S : Product.State} {σ : Equiv.Perm (Fin n)} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i j, freeNorm S (ScalarQuotient.entry M η u σ i j) + freeNorm S (ScalarQuotient.entry M η u σ i j)ᴴ ≤ b)
    (i j : Opp.Aux M) :
    freeNorm S (Opp.rem hp u σ i j) + freeNorm S (Opp.rem hp u σ i j)ᴴ ≤ 2 * (Fintype.card (Coord M × Coord M) * W) * b := by
  have e : Opp.rem hp u σ i j = ∑ x : Coord M × Coord M, Opp.coeff hp i j x.1 x.2 • ScalarQuotient.entry M η u σ x.1 x.2 := by
    rw [Fintype.sum_prod_type, rem_eq]
  rw [e]
  refine (Terminal.freeNorm_terms (S := S) (fun x : Coord M × Coord M => ScalarQuotient.entry M η u σ x.1 x.2)
    (fun x => Opp.coeff hp i j x.1 x.2) hb hW (fun x => hc i j x.1 x.2) (fun x => h x.1 x.2)).trans (le_of_eq ?_)
  ring

theorem sum_smul_norm {ι : Type} [Fintype ι] {n : ℕ} {c : ι → ℂ} {X : ι → Physical n} {W R : ℝ} (hW : 0 ≤ W)
    (hc : ∀ i, ‖c i‖ ≤ W) (hX : ∀ i, ‖X i‖ ≤ R) : ‖∑ i, c i • X i‖ ≤ Fintype.card ι * (W * R) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => (norm_smul_le _ _).trans
    (mul_le_mul (hc i) (hX i) (norm_nonneg _) hW)).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {a x y b z Δ : T → ℝ} {phaseBit : Bool}

/-- The bounds `Caps` of the pass, of its derivative and of the quotient hold with the same constants on a compact set of angles,
spectral parameters and temperatures inside the strip of Section 3.1. -/
theorem caps_compact (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) (hb : Continuous b) (hz : Continuous z)
    (hΔ : Continuous Δ) (h : ∀ s, PassNorm.Admissible (M+1) phaseBit (a s) (y s)) (hne : ∀ s, x s ≠ 0)
    (hp : ∀ s, Interior (M+1) (anisotropy (a s))) :
    ∃ B K δ : ℝ, ∀ s, Caps (hp s) (point (M+1) phaseBit (a s) (x s) (y s)) (b s) (z s) (Δ s) B K δ := by
  let η : T → ℂ := fun s => anisotropy (a s)
  let u : T → ℂ := fun s => point (M+1) phaseBit (a s) (x s) (y s)
  have hη : Continuous η := by unfold η anisotropy; fun_prop
  have hu : Continuous u := by unfold u point anisotropy; fun_prop
  have hg : ∀ s, Spin.scalar (M+1) (η s) (u s) ≠ 0 := fun s => scalar_ne_point _ _ _ _ (hne s)
  obtain ⟨H, hH, hU⟩ := uniform_U (M := M) (η := η) (v := u) (PassNorm.Admissible.local_U ha hx hy h hne)
  obtain ⟨C, hC, hw⟩ := bounded_family (T := T) (ι := Fin (M+2) × Fin (M+2))
    (f := fun q s => Spin.wt (M+1) (η s) q.1.val / Spin.wt (M+1) (η s) q.2.val) fun q =>
      (wt_continuous hη hp (Nat.lt_succ_iff.1 q.1.isLt)).div (wt_continuous hη hp (Nat.lt_succ_iff.1 q.2.isLt))
        fun s => wt_ne_interior (hp s) (Nat.lt_succ_iff.1 q.2.isLt)
  obtain ⟨W₁, h1, hW₁⟩ := bounded_family fun i => unitLine_continuous hη hp i
  obtain ⟨W₂, h2, hW₂⟩ := bounded_family fun i => trWeight_continuous hη hp i
  obtain ⟨W₃, h3, hW₃⟩ := bounded_family (ι := (Opp.Aux (M+1) × Opp.Aux (M+1)) × Coord (M+1) × Coord (M+1))
    fun q => coeff_continuous hη hp q.1.1 q.1.2 q.2.1 q.2.2
  obtain ⟨W₄, h4, hW₄⟩ : ∃ W : ℝ, 0 < W ∧ ∀ (i j : Opp.Aux (M+1)) s, ‖derivPass (M+1) (η s) (u s) 0 1 i j‖ ≤ W := by
    choose W hW using fun q : Opp.Aux (M+1) × Opp.Aux (M+1) =>
      isCompact_univ.exists_bound_of_continuousOn (derivPass_continuous hη hu hg 1 q.1 q.2).continuousOn
    obtain ⟨B, hB⟩ := (Set.finite_range W).bddAbove
    exact ⟨max B 1, lt_max_of_lt_right one_pos, fun i j s => (hW (i, j) s (Set.mem_univ s)).trans
      ((hB (Set.mem_range_self (i, j))).trans (le_max_left _ _))⟩
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  obtain ⟨_, hρ⟩ := Gibbs.Bond.free_actual hb hz hΔ
  obtain ⟨W, g, hW, hg', hw'⟩ := ScalarQuotient.compact_free_decay ha hx hy h hne hρ
  let N : ℝ := Fintype.card (Opp.Aux (M+1))
  let N' : ℝ := Fintype.card (Coord (M+1) × Coord (M+1))
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hN' : 0 ≤ N' := Nat.cast_nonneg _
  let R := C * H
  have hR : 0 < R := mul_pos hC hH
  have hpass : ∀ s (n : ℕ) (σ : Equiv.Perm (Fin n)) (i j : Opp.Aux (M+1)), ‖pass0 (M+1) (η s) (u s) σ i j‖ ≤ R := fun s n σ i j =>
    Inversion.Reorder.Interior.norm_pair_of_U (d := bare (M+1) (η s) (u s)) (hp s) rfl σ (hU s n σ) hC.le
      (fun i j => hw (i, j) s) i j
  let Q := R * (N * (N * W₄)) * R
  have hQ : 0 ≤ Q := by positivity
  have hder : ∀ s (n : ℕ) (d : ℂ) (i j : Opp.Aux (M+1)), ‖derivPass (M+1) (η s) (u s) d n i j‖ ≤ (Q + R) * (1 + ‖d‖) * n := by
    intro s n d i j
    have h5 : siteBound (M+1) (η s) (u s) (Spin.scalar (M+1) (η s) (u s)) false R ≤ Q := by
      unfold siteBound Q
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hR.le) hR.le
      refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hW₄ j i s).trans (le_of_eq ?_)
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N]
    rw [derivPass, error_sum]
    have h6 := (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ => site_bound (M := M+1) (η := η s) (u := u s)
      (G := Spin.scalar (M+1) (η s) (u s)) (r := false) (C := R)
      (fun n i j => by rw [← normal_P]; exact hpass s n _ i j) n d i j k)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h6
    refine h6.trans ?_
    rw [mul_comm _ (n:ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    nlinarith [norm_nonneg d, mul_nonneg hQ (norm_nonneg d)]
  have hcol : ∀ s (n : ℕ) (d : ℂ) (i : Opp.Aux (M+1)),
      ‖columnD (M+1) (η s) (u s) d n i‖ ≤ (N * (W₁ * (Q + R))) * (1 + ‖d‖) * n := fun s n d i =>
    (sum_smul_norm h1.le (fun j => hW₁ j s) fun j => hder s n d i j).trans (le_of_eq (by ring))
  have htr : ∀ s (n : ℕ) (d : ℂ),
      ‖Opp.traceD (hp s) (u s) d n‖ ≤ (N * (W₂ * (N * (W₁ * (Q + R))))) * (1 + ‖d‖) * n := fun s n d =>
    (sum_smul_norm h2.le (fun j => hW₂ j s) fun j => hcol s n d j).trans (le_of_eq (by ring))
  let V₁ := N * (W₁ * (Q + R))
  let V₂ := N * (W₂ * V₁)
  let V₃ := 2 * (N' * W₃) * W
  let V₄ := N * (W₂ * R)
  have k1 : 0 ≤ V₁ := by positivity
  have k2 : 0 ≤ V₂ := by positivity
  have k3 : 0 ≤ V₃ := by positivity
  have k4 : 0 ≤ V₄ := by positivity
  let B := W₁ + R + Q + V₁ + V₂ + V₃ + V₄
  have key : ∀ {V : ℝ} {n : ℕ} {d : ℂ}, V ≤ B → V * (1 + ‖d‖) * n ≤ B * (1 + ‖d‖) * n := fun hV => by gcongr
  refine ⟨B, cutConstant J, g, fun s => ⟨by positivity, cutConstant_pos J, hg', xxz_cut (hJ s), fun i => (hW₁ i s).trans ?_,
    fun n i => (sum_smul_norm h2.le (fun j => hW₂ j s) fun j => hpass s n _ j i).trans ?_,
    fun n i j => (hpass s n _ i j).trans ?_,
    fun n i j => ?_, fun n d i j => (hder s n d i j).trans (key ?_), fun n d i => (hcol s n d i).trans (key ?_),
    fun n d => (htr s n d).trans (key ?_)⟩⟩
  · linarith
  · change V₄ ≤ B; linarith
  · linarith
  · have h7 := rem_both (hp s) h3.le (fun i j a b => hW₃ ((i, j), (a, b)) s) (S := rootAt (b s) (z s) (Δ s))
      (σ := Product.order false n) (b := W * Real.exp (-g*n)) (by positivity) (hw' s s n false) i j
    refine (Both.of_add h7).le ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    change V₃ ≤ B; linarith
  · linarith
  · change V₁ ≤ B; linarith
  · change V₂ ≤ B; linarith

end Caps
/-- The finite mean differs from the thermal mean by O(n^{-1/2}) with a constant that depends only on the constants of `Caps`, of
the clustering bounds and on the size of a bond. -/
theorem finite_error_bound {M : ℕ} {η u : ℂ} {hp : Interior M η} {b z Δ B K δ C γ J : ℝ} (h : Caps hp u b z Δ B K δ)
    (hg : Spin.scalar M η u ≠ 0) (hC : 1 ≤ C) (hγ : 0 < γ) (ha : bulkBounds (freeExponent b z Δ) C γ)
    (hJ : 16 * Bond.size b z Δ ≤ J) {n : ℕ} (hn : 0 < n) :
    dist (finiteMean hp b z Δ n u) (centre hp u b Δ z) ≤
      2 * blockCost ((1 + cutConstant J) * incrementCost M B K δ) C γ δ / Real.sqrt n := by
  have hI : 0 ≤ incrementCost M B K δ := (norm_nonneg _).trans (h.increment hg 0).1
  have hb' : 0 ≤ (1 + cutConstant J) * incrementCost M B K δ := by have := cutConstant_pos J; positivity
  have hX := response_diffF_preserves hp u
  have hr := (block_local_returns hX (fun k => (h.increment hg k).1) (fun k => (h.increment hg k).2)).xxz hI hJ
    (translates_inserted false _)
  have hl := length_sum_both hn (free_self b z Δ) hb' hC hγ h.dg hr (ha.1 _ hX) (ha.2 n)
  rw [dist_eq_norm]
  refine (finite_error hp hg b z Δ _ hn).trans ?_
  have h1 : freeNorm (rootAt b z Δ) (Opp.traceD hp u (centre hp u b Δ z) n) ≤
      2 * blockCost ((1 + cutConstant J) * incrementCost M B K δ) C γ δ * Real.sqrt n := by
    rw [centre, traceD_block hp hg]
    exact (le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans hl
  refine (div_le_div_of_nonneg_right h1 (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_div_assoc, Real.sqrt_div_self, div_eq_mul_inv]

section Limit
variable {T : Type} [TopologicalSpace T] [CompactSpace T] {M : ℕ} {a x y b z Δ : T → ℝ} {phaseBit : Bool}

/-- The thermal mean is continuous on a compact set of angles, spectral parameters and temperatures inside the strip of
Section 3.1 if the clustering bounds hold there with common constants. -/
theorem centre_compact_continuous (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) (hb : Continuous b)
    (hz : Continuous z) (hΔ : Continuous Δ) (h : ∀ s, PassNorm.Admissible (M+1) phaseBit (a s) (y s)) (hne : ∀ s, x s ≠ 0)
    (hp : ∀ s, Interior (M+1) (anisotropy (a s))) {C γ : ℝ} (hC : 1 ≤ C) (hγ : 0 < γ)
    (hB : ∀ s, bulkBounds (freeExponent (b s) (z s) (Δ s)) C γ) :
    Continuous fun s => centre (hp s) (point (M+1) phaseBit (a s) (x s) (y s)) (b s) (Δ s) (z s) := by
  obtain ⟨B, K, δ, hc⟩ := caps_compact ha hx hy hb hz hΔ h hne hp
  obtain ⟨J, hJ⟩ := Gibbs.Bond.compact_size hb hz hΔ
  have hη : Continuous fun s => anisotropy (a s) := by unfold anisotropy; fun_prop
  have hu : Continuous fun s => point (M+1) phaseBit (a s) (x s) (y s) := by unfold point anisotropy; fun_prop
  have hg : ∀ s, Spin.scalar (M+1) (anisotropy (a s)) (point (M+1) phaseBit (a s) (x s) (y s)) ≠ 0 :=
    fun s => scalar_ne_point _ _ _ _ (hne s)
  have hl : Tendsto (fun n : ℕ => 2 * blockCost ((1 + cutConstant J) * incrementCost (M+1) B K δ) C γ δ / Real.sqrt n) atTop
      (𝓝 0) := tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hU : TendstoUniformly (fun (n : ℕ) s => finiteMean (hp s) (b s) (z s) (Δ s) n (point (M+1) phaseBit (a s) (x s) (y s)))
      (fun s => centre (hp s) (point (M+1) phaseBit (a s) (x s) (y s)) (b s) (Δ s) (z s)) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε he
    filter_upwards [eventually_gt_atTop 0, hl.eventually_lt_const he] with n hn hε s
    rw [dist_comm]
    exact (finite_error_bound (hc s) (hg s) hC hγ (hB s) (hJ s) hn).trans_lt hε
  exact hU.continuous (Frequently.of_forall fun n => finiteMean_continuous hη hu hg hp hb hz hΔ n)

end Limit

/-- The strip of Section 3.1 is open jointly in the angle and in the height. -/
theorem admissible_joint {m : ℕ} {ph : Bool} {a y : ℝ} (h : PassNorm.Admissible m ph a y) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (a, y), PassNorm.Admissible m ph p.1 p.2 := by
  have hp : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, y), ∀ j : Fin m,
      0 < parity ph * Real.sin ((j.val+1:ℝ)*p.1) * Real.sin ((m-j.val:ℕ)*p.1) := by
    refine eventually_all.mpr fun j => ?_
    have hc : Continuous (fun p : ℝ × ℝ => parity ph * Real.sin ((j.val+1:ℝ)*p.1) * Real.sin ((m-j.val:ℕ)*p.1)) := by
      fun_prop
    exact hc.continuousAt.eventually_const_lt (h.positive j.val j.isLt)
  have hs : ∀ᶠ p : ℝ × ℝ in 𝓝 (a, y), ∀ j : Fin m, ∀ s ∈ Set.Icc (-1:ℝ) 1,
      Real.sin (s*p.2+((j.val+1:ℕ):ℝ)*p.1) ≠ 0 := by
    refine eventually_all.mpr fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have hc : Continuous (fun p : (ℝ × ℝ) × ℝ => Real.sin (p.2*p.1.2+((j.val+1:ℕ):ℝ)*p.1.1)) := by fun_prop
    refine (hc.continuousAt (x := ((a, y), s))).eventually_ne (h.shifted (j.val+1) (by omega) (by omega) (s*y) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hs)
  filter_upwards [hp, hs] with p hu hv
  refine ⟨h.size, fun j hj => hu ⟨j, hj⟩, ?_⟩
  rintro (_ | j) hj hm z hz
  · omega
  by_cases h0 : p.2 = 0
  · rw [h0, abs_zero] at hz
    have h1 := hv ⟨j, by omega⟩ 0 ⟨by norm_num, by norm_num⟩
    rw [zero_mul] at h1
    rw [abs_nonpos_iff.1 hz]
    exact h1
  · have h1 := hv ⟨j, by omega⟩ (z / p.2) (abs_le.mp (by
      rw [abs_div]; exact (div_le_one (abs_pos.2 h0)).2 hz))
    rwa [div_mul_cancel₀ _ h0] at h1

/-- The thermal mean d_D is continuous jointly in the angle, the inverse temperature, the field and the spectral parameter. -/
theorem dMean_joint {M : ℕ} {ph : Bool} {t b z : ℝ} {ζ : ℂ} (hζ : ζ.re ≠ 0) (ha : PassNorm.Admissible (M+1) ph t ζ.im)
    (hc : BergamaschiChen (linkTemperature b z (Real.cos t))) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℂ => dMean M p.1 ph p.2.1 p.2.2.1 p.2.2.2) (t, b, z, ζ) := by
  obtain ⟨C, γ, hC, hγ, hl⟩ := link_bulk_common hc
  have h1 : ∀ᶠ p : ℝ × ℝ × ℝ × ℂ in 𝓝 (t, b, z, ζ), PassNorm.Admissible (M+1) ph p.1 p.2.2.2.im := by
    have hf : Continuous fun p : ℝ × ℝ × ℝ × ℂ => (p.1, p.2.2.2.im) := by fun_prop
    exact hf.continuousAt.eventually (admissible_joint ha)
  have h2 : ∀ᶠ p : ℝ × ℝ × ℝ × ℂ in 𝓝 (t, b, z, ζ), p.2.2.2.re ≠ 0 := by
    have hf : Continuous fun p : ℝ × ℝ × ℝ × ℂ => p.2.2.2.re := by fun_prop
    exact hf.continuousAt.eventually_ne hζ
  have h3 : ∀ᶠ p : ℝ × ℝ × ℝ × ℂ in 𝓝 (t, b, z, ζ),
      pairBound p.2.1 (Real.cos p.1) + 2*|p.2.2.1| < linkTemperature b z (Real.cos t) := by
    have hf : Continuous fun p : ℝ × ℝ × ℝ × ℂ => pairBound p.2.1 (Real.cos p.1) + 2*|p.2.2.1| := by
      unfold pairBound; fun_prop
    refine hf.continuousAt.eventually_lt_const ?_
    unfold linkTemperature
    linarith
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (h1.and (h2.and h3))
  let Z := Metric.closedBall (t, b, z, ζ) r
  have hZ : CompactSpace Z := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hi : ∀ s : Z, Interior (M+1) (anisotropy s.1.1) := fun s =>
    Product.Recovery.interior_nonzero (hball s.2).1.positive
  have hcont := centre_compact_continuous (T := Z) (M := M) (a := fun s => s.1.1) (x := fun s => s.1.2.2.2.re)
    (y := fun s => s.1.2.2.2.im) (b := fun s => s.1.2.1) (z := fun s => s.1.2.2.1) (Δ := fun s => Real.cos s.1.1)
    (phaseBit := ph) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (fun s => (hball s.2).1) (fun s => (hball s.2).2.1) hi hC hγ
    (fun s => hl _ _ _ (free_links (linkTemperature_pos b z (Real.cos t)) (hball s.2).2.2.le))
  have he : (fun s : Z => dMean M s.1.1 ph s.1.2.1 s.1.2.2.1 s.1.2.2.2) = fun s : Z =>
      centre (hi s) (point (M+1) ph s.1.1 s.1.2.2.2.re s.1.2.2.2.im) s.1.2.1 (Real.cos s.1.1) s.1.2.2.1 := by
    funext s
    unfold dMean
    rw [dite_eq_left (hi s)]
    unfold Opp.General.dLimit
    rw [Opp.General.start_eq M ph s.1.1]
    congr 1
    simp
  rw [← he] at hcont
  exact (continuousOn_iff_continuous_domRestrict.2 hcont).continuousAt (Metric.closedBall_mem_nhds _ hr)

section Rows
open Set
open Plane (row len IsLen Inf inf_of_irrational)

/-- The dimension D_k and the parity of the phase φ_{D_k} are constant for the angles near an irrational angle. -/
theorem row_constant {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) (k : ℕ) :
    ∀ᶠ a in 𝓝 α, Inv.dimR a k = Inv.dimR α k ∧ parityD a k = parityD α k := by
  have hI := (inf_of_irrational h0 h1 hi).isInf
  have h2 : α < 1/2 := lt_of_le_of_ne h1 fun h => hi ⟨1/2, by rw [h]; norm_num⟩
  let g : ℝ → ℝ := fun a => min a (1/2)
  have hg : Tendsto g (𝓝 α) (𝓝 α) := by
    have h3 : Continuous g := continuous_id.min continuous_const
    have h4 := h3.tendsto α
    rwa [show g α = α from min_eq_left h1] at h4
  have hg2 : ∀ a, g a ≤ 1/2 := fun a => min_le_right _ _
  have h3 := hI.row_stable h1 hg hg2 k
  have h4 : Tendsto (fun a => π * (1 - (row α k).σ * (row (g a) k).d) - ((row α k).u + (row α k).v) * (π * g a)) (𝓝 α)
      (𝓝 (Ang.phD α k)) :=
    ((((hI.d_tendsto h1 hg hg2 k).const_mul _).const_sub 1).const_mul π).sub ((hg.const_mul π).const_mul _)
  have h5 : Tendsto (fun a => Real.cos (Ang.phD (g a) k)) (𝓝 α) (𝓝 (Real.cos (Ang.phD α k))) := by
    refine ((Real.continuous_cos.tendsto _).comp h4).congr' ?_
    filter_upwards [h3.1] with a ha
    simp only [Function.comp, Ang.phD, ha.1, ha.2.1, ha.2.2]
  have hc : ∀ a, Real.cos (Ang.phD a k) = 1 ∨ Real.cos (Ang.phD a k) = -1 := fun a => by
    obtain ⟨m, hm⟩ := Ang.phD_int a k
    rw [hm]
    have := Real.abs_cos_int_mul_pi m
    exact (abs_eq zero_le_one).1 this
  have h6 : ∀ᶠ a in 𝓝 α, parityD (g a) k = parityD α k := by
    unfold parityD
    rcases hc α with h | h
    · rw [h] at h5 ⊢
      filter_upwards [h5.eventually (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with a ha
      rw [decide_eq_decide]
      exact ⟨fun h' => absurd h' (not_lt.2 ha.le), fun h' => absurd h' (by norm_num)⟩
    · rw [h] at h5 ⊢
      filter_upwards [h5.eventually (gt_mem_nhds (show (-1:ℝ) < 0 by norm_num))] with a ha
      rw [decide_eq_decide]
      exact ⟨fun _ => by norm_num, fun _ => ha⟩
  filter_upwards [h3.1, h6, gt_mem_nhds h2] with a h7 h8 h9
  have e : g a = a := min_eq_left h9.le
  rw [e] at h7 h8
  exact ⟨by unfold Inv.dimR; rw [h7.1, h7.2.1], h8⟩

/-- The strip of the row k: |y| < πc_k is admissible for D_k at the angle πα. -/
theorem row_admissible {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k) (hk2 : (k:ℕ∞) ≤ len α) {y : ℝ}
    (hy : |y| < π * (row α k).c) :
    Product.PassNorm.Admissible (Inv.dimR α k - 2 + 1) (parityD α k) (π*α) y := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hk hk2
  rw [hM, Nat.add_sub_cancel]
  exact Gibbs.Bond.admissible_width (Nat.succ_pos M) hp hd hy

/-- d_{D_k}(ζ; b, z) is continuous jointly in the angle, b, z and ζ at an irrational angle, for Re ζ ≠ 0, |Im ζ| < πc_k. -/
theorem dMean_angle_joint {α b z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) {ζ : ℂ}
    (hζ : ζ.re ≠ 0) (hy : |ζ.im| < π * (row α k).c) (hc : BergamaschiChen (linkTemperature b z (Real.cos (π*α)))) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ × ℂ => dMean (Inv.dimR p.1 k - 2) (π*p.1) (parityD p.1 k) p.2.1 p.2.2.1 p.2.2.2)
      (α, b, z, ζ) := by
  have hk2 : (k:ℕ∞) ≤ len α := by rw [← (inf_of_irrational h0 h1 hi).eq_len]; exact le_top
  have h2 := dMean_joint hζ (row_admissible h0 h1 hk hk2 hy) hc
  have h3 : ContinuousAt (fun p : ℝ × ℝ × ℝ × ℂ => ((π*p.1, p.2) : ℝ × ℝ × ℝ × ℂ)) (α, b, z, ζ) := by fun_prop
  refine (ContinuousAt.comp (x := (α, b, z, ζ)) h2 h3).congr ?_
  have h4 := (continuous_fst.tendsto ((α, b, z, ζ) : ℝ × ℝ × ℝ × ℂ)).eventually (row_constant h0 h1 hi k)
  filter_upwards [h4] with p hp
  simp only [Function.comp, hp.1, hp.2]

/-- **Continuity of d_{D_k} in the angle at an irrational angle**, as stated after (3.12), for real x₀ ≠ 0. -/
theorem dMean_angle {α b z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ} (hx : x₀ ≠ 0)
    (hc : BergamaschiChen (linkTemperature b z (Real.cos (π*α)))) :
    ContinuousWithinAt (fun a => dMean (Inv.dimR a k - 2) (π*a) (parityD a k) b z x₀) (Ioc 0 (1/2)) α := by
  have h2 := dMean_angle_joint (ζ := (x₀:ℂ)) h0 h1 hi hk (by simpa using hx) (by
    rw [Complex.ofReal_im, abs_zero]
    exact mul_pos Real.pi_pos ((inf_of_irrational h0 h1 hi).isInf.c_pos h0 h1 k)) hc
  have h3 : ContinuousAt (fun a : ℝ => ((a, b, z, (x₀:ℂ)) : ℝ × ℝ × ℝ × ℂ)) α := by fun_prop
  exact (ContinuousAt.comp (x := α) h2 h3).continuousWithinAt

/-- The input `RespAngle` at an irrational angle from the input at the rational angles. -/
theorem respAngle_of_rational {α b z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ}
    (hx : x₀ ≠ 0) (hc : BergamaschiChen (linkTemperature b z (Real.cos (π*α))))
    (hr : ∀ a, 0 < a → a ≤ 1/2 → ¬ Irrational a → (k:ℕ∞) ≤ len a →
      Plane.RespPlane a z k x₀ fun b => dMean (Inv.dimR a k - 2) (π*a) (parityD a k) b z x₀) :
    Plane.RespAngle α b z k x₀ fun a b => dMean (Inv.dimR a k - 2) (π*a) (parityD a k) b z x₀ :=
  ⟨hr, dMean_angle h0 h1 hi hk hx hc⟩

/-- **(P3) at an irrational angle**: Im d_{D_k}(x₀; b, z) = πf_{D_k}(x₀) from the second line of (3.19) at the rational angles. -/
theorem imag_irrational_of_rational {α b z : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) (hi : Irrational α) {k : ℕ} (hk : 1 ≤ k) {x₀ : ℝ}
    (hx : x₀ ≠ 0) (hc : BergamaschiChen (linkTemperature b z (Real.cos (π*α))))
    (hr : ∀ a, 0 < a → a ≤ 1/2 → ¬ Irrational a → (k:ℕ∞) ≤ len a →
      Plane.RespPlane a z k x₀ fun b => dMean (Inv.dimR a k - 2) (π*a) (parityD a k) b z x₀) :
    (dMean (Inv.dimR α k - 2) (π*α) (parityD α k) b z x₀).im = π * Plane.fDf α (fun i => (Plane.hole α b z i).fn) k x₀ :=
  imag_irrational h0 h1 hi hk (respAngle_of_rational h0 h1 hi hk hx hc hr)

end Rows

#print axioms finiteMean_continuous
#print axioms caps_compact
#print axioms finite_error_bound
#print axioms centre_compact_continuous
#print axioms admissible_joint
#print axioms dMean_joint
#print axioms row_constant
#print axioms row_admissible
#print axioms dMean_angle_joint
#print axioms dMean_angle
#print axioms respAngle_of_rational
#print axioms imag_irrational_of_rational
end XXZ.AnnalsGibbs.TBA.Bridge
end
