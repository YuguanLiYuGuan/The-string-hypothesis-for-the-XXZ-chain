import Bridge.StepsBase
import AnnalsGibbs.ClaudeTBAGapC12

/-!
Proposition 3.2 (04_inversion.tex:160-168, proof 169-285) for the finite chains with Δ = cos πα, 0 < α ≤ 1/2: the statements that
`StepsBase.lean` does not contain.  The first sentence, |p_D - 1| ≤ Ce^{-γL} on compact sets with probability tending to one, is
`rate_plane` there.  The samples, the law and the notation are those of `StepsBase.lean`; there is no premise on the chain.

* `mean_rate_plane`: the mean absolute errors are exponentially small, E|p_D(ζ) - 1| ≤ Ce^{-γL}, with one C and one γ on every
  compact set, for all rows of the table (04:165-166).
* `cstar_plane`: C_*/h_0 = O(e^{-γL}) at the last level D = s of a root of unity, C_* = F_{1s}, with probability tending to one
  and in absolute mean (04:164-165).
* `norm_p_plane`: the matrix 𝐩_D is bounded in operator norm (04:166-167).

The statements for Δ ≥ 1 are in `StepsNormAxis.lean`.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed open_levels periodic_levels lifted)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open StringsIX.Resonance.Opp.General (stripProduct strip_off)
open Step61.Site.Fusion.Spin.MetricForm

/-! ### The means in Proposition 3.2 -/

section Rate
variable {ι : ℕ → Type} [∀ L, Fintype (ι L)] [∀ L, MeasurableSpace (ι L)] [∀ L, DiscreteMeasurableSpace (ι L)]
  {w : StringsIX.Prob.Weights ι}

/-- `Inversion.Control` contains the bound E‖F(ζ)‖ ≤ Ce^{-γL} for ζ ∈ K and all large L. -/
theorem control_mean {U : Set ℂ} {F : ∀ L, ι L → ℂ → ℂ} {γ : ℝ} (h : Inversion.Control w.p F U γ) {K : Set ℂ} (hKU : K ⊆ U) :
    ∃ C γ' : ℝ, 0 < γ' ∧
      ∀ᶠ L in atTop, ∀ ζ ∈ K, ∫⁻ i, ‖F L i ζ‖ₑ ∂lawM w L ≤ ENNReal.ofReal (C * Real.exp (-(γ' * L))) := by
  obtain ⟨hγ, ⟨C, hC⟩, -⟩ := h
  refine ⟨C, γ, hγ, hC.mono fun L h1 ζ hζ => ?_⟩
  have h2 := h1 ζ (hKU hζ)
  rw [neg_mul] at h2
  rw [lint_lawM]
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h2)
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (w.pos L i) (norm_nonneg _)]
  exact Finset.sum_congr rfl fun i _ => by rw [ENNReal.ofReal_mul (w.pos L i), ofReal_norm]
end Rate

/-- For every compact set K in the strip |Im ζ| < T without the lines Re ζ ∈ E there are C and γ > 0 with E|p_D(ζ) - 1| ≤ Ce^{-γL}
for all ζ ∈ K and all large L, where p_D = F_{0D}F_{1,D+1}/(h_0h_D) at w = ζ + iφ - Dη. -/
def RateM {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] (ℙ : ∀ L, Measure (Ω L)) (t φ T : ℝ) (E : Set ℝ) (H : ℕ → ℕ → ℂ → ℂ)
    (F : ∀ L, Ω L → ℕ → ℕ → ℂ → ℂ) (D : ℕ) : Prop :=
  ∀ K ⊆ offLines T E, IsCompact K → ∃ C γ : ℝ, 0 < γ ∧ ∀ᶠ L in atTop, ∀ ζ ∈ K,
    ∫⁻ ω, ‖Inv.quot (fun w => H L 0 w * H L D w) (F L ω 0 D) (F L ω 1 (D+1)) (shiftD t φ D ζ) - 1‖ₑ ∂ℙ L ≤
      ENNReal.ofReal (C * Real.exp (-(γ * L)))

variable {m : ℕ → ℕ} {V : ∀ L, Frame L (m L)} {f : Inversion.Reorder.Fusion.Ends.Values m} {q : ∀ L, Coeff L (m L)}
  {per : Bool} {a g b : ℝ} [∀ L, Nonempty (Sector L (m L))] {α : ℝ}

/-- **Proposition 3.2, the mean absolute errors**, for the dimensions D_j, phases φ_{D_j} and strips |Im ζ| < πc_j of all rows. -/
theorem mean_rate_plane (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2)
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) :
    RateM (gibbs per (π*α) a g V b) (π*α) (Ang.phD α j) (π * (row α j).c) {0}
      (fun L => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
      (fun L i => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i)) (dimR α j) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (hF L) i
  rw [hM]
  intro K hKU hK
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  obtain ⟨U, -, hKU', -, γ, hγ⟩ := StringsIX.Resonance.Opp.General.product_control b
    (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) ht hF hm hi hp hd _ (hK.image h2)
    (((maps_phase (parityD α j) (π * (row α j).c)).mono_left hKU).image_subset)
  obtain ⟨C, γ', hγ', h3⟩ := control_mean hγ hKU'
  refine ⟨C, γ', hγ', h3.mono fun L h4 ζ hζ => ?_⟩
  refine le_trans (le_of_eq ?_) (h4 _ (mem_image_of_mem _ hζ))
  change ∫⁻ i, _ ∂gibbs per (π*α) a g V b L = ∫⁻ i, _ ∂gibbs per (π*α) a g V b L
  refine lintegral_congr fun i => ?_
  dsimp only
  rw [Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) ((hQ L i).fused_pi 0 (M+2))
    ((hQ L i).fused_pi 1 (M+2+1))) hk, ← prod_eq]
  rfl

/-! ### C_*/h_0 at the last level of a root of unity -/

/-- C_*/h_0, C_* = F_{1,M+2}, for the eigenvalue τ of the transfer matrix, in the notation of StringsIX. -/
def ratioX (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (v : ℂ) : ℂ :=
  if per then Twisted.X t b L M τ v else (Ends.mk t b g).X L M τ v

/-- `ratioX` at the points of the strip is F_{1D}/h_0 at w = ζ + iφ - Dη. -/
theorem ratioX_eq (per : Bool) (M L : ℕ) (t b g : ℝ) (τ : ℂ → ℂ) (ph : Bool) (ζ : ℂ) :
    ratioX per M L t b g τ (Twisted.start M t (ζ + (Line.phase ph : ℂ) * Complex.I)) =
      fusedT (ends per b g) Complex.sinh Complex.cosh t L τ 1 (M+2) (shiftD t (Line.phase ph) (M+2) ζ) /
        (ends per b g).h Complex.sinh Complex.cosh (t * Complex.I) L 0 (shiftD t (Line.phase ph) (M+2) ζ) := by
  rw [← two_start, show M + 2 = 1 + (M+1) by omega]
  cases per
  · change (Ends.mk t b g).spec L τ _ 1 (M+1) / (Ends.mk t b g).edge L _ 0 = _
    rw [edge_op, spec_op]; rfl
  · change Twisted.spec t b L τ _ 1 (M+1) / Twisted.edge t b L _ 0 = _
    rw [edge_per, spec_per]; rfl

/-- The estimates of StringsIX for C_*/h_0 at (M+2)t ∈ πℤ, for both kinds of ends and every joint eigenbasis. -/
theorem ratio_control {M : ℕ} {ph : Bool} {t δ : ℝ} (b : ℝ) (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed per L (m L) t a g (V L) (f L) (q L))
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) {r : ℕ} (hr : (M+2:ℝ)*t = r*Real.pi)
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ Twisted.domain ph δ) :
    ∃ U : Set ℂ, IsOpen U ∧ K ⊆ U ∧ U ⊆ Twisted.domain ph δ ∧
      ∃ γ : ℝ, Inversion.Control (StringsIX.Resonance.Opp.General.law per t a g V b).p
        (fun L i ζ => ratioX per M L t a g (f L i) (Twisted.start M t ζ)) U γ := by
  cases per
  · obtain ⟨U,ho,h₀,h₁,_,γ,_,hγ⟩ := (Ends.mk t a g).compact_basis (open_levels hn h)
      (-2) 0 b hm hi ht' hp hd K hK hk
    have h2 := hγ r hr
    rw [Ends.probabilityH_eq,neg_neg,show 2*b/2=b by ring] at h2
    exact ⟨U,ho,h₀,h₁,γ,h2⟩
  · obtain ⟨U,ho,h₀,h₁,_,γ,_,hγ⟩ := (Twisted.on_compact_for_basis (periodic_levels hn h)
      (J:=-2) (by norm_num) 0 b hm hi hp hd).2 K hK hk
    have h2 := hγ r hr
    rw [Twisted.probabilityH_eq,neg_neg,show 2*b/2=b by ring] at h2
    exact ⟨U,ho,h₀,h₁,γ,h2⟩

/-- **Proposition 3.2, second sentence**, at α = p/s, for the last row J of the table (D_J = s, strip |Im ζ| < πc_J = π/s) and
C_* = F_{1s}: on compact sets without Re ζ = 0 the mean of |C_*/h_0| is at most Ce^{-γL} for all large L, and |C_*/h_0| ≤ Ce^{-γL}
on the whole set with probability tending to one. -/
theorem cstar_plane (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2)
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m) {J : ℕ} (hJ : Complete α J) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (π * (row α J).c) {0}) :
    let R : ∀ L, Sector L (m L) → ℂ → ℂ := fun L i ζ =>
      fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 1 (dimR α J) (shiftD (π*α) (Ang.phD α J) (dimR α J) ζ) /
        (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 (shiftD (π*α) (Ang.phD α J) (dimR α J) ζ)
    (∃ C γ : ℝ, 0 < γ ∧
      ∀ᶠ L in atTop, ∀ ζ ∈ K, ∫⁻ i, ‖R L i ζ‖ₑ ∂gibbs per (π*α) a g V b L ≤ ENNReal.ofReal (C * Real.exp (-(γ * L)))) ∧
    ∃ C γ : ℝ, 0 < γ ∧
      Tendsto (fun L => gibbs per (π*α) a g V b L {i | ¬ ∀ ζ ∈ K, ‖R L i ζ‖ ≤ C * Real.exp (-(γ * L))}) atTop (𝓝 0) := by
  intro R
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 (by exact_mod_cast hJ.isLen.one_le) hJ.isLen.eq_len.le
  obtain ⟨k, hk⟩ := phase_parity α J
  obtain ⟨r, hr⟩ := exists_num hJ
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (hF L) i
  have hr' : (M+2:ℝ)*(π*α) = r*π := by
    have h3 : ((dimR α J : ℕ) : ℝ) * α = r := hr
    rw [hM] at h3
    push_cast at h3
    linear_combination π * h3
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α J) : ℂ) * Complex.I := by fun_prop
  obtain ⟨U, -, hKU', -, γ, hγ⟩ := ratio_control b (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) ht hF hm hi hp hd hr' _
    (hK.image h2) (((maps_phase (parityD α J) (π * (row α J).c)).mono_left hKU).image_subset)
  have hR : ∀ L i ζ, ratioX per M L (π*α) a g (f L i) (Twisted.start M (π*α) (ζ + (Line.phase (parityD α J) : ℂ) * Complex.I)) =
      R L i ζ := fun L i ζ => by
    let G : ℂ → ℂ := fun w => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 1 (M+2) w /
        (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 w
    have hG : ∀ w, G (w + 2 * (π * Complex.I)) = G w := fun w => by
      change fusedT _ _ _ _ _ _ _ _ _ / _ = fusedT _ _ _ _ _ _ _ _ _ / _
      rw [(hQ L i).fused_pi, Bax.h_pi, mul_div_mul_left _ _ (Bax.sgn_ne L _)]
    rw [ratioX_eq]
    change _ = fusedT _ _ _ _ _ _ _ (dimR α J) _ / _
    rw [hM]
    exact (Bax.shiftD_phase (G := G) hG hk (M+2) ζ).symm
  refine ⟨?_, ?_⟩
  · obtain ⟨C, γ', hγ', h3⟩ := control_mean hγ hKU'
    refine ⟨C, γ', hγ', h3.mono fun L h5 ζ hζ => ?_⟩
    refine le_trans (le_of_eq ?_) (h5 _ (mem_image_of_mem _ hζ))
    change ∫⁻ i, _ ∂gibbs per (π*α) a g V b L = ∫⁻ i, _ ∂gibbs per (π*α) a g V b L
    refine lintegral_congr fun i => ?_
    rw [← hR]
    rfl
  · obtain ⟨C, γ', hγ', h4⟩ := control_rate hγ (hK.image h2) hKU'
    refine ⟨C, γ', hγ', h4.congr fun L => ?_⟩
    change gibbs per (π*α) a g V b L _ = _
    congr 1
    ext i
    simp only [mem_ofPred_eq, forall_mem_image]
    refine not_congr (forall_congr' fun ζ => imp_congr_right fun _ => ?_)
    rw [← hR]
    rfl

/-! ### The norm of the matrix 𝐩_D -/

/-- An eigenvalue is at most the operator norm. -/
theorem eigen_le {L : ℕ} {A : Product.Physical L} {x : State L} {c : ℂ} (hx : ‖x‖ = 1) (h : op A x = c • x) : ‖c‖ ≤ ‖A‖ := by
  have h1 := (op A).le_opNorm x
  rwa [h, norm_smul, hx, mul_one, mul_one, norm_op] at h1

/-- The matrix 𝐩_D, D = M+2, with the first edge at v = w/2: the product of the two fused transfer matrices with the eigenvalues
F_{0D}(w), F_{1,D+1}(w), divided by h_0h_D (periodic chain: `Twisted.pMatrix`; open chain: `Ends.pMatrix`). -/
def pMat (per : Bool) (M L : ℕ) (t a g : ℝ) (v : ℂ) : Product.Physical L :=
  if per then Twisted.pMatrix L (M+1) (Line.anisotropy t) v a else (Ends.mk t a g).pMatrix L M v

/-- The norm bound of StringsIX for 𝐩_D and its eigenvalues, for both kinds of ends and every joint eigenbasis. -/
theorem norm_control {M : ℕ} {ph : Bool} {t δ : ℝ} (hn : Complex.sinh (Complex.I*t) ≠ 0) (ht' : 0 ≤ t)
    (h : ∀ L, Fixed per L (m L) t a g (V L) (f L) (q L)) (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 →
      0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|)
    (K : Set ℂ) (hK : IsCompact K) (hk : K ⊆ Twisted.domain ph δ) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMat per M L t a g (Twisted.start M t ζ)‖ ≤ C ∧ ∀ i,
      op (pMat per M L t a g (Twisted.start M t ζ)) (liftVector (lifted V L i)) =
        stripProduct per M L t a g (f L i) ζ • liftVector (lifted V L i) := by
  cases per
  · have hl := open_levels hn h
    obtain ⟨U,_,h₀,h₁,⟨C,hC⟩,_⟩ := (Ends.mk t a g).compact_basis hl (-2) 0 0 hm hi ht' hp hd K hK hk
    refine ⟨C, fun ζ hζ L => ⟨hC ζ (h₀ hζ) L, fun i => ?_⟩⟩
    exact hl.2.2 L i _ (strip_off (hk hζ).1 M t) M
  · have hl := periodic_levels hn h
    obtain ⟨U,_,h₀,h₁,⟨C,hC⟩,_⟩ := (Twisted.on_compact_for_basis hl (J:=-2) (by norm_num) 0 0 hm hi hp hd).2 K hK hk
    refine ⟨C, fun ζ hζ L => ⟨hC ζ (h₀ hζ) L a, fun i => ?_⟩⟩
    exact hl.2.2 L i _ (strip_off (hk hζ).1 M t) (M+1)

/-- **Proposition 3.2, last sentence**, for every row: for ζ in a compact set and all L the matrix 𝐩_D(ζ) on the 2^L spin
configurations has norm at most C, and it has the eigenvalue p_D(ζ) at every vector of the basis.  Hence |p_D(ζ)| ≤ C for every
joint eigenvector. -/
theorem norm_p_plane (hF : ∀ L, Fixed per L (m L) (π*α) a g (V L) (f L) (q L)) (h0 : 0 < α) (h1 : α ≤ 1/2)
    (hm : ∀ L, m L ≤ L) (hi : Gibbs.Bond.Interior m) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α) {K : Set ℂ} (hK : IsCompact K)
    (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    let p : ∀ L, Sector L (m L) → ℂ → ℂ := fun L i ζ =>
      Inv.quot (fun w => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L 0 w *
          (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (dimR α j) w)
        (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 0 (dimR α j))
        (fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L (f L i) 1 (dimR α j + 1))
        (shiftD (π*α) (Ang.phD α j) (dimR α j) ζ)
    (∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMat per (dimR α j - 2) L (π*α) a g
        (Twisted.start (dimR α j - 2) (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I))‖ ≤ C ∧ ∀ i,
      op (pMat per (dimR α j - 2) L (π*α) a g
        (Twisted.start (dimR α j - 2) (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I))) (liftVector (lifted V L i)) =
          p L i ζ • liftVector (lifted V L i)) ∧
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ L i, ‖p L i ζ‖ ≤ C := by
  intro p
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  have ht : 0 ≤ π*α := by positivity
  have hQ : ∀ L i, Bax.Solves (ends per a g) Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L (f L i) (q L i) :=
    fun L i => fixed_solves (hF L) i
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  obtain ⟨C, hC⟩ := norm_control (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) ht hF hm hi hp hd _ (hK.image h2)
    (((maps_phase (parityD α j) (π * (row α j).c)).mono_left hKU).image_subset)
  have hpp : ∀ L i ζ, stripProduct per M L (π*α) a g (f L i) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I) = p L i ζ :=
    fun L i ζ => by
    change _ = Inv.quot _ _ _ _
    rw [hM, Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) ((hQ L i).fused_pi 0 (M+2))
      ((hQ L i).fused_pi 1 (M+2+1))) hk, ← prod_eq]
  have hM2 : dimR α j - 2 = M := by omega
  have key : ∃ C : ℝ, ∀ ζ ∈ K, ∀ L, ‖pMat per (dimR α j - 2) L (π*α) a g
        (Twisted.start (dimR α j - 2) (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I))‖ ≤ C ∧ ∀ i,
      op (pMat per (dimR α j - 2) L (π*α) a g
        (Twisted.start (dimR α j - 2) (π*α) (ζ + (Line.phase (parityD α j) : ℂ) * Complex.I))) (liftVector (lifted V L i)) =
          p L i ζ • liftVector (lifted V L i) := by
    rw [hM2]
    refine ⟨C, fun ζ hζ L => ⟨(hC _ (mem_image_of_mem _ hζ) L).1, fun i => ?_⟩⟩
    rw [← hpp]
    exact (hC _ (mem_image_of_mem _ hζ) L).2 i
  refine ⟨key, ?_⟩
  obtain ⟨C', hC'⟩ := key
  exact ⟨C', fun ζ hζ L i => (eigen_le (lift_unit _ _) ((hC' ζ hζ L).2 i)).trans (hC' ζ hζ L).1⟩

#print axioms mean_rate_plane
#print axioms cstar_plane
#print axioms norm_p_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
