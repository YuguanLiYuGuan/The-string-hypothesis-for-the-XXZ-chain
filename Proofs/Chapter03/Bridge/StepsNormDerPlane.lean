import Bridge.StepsNormDer
import StringsIX.OppStrictLocal
import StringsIX.SplitIXDerLaw

/-!
The norm bound after (3.14), 04_inversion.tex:345-348, for the finite chains with Δ = cos πα, 0 < α ≤ 1/2, and every row j of the
table of Section 4.3, D = D_j.  The chains are periodic with a twist or open with two end fields.  With A = F_{0D}, B = F_{1,D+1}
and p_D = AB/(h_0h_D) at w = ζ + iφ_D - Dη, ζ in a compact subset K of the strip |Im ζ| < πc_j without Re ζ = 0:

* `p_all`: |p_D| ≤ C for all lengths L, all sectors and all joint eigenvectors (`Vec`), from the bound of the matrix 𝐩_D.
* `wron_all`: |(AB' - A'B)/(2rLh_0h_D)| ≤ C in the same way, because the derivative of the product of the two displaced fused
  transfer matrices is a sum over the L sites, with bounded passes on both sides of the differentiated site (`residual_near`).
* `norm_split_plane`: |AB'/(rLh_0h_D)| ≤ C and |A'B/(rLh_0h_D)| ≤ C; these are p_DB'/(rLB) and p_DA'/(rLA).
* `norm_matrix_plane`: the matrices with these eigenvalues at the joint eigenvectors of all sectors have operator norm at most C.

The bounds do not depend on the inverse temperature or on the sector.  There is no premise on the chain.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Lim Seg Plane Ang Inv
open Inversion.Reorder.Fusion.Selection (Frame Values Coeff Fixed)
open Inversion.Reorder.Fusion
open Inversion.Reorder (op norm_op State)
open Gibbs.Bond (liftVector lift_unit)
open Q.Generic (spinBasis)
open StringsIX.Resonance.Opp.General (stripProduct strip_off residual residual_action open_bound periodic_bound
  start_local_bounds strip_difference stripFactor stripDen scale scale_one_le)
open Step61.Site.Fusion.Spin.MetricForm

/-- A joint eigenvector of the chain of length L: a sector N, an orthonormal basis V of joint eigenvectors of the transfer matrices
in it with eigenvalue functions f and the polynomials q of Lemma 2.1, and an index i. -/
structure Vec (per : Bool) (t a g : ℝ) (L : ℕ) where
  /-- the number of down spins -/
  N : ℕ
  /-- the basis -/
  V : Frame L N
  /-- the eigenvalue functions -/
  f : Values L N
  /-- the polynomials -/
  q : Coeff L N
  fixed : Fixed per L N t a g V f q
  /-- the index of the vector -/
  i : Sector L N

variable {per : Bool} {M : ℕ} {ph : Bool} {t δ a g : ℝ}

/-- p_D is an eigenvalue of the matrix 𝐩_D for every joint eigenvector in every sector. -/
theorem vec_action {L : ℕ} (x : Vec per t a g L) {ζ : ℂ} (hζ : ζ.re ≠ 0) :
    op (pMat per M L t a g (Twisted.start M t ζ)) (liftVector (spinBasis x.V x.i)) =
      stripProduct per M L t a g (x.f x.i) ζ • liftVector (spinBasis x.V x.i) := by
  obtain ⟨N, V, f, q, h, i⟩ := x
  cases per
  · exact (Ends.mk t a g).p_eigen (strip_off hζ M t) (h.open_line i) fun j _ k _ =>
      (Ends.mk t a g).full_step (strip_off hζ M t) L j k
  · exact Twisted.p_eigen (strip_off hζ M t) (h.periodic_line i) (M+1)

/-- The derivative of the product of the two displaced fused transfer matrices is O(L) in norm, uniformly near every point. -/
theorem residual_near (hn : Complex.sinh (Complex.I*t) ≠ 0) {v : ℂ} (hv : v ∈ Twisted.domain ph δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ w in 𝓝 v, ∀ L : ℕ, 1 ≤ L → ‖residual per (M+1) L t a g (Twisted.start M t w) 0‖ ≤ C * L := by
  obtain ⟨R, D, hR, hD, hU⟩ := start_local_bounds hv hp hd
  have hu := strip_off hv.1 M t
  have he : ∀ᶠ w : ℂ in 𝓝 v, (Twisted.start M t w).re ≠ 0 :=
    (Complex.continuous_re.comp (Twisted.start_continuous M t)).continuousAt.eventually_ne hu
  cases per
  · obtain ⟨W, hw⟩ := StringsIX.Resonance.Opp.edgeWeight_local (Ends.mk t a g) hu (M+1)
    refine ⟨|∑ _ : Inversion.Reorder.Terms (M+1) (M+1), (W*(R*R) + W*(D*R + R*D))|, abs_nonneg _, ?_⟩
    filter_upwards [hU, he, ((Twisted.start_continuous M t).tendsto v).eventually hw] with w h' hne hw' L hL
    exact (open_bound hn hne h' hR hD hw' hL).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))
  · refine ⟨|∑ i, ‖StringsIX.Resonance.Opp.twistW (M+1) a i‖ * D|, abs_nonneg _, ?_⟩
    filter_upwards [hU, he] with w h' hne L _
    exact (periodic_bound h' a g L).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Nat.cast_nonneg _))

/-- (AB' - A'B)/(2rLh_0h_D) is bounded near every point, uniformly in L and in the joint eigenvectors of all sectors. -/
theorem difference_near (hn : Complex.sinh (Complex.I*t) ≠ 0) {v : ℂ} (hv : v ∈ Twisted.domain ph δ)
    (hp : ∀ k : ℕ, 0 < k → k ≤ M+1 → 0 < Real.cos (Line.phase ph) * Real.sin (k*t) * Real.sin (((M+2-k:ℕ):ℝ)*t))
    (hd : ∀ k : ℕ, 0 < k → k ≤ M+1 → ∀ j : ℤ, δ ≤ |k*t-j*Real.pi|) :
    ∃ C : ℝ, ∀ᶠ w in 𝓝 v, ∀ x : Σ L, Vec per t a g L, ‖StringsIX.SplitIX.difference (scale per x.1)
      (stripFactor per M x.1 t a g (x.2.f x.2.i) 0) (stripFactor per M x.1 t a g (x.2.f x.2.i) 1)
      (stripDen per M x.1 t a g) w‖ ≤ C := by
  obtain ⟨C, hC, h1⟩ := residual_near (per := per) (a := a) (g := g) hn hv hp hd
  refine ⟨C, ?_⟩
  filter_upwards [h1, Complex.continuous_re.continuousAt.eventually_ne hv.1] with w h2 hw
  rintro ⟨L, x⟩
  dsimp only
  rw [strip_difference hw (x.fixed.analytic x.i), norm_div, Complex.norm_real]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · have h3 : scale per 0 = 0 := by cases per <;> simp [scale]
    rw [h3, norm_zero, div_zero]; exact hC
  have he := residual_action hn (strip_off hw M t) x.fixed (M+1) x.i 0
  simp only [mul_zero, zero_mul, sub_zero] at he
  have h3 := Inversion.eigen_bound (P := op (residual per (M+1) L t a g (Twisted.start M t w) 0)) (lift_unit (spinBasis x.V) x.i)
    (congrArg (WithLp.toLp 2) he) ((norm_op _).le.trans (h2 L hL))
  have h4 : (L:ℝ) ≤ ‖scale per L‖ := by
    have h5 : (0:ℝ) ≤ L := Nat.cast_nonneg L
    cases per
    · change (L:ℝ) ≤ ‖2 * (L:ℝ)‖
      rw [Real.norm_of_nonneg (by linarith)]; linarith
    · change (L:ℝ) ≤ ‖(L:ℝ)‖
      rw [Real.norm_of_nonneg h5]
  have h5 : (0:ℝ) < L := by exact_mod_cast hL
  rw [div_le_iff₀ (h5.trans_le h4)]
  exact h3.trans (mul_le_mul_of_nonneg_left h4 hC)

variable {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hj2 : (j:ℕ∞) ≤ len α)

set_option quotPrecheck false
local notation "𝐅[" L ", " F "]" => fusedT (ends per a g) Complex.sinh Complex.cosh (π*α) L F
local notation "𝐡[" L "]" => (ends per a g).h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L
local notation "𝐰[" ζ "]" => shiftD (π*α) (Ang.phD α j) (dimR α j) ζ

include h0 h1 hj hj2 in
/-- |p_D| ≤ C on compact sets, for all lengths and all joint eigenvectors of all sectors. -/
theorem p_all : BddOn (offLines (π * (row α j).c) {0}) fun L (x : Vec per (π*α) a g L) ζ =>
    Inv.quot (fun w => 𝐡[L] 0 w * 𝐡[L] (dimR α j) w) (𝐅[L, x.f x.i] 0 (dimR α j)) (𝐅[L, x.f x.i] 1 (dimR α j + 1)) 𝐰[ζ] := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  obtain ⟨ν, m, hν, hν', hm, hn, -⟩ := AxPass.exists_density 0 0 (Real.cos (π*α))
  have : ∀ L, Nonempty (Sector L (m L)) := fun L => Q.Generic.sector_index_nonempty (hm L)
  choose V f hV using fun L => exists_joint per L (m L) (π*α) a g
  choose q hF using fun L => (hV L).fixed
  intro K hKU hK
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  obtain ⟨C, hC⟩ := norm_control (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) (by positivity : 0 ≤ π*α) hF hm
    (Gibbs.Bond.interior_of_limit hν hν' hn) hp hd _ (hK.image h2)
    (((maps_phase (parityD α j) (π * (row α j).c)).mono_left hKU).image_subset)
  refine ⟨C, fun ζ hζ L x => ?_⟩
  have hQ := fixed_solves x.fixed x.i
  have h3 := vec_action (M := M) x (maps_phase (parityD α j) (π * (row α j).c) (hKU hζ)).1
  have h4 := (eigen_le (lift_unit _ _) h3).trans (hC _ (mem_image_of_mem _ hζ) L).1
  beta_reduce
  rw [hM, Bax.shiftD_phase (Bax.quot_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2))
    (hQ.fused_pi 1 (M+2+1))) hk, ← prod_eq]
  exact h4

include h0 h1 hj hj2 in
/-- |(AB' - A'B)/(2rLh_0h_D)| ≤ C on compact sets, for all lengths and all joint eigenvectors of all sectors. -/
theorem wron_all : BddOn (offLines (π * (row α j).c) {0}) fun L (x : Vec per (π*α) a g L) ζ =>
    Inv.wron (fun w => 𝐡[L] 0 w * 𝐡[L] (dimR α j) w) (𝐅[L, x.f x.i] 0 (dimR α j)) (𝐅[L, x.f x.i] 1 (dimR α j + 1)) 𝐰[ζ] /
      (2 * (((ends per a g).r * L : ℕ) : ℂ)) := by
  obtain ⟨M, hM, hp, hd⟩ := row_conditions h0 h1 hj hj2
  obtain ⟨k, hk⟩ := phase_parity α j
  intro K hKU hK
  have h2 : Continuous fun ζ : ℂ => ζ + (Line.phase (parityD α j) : ℂ) * Complex.I := by fun_prop
  have hK' := ((maps_phase (parityD α j) (π * (row α j).c)).mono_left hKU).image_subset
  obtain ⟨C, hC⟩ := StringsIX.SplitIX.bound_on_compact (F := fun (x : Σ L, Vec per (π*α) a g L) =>
    StringsIX.SplitIX.difference (scale per x.1) (stripFactor per M x.1 (π*α) a g (x.2.f x.2.i) 0)
      (stripFactor per M x.1 (π*α) a g (x.2.f x.2.i) 1) (stripDen per M x.1 (π*α) a g)) (hK.image h2)
    fun v hv => difference_near (Inversion.Reorder.Fusion.Twisted.sinh_ne hp) (hK' hv) hp hd
  refine ⟨C, fun ζ hζ L x => ?_⟩
  have hQ := fixed_solves x.fixed x.i
  have h3 := hC ⟨L, x⟩ _ (mem_image_of_mem _ hζ)
  dsimp only at h3
  rw [diff_eq, ends_r per a g L, Complex.ofReal_natCast] at h3
  beta_reduce
  rw [hM, Bax.shiftD_phase (Bax.wron_shift (Bax.sgn_sq L _) (Bax.hh_pi _ _ (M+2)) (hQ.fused_pi 0 (M+2))
    (hQ.fused_pi 1 (M+2+1))) hk]
  exact h3

include h0 h1 hj hj2 in
/-- **The norm bound after (3.14)**, 0 ≤ Δ < 1, for every row j, in terms of the eigenvalues: on a compact set there is one
constant C with |AB'/(rLh_0h_D)| ≤ C and |A'B/(rLh_0h_D)| ≤ C for all lengths L, all sectors N and all joint eigenvectors. -/
theorem norm_split_plane {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L N : ℕ) (V : Frame L N) (f : Values L N) (q : Coeff L N), Fixed per L N (π*α) a g V f q →
      ∀ i : Sector L N,
      ‖𝐅[L, f i] 0 (dimR α j) 𝐰[ζ] * deriv (𝐅[L, f i] 1 (dimR α j + 1)) 𝐰[ζ] /
        (𝐡[L] 0 𝐰[ζ] * 𝐡[L] (dimR α j) 𝐰[ζ]) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C ∧
      ‖deriv (𝐅[L, f i] 0 (dimR α j)) 𝐰[ζ] * 𝐅[L, f i] 1 (dimR α j + 1) 𝐰[ζ] /
        (𝐡[L] 0 𝐰[ζ] * 𝐡[L] (dimR α j) 𝐰[ζ]) / (((ends per a g).r * L : ℕ) : ℂ)‖ ≤ C := by
  obtain ⟨k, hk⟩ := phD_int α j
  have hL := isLen_len h0 h1
  have hr : ∀ L (x : Vec per (π*α) a g L), ∃ r : Fin ((ends per a g).r * x.N) → ℂ ⊕ Bool, ∃ C : ℂ, C ≠ 0 ∧ ∀ w,
      Bax.poly Complex.sinh Complex.cosh (x.q x.i) (ends per a g) w = C * Qplane r w :=
    fun L x => Bax.roots_plane (ends per a g) (fixed_solves x.fixed x.i).ne
  choose r hr using hr
  obtain ⟨k1, k2⟩ := norm_row (Q := fun L x => Qplane (r L x)) (F := fun L (x : Vec per (π*α) a g L) => 𝐅[L, x.f x.i])
    Complex.differentiable_sinh Complex.differentiable_cosh (ends per a g) (ε := (-1)^k) (Q₀ := Qplane fun i : Fin 0 => i.elim0)
    (by rw [hk]; exact geo_plane (π*α) k ⟨1, fun i => i.elim0⟩) (fun ζ hζ => sinh_row hL hj hj2 hζ)
    (fun L (x : Vec per (π*α) a g L) => (Bax.Solves.plane (fixed_solves x.fixed x.i) (hr L x)).2)
    (Nat.add_pos_left (u_pos α j hj) _) (p_all h0 h1 hj hj2) (wron_all h0 h1 hj hj2)
  obtain ⟨C, hC⟩ := k1 K hKU hK
  obtain ⟨C', hC'⟩ := k2 K hKU hK
  exact ⟨max C C', fun ζ hζ L N V f q h i => ⟨(hC ζ hζ L ⟨N, V, f, q, h, i⟩).trans (le_max_left _ _),
    (hC' ζ hζ L ⟨N, V, f, q, h, i⟩).trans (le_max_right _ _)⟩⟩

include h0 h1 hj hj2 in
/-- **The norm bound after (3.14)** (04_inversion.tex:346-348), 0 ≤ Δ < 1, for every row j: the matrices X, Y on the 2^L spin
configurations with the eigenvalues p_DB'/(rLB) and p_DA'/(rLA) at the joint eigenvectors of all sectors have operator norm at
most C, with one C for all L and all ζ in a compact set.  For given bases X and Y exist and are unique (`exists_matrix`). -/
theorem norm_matrix_plane {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ offLines (π * (row α j).c) {0}) :
    ∃ C : ℝ, ∀ ζ ∈ K, ∀ (L : ℕ) (V : ∀ N, Frame L N) (f : ∀ N, Values L N) (q : ∀ N, Coeff L N),
      (∀ N, Fixed per L N (π*α) a g (V N) (f N) (q N)) → ∀ X Y : Product.Physical L,
      HasEigen V (fun N i => 𝐅[L, f N i] 0 (dimR α j) 𝐰[ζ] * deriv (𝐅[L, f N i] 1 (dimR α j + 1)) 𝐰[ζ] /
        (𝐡[L] 0 𝐰[ζ] * 𝐡[L] (dimR α j) 𝐰[ζ]) / (((ends per a g).r * L : ℕ) : ℂ)) X →
      HasEigen V (fun N i => deriv (𝐅[L, f N i] 0 (dimR α j)) 𝐰[ζ] * 𝐅[L, f N i] 1 (dimR α j + 1) 𝐰[ζ] /
        (𝐡[L] 0 𝐰[ζ] * 𝐡[L] (dimR α j) 𝐰[ζ]) / (((ends per a g).r * L : ℕ) : ℂ)) Y → ‖X‖ ≤ C ∧ ‖Y‖ ≤ C := by
  obtain ⟨C, hC⟩ := norm_split_plane (per := per) (a := a) (g := g) h0 h1 hj hj2 hK hKU
  exact ⟨C, fun ζ hζ L V f q h X Y hX hY =>
    ⟨norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).1) hX,
      norm_of_sectors (fun N i => (hC ζ hζ L N (V N) (f N) (q N) (h N) i).2) hY⟩⟩

#print axioms norm_split_plane
#print axioms norm_matrix_plane
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
