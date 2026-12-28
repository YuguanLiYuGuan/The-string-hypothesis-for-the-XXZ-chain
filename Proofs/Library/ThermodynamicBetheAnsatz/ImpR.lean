import AnnalsGibbs.ClaudeTBAImpL
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.Schwarz

/-!
The passage from rational to irrational easy-plane angles in (6.11) (13c_distinct.tex:124-127), and Lemma 6.4 with the identities
of the finite chain at rational angles.

The first identity of (6.11) for an ordinary row j < J_* is e^{l_j(x)} Z_v(ξ+Dη) Z_v(ξ-Dη) = Z_u(ξ) Z_{u+2v}(ξ), ξ = x + iφ_u,
D = u + v.  Let α be irrational and a_n → α.  In a fixed row j the lengths u, v and the sign at a_n are those at α for large n,
the row is ordinary, and φ_u and l_j(x) converge (`row_limit`, from `Plane.irrational_limit`).  The arguments ξ and ξ ± Dη
converge to points at which the functions at α are defined, because at every angle the endpoint factors φ(ξ ± uη) and
φ(ξ ± (u+2v)η) have no zeros at real rapidities (`row_defined`).  So the identity passes to the limit if Z_d at a_n converges to
Z_d at α locally uniformly in y (`ratio_of_limit`).  This convergence is the local uniformity of the limit (6.7) in the anisotropy
(`conv_in_angle`).  In the same way (6.7) at b = 0, (6.9) and (6.10) pass to the limit (`Ident.limit`).

Two inputs of Lemma 6.4 without (6.11) at the irrational angle, both of which give `Impurity` at α:
- `ImpurityR`: Lemma 6.3, (6.7) at b = 0, (6.9) and (6.10) at α; (6.11) at angles a_n → α; the convergence of Z_d;
- `ImpurityQ`: all identities at rational angles, and Lemma 6.3 as the convergence of holomorphic functions of (y, b).
For the second one we prove that a locally uniform limit of holomorphic functions of two variables is holomorphic
(`holo_of_tendsto`), and that ∂_b of a holomorphic function of (y, b) is holomorphic in y (`deriv_of_holo`).  Its convergence
follows from (6.7) if that limit is locally uniform in the anisotropy and in (y, b) for complex b near the real axis
(`conv_of_limit`).

The second identity of (6.11), ∂_b l_j = 4π sin(πα) σ_j T_j, needs no input.  It is `hasDerivAt_lE`, proved as in the paper: the
identity for finite tables is integrated in b, the limit a_n → α is taken (`dev_eq_integral`), and the result is differentiated by
the continuity of T_j in b.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter Metric
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Imp
open Raw (phiH)
open Plane

/-! ### The four functions of (6.11) are defined at real rapidities -/

/-- φ(x + iπ(2m+1+s)) ≠ 0 for real x, an integer m and |s| < 1. -/
theorem phiH_odd (x : ℝ) (m : ℤ) {s : ℝ} (hs : |s| < 1) :
    phiH (x + ((π * (2 * m + 1 + s) : ℝ) : ℂ) * Complex.I) ≠ 0 := by
  intro h
  obtain ⟨k, -, hk⟩ := Src.phiH_zero h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re,
    mul_one, mul_zero, zero_add, add_zero] at hk
  have h1 : s = ((2 * k - 2 * m - 1 : ℤ) : ℝ) := by
    have h2 : (2 * m + 1 + s : ℝ) = 2 * k := mul_left_cancel₀ Real.pi_ne_zero (by linear_combination hk)
    push_cast; linarith
  have h3 := abs_lt.1 hs
  rw [h1] at h3
  have h4 : (-1 : ℤ) < 2 * k - 2 * m - 1 := by exact_mod_cast h3.1
  have h5 : (2 * k - 2 * m - 1 : ℤ) < 1 := by exact_mod_cast h3.2
  omega

/-- g_d(y) ≠ 0 says that the two endpoint factors φ(y ± dη) do not vanish. -/
theorem gI_ne {a : ℝ} {d : ℕ} {y : ℂ} : gI a d y ≠ 0 ↔ phiH (y + d * eta a) ≠ 0 ∧ phiH (y - d * eta a) ≠ 0 := by
  unfold gI
  rw [show -y + d * eta a = -(y - d * eta a) by ring, show -y - d * eta a = -(y + d * eta a) by ring, phiH_neg, phiH_neg,
    neg_mul_neg, mul_ne_zero_iff, and_comm]

/-- At every angle 0 < a ≤ 1/2, rational or not, and in every row j ≤ J_*(a) the four functions in (6.11) are defined at all real
rapidities x: g_u(ξ), g_{u+2v}(ξ), g_v(ξ+Dη) and g_v(ξ-Dη) do not vanish, where ξ = x + iφ_u and D = u + v. -/
theorem row_defined {a : ℝ} (h0 : 0 < a) (h : a ≤ 1/2) {j : ℕ} (hj : 1 ≤ j) (hjN : (j:ℕ∞) ≤ len a) (x : ℝ) :
    gI a (row a j).u (x + phU a j * Complex.I) ≠ 0 ∧
      gI a ((row a j).u + 2 * (row a j).v) (x + phU a j * Complex.I) ≠ 0 ∧
      gI a (row a j).v (x + phU a j * Complex.I + ((row a j).u + (row a j).v) * eta a) ≠ 0 ∧
      gI a (row a j).v (x + phU a j * Complex.I - ((row a j).u + (row a j).v) * eta a) ≠ 0 := by
  have hI := ((isLen_len h0 h).adm hj hjN).inv j le_rfl
  obtain ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ := phase_int a j
  have hc := hI.c_pos
  have hcA := hI.c_le
  have hA : (row a j).A < 1 := by
    have h1 := hI.det
    have h2 : (1:ℝ) ≤ (row a j).u := by exact_mod_cast u_pos a j hj
    have h3 : (1:ℝ) ≤ (row a j).v := by exact_mod_cast hI.v_pos
    nlinarith
  have hσ : |(row a j).σ| = 1 := by rcases sg_cases a j with h | h <;> rw [h] <;> simp
  have s1 : |(row a j).σ * (row a j).A| < 1 := by
    rw [abs_mul, hσ, one_mul, abs_of_pos (hc.trans_le hcA)]; exact hA
  have s2 : |(row a j).σ * (2 * (row a j).c - (row a j).A)| < 1 := by
    rw [abs_mul, hσ, one_mul]; exact abs_lt.2 ⟨by linarith, by linarith⟩
  -- the four angles φ_u ± uπa, φ_u ± (u+2v)πa are odd multiples of π up to less than π
  have key : ∀ (w : ℂ) (r s : ℝ) (n : ℤ), |s| < 1 → w = x + (r:ℂ) * Complex.I → r = π * (2 * n + 1 + s) → phiH w ≠ 0 :=
    fun w r s n hs hw hr => by rw [hw, hr]; exact phiH_odd x n hs
  have e1 : phiH (x + phU a j * Complex.I + (row a j).u * eta a) ≠ 0 :=
    key _ (phU a j + (row a j).u * (π * a)) (-((row a j).σ * (row a j).A)) 0 (by rwa [abs_neg])
      (by unfold eta; push_cast; ring) (by unfold phU tU; push_cast; ring)
  have e2 : phiH (x + phU a j * Complex.I - (row a j).u * eta a) ≠ 0 :=
    key _ (phU a j - (row a j).u * (π * a)) ((row a j).σ * (row a j).A) (-m) s1
      (by unfold eta; push_cast; ring) (by unfold phU tU; push_cast; rw [← hm]; ring)
  have e3 : phiH (x + phU a j * Complex.I + ((row a j).u + 2 * (row a j).v) * eta a) ≠ 0 :=
    key _ (phU a j + ((row a j).u + 2 * (row a j).v) * (π * a)) ((row a j).σ * (2 * (row a j).c - (row a j).A)) k s2
      (by unfold eta; push_cast; ring) (by unfold phU tU; rw [← hk]; ring)
  have e4 : phiH (x + phU a j * Complex.I - ((row a j).u + 2 * (row a j).v) * eta a) ≠ 0 :=
    key _ (phU a j - ((row a j).u + 2 * (row a j).v) * (π * a)) (-((row a j).σ * (2 * (row a j).c - (row a j).A))) (-m - k)
      (by rwa [abs_neg]) (by unfold eta; push_cast; ring) (by unfold phU tU; push_cast; rw [← hm, ← hk]; ring)
  refine ⟨gI_ne.2 ⟨e1, e2⟩, gI_ne.2 ⟨by push_cast; exact e3, by push_cast; exact e4⟩, gI_ne.2 ⟨?_, ?_⟩, gI_ne.2 ⟨?_, ?_⟩⟩
  · convert e3 using 2; ring
  · convert e1 using 2; ring
  · convert e2 using 2; ring
  · convert e4 using 2; ring

/-! ### Convergence in the angle -/

variable {ι : Type*} {l : Filter ι} {α : ℝ} {a : ι → ℝ}

theorem continuous_eta : Continuous eta := by unfold eta; fun_prop

theorem continuous_gI (d : ℕ) : Continuous fun p : ℝ × ℂ => gI p.1 d p.2 := by
  have h1 := differentiable_phiH.continuous
  have h2 := continuous_eta
  unfold gI
  fun_prop

theorem isOpen_gI (α : ℝ) (d : ℕ) : IsOpen {y | gI α d y ≠ 0} := by
  have h : Continuous (gI α d) := by
    have h1 := differentiable_phiH.continuous
    unfold gI
    fun_prop
  exact isOpen_ne_fun h continuous_const

theorem gI_near (ha : Tendsto a l (𝓝 α)) {y : ι → ℂ} {y₀ : ℂ} (hy : Tendsto y l (𝓝 y₀)) {d : ℕ} (h : gI α d y₀ ≠ 0) :
    ∀ᶠ n in l, gI (a n) d (y n) ≠ 0 :=
  (((continuous_gI d).tendsto (α, y₀)).comp (ha.prodMk_nhds hy)).eventually_ne h

theorem tendsto_fI (ha : Tendsto a l (𝓝 α)) {y : ℂ} (h : gI α 1 y ≠ 0) :
    Tendsto (fun n => fI (a n) y) l (𝓝 (fI α y)) := by
  obtain ⟨h1, h2⟩ := gI_ne.1 h
  rw [Nat.cast_one, one_mul] at h1 h2
  have te : Tendsto (fun n => eta (a n)) l (𝓝 (eta α)) := (continuous_eta.tendsto _).comp ha
  have k1 := (diff_logDeriv h1).continuousAt.tendsto.comp (te.const_add y)
  have k2 := (diff_logDeriv h2).continuousAt.tendsto.comp (te.const_sub y)
  exact ((Complex.continuous_sinh.tendsto _).comp te).mul (k1.sub k2)

/-- Convergence of the data of one row of the table when a_n → α and α is irrational: for large n the row is ordinary with the
lengths and the sign of α, and the phase φ_u and the function l_j converge. -/
theorem row_limit [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (ha0 : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) {j : ℕ} (hj : 1 ≤ j) (b z x : ℝ) :
    (∀ᶠ n in l, (j:ℕ∞) < len (a n) ∧ Agree (a n) α j) ∧ Tendsto (fun n => phU (a n) j) l (𝓝 (phU α j)) ∧
      Tendsto (fun n => lE (a n) b z j x) l (𝓝 (lE α b z j x)) := by
  have hL := (inf_of_irrational h0 h hi).isInf
  have lim := irrational_limit h0 h hi ha0 ha2 ha (tendsto_const_nhds (x := b)) (tendsto_const_nhds (x := z))
  refine ⟨lim.1 j, ?_, ?_⟩
  · have h1 : Tendsto (fun n => π * (1 - (row α j).σ * (row (a n) j).A) - (row α j).u * (π * a n)) l (𝓝 (phU α j)) :=
      (((((hL.row_stable h ha ha2 j).2.1).const_mul _).const_sub 1).const_mul π).sub ((ha.const_mul π).const_mul _)
    refine h1.congr' ?_
    filter_upwards [lim.1 j] with n h2
    unfold phU tU
    rw [h2.2.u, h2.2.σ]
  · have h1 : Tendsto (fun n => lP0 α z j + (dev (a n) b z j).fn x) l (𝓝 (lE α b z j x)) :=
      (((ev x).continuous.tendsto _).comp (lim.2.1 j hj).1).const_add _
    refine h1.congr' ?_
    filter_upwards [lim.1 j] with n h2
    rw [lE_apply, h2.2.lP0_eq (hL j hj)]

/-- If a function W_R(a, y) converges to Y(a, y), locally uniformly in the angle a and in y, then Y(a_n, ·) → Y(α, ·) locally
uniformly for a_n → α.  For (6.7) W_R is the quotient for R sites at fixed d, b, z, and S is an open set of pairs (a, y) with
g_d(y) ≠ 0; so the field `ImpurityR.conv` is the local uniformity of (6.7) in the anisotropy and in y. -/
theorem conv_in_angle {E κ : Type*} [PseudoMetricSpace E] {m : Filter κ} [m.NeBot] {S : Set (ℝ × E)} (hS : IsOpen S)
    {W : κ → ℝ × E → ℂ} {Y : ℝ × E → ℂ} (hW : ∀ᶠ R in m, ContinuousOn (W R) S) (h : TendstoLocallyUniformlyOn W Y m S)
    (ha : Tendsto a l (𝓝 α)) :
    TendstoLocallyUniformlyOn (fun n y => Y (a n, y)) (fun y => Y (α, y)) l {y | (α, y) ∈ S} := by
  have hc : ContinuousOn Y S := h.continuousOn hW.frequently
  refine Metric.tendstoLocallyUniformlyOn_iff.2 fun ε hε y₀ hy₀ => ?_
  have h1 : ∀ᶠ p in 𝓝 (α, y₀), dist (Y p) (Y (α, y₀)) < ε / 2 :=
    Metric.continuousAt_iff'.1 (hc.continuousAt (hS.mem_nhds hy₀)) _ (half_pos hε)
  rw [nhds_prod_eq] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h1
  refine ⟨{y | B y}, mem_nhdsWithin_of_mem_nhds hB, ?_⟩
  filter_upwards [ha.eventually hA] with n hn y hy
  have k1 := hAB hA.self_of_nhds hy
  have k2 := hAB hn hy
  rw [dist_comm] at k2
  exact (dist_triangle _ (Y (α, y₀)) _).trans_lt (by linarith)

/-! ### The identities at one angle and their limits -/

/-- (6.7) at b = 0, (6.9) and (6.10) at the angle a, for functions Z_d(y, b) at a fixed field z. -/
structure Ident (a z : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) : Prop where
  /-- (6.7) at b = 0: Z_d = Tr e^{zD_d} = χ_d(z) -/
  zero : ∀ {d : ℕ} {y : ℂ}, 1 ≤ d → gI a d y ≠ 0 → Z d 0 y = chi z d
  /-- (6.9), where its six functions are defined -/
  plucker : ∀ {d : ℕ} (b : ℝ) {δ : ℂ}, 2 ≤ d → Dfd a (-1) 1 δ → Dfd a 0 d δ → Dfd a (-1) d δ → Dfd a 0 1 δ →
    Dfd a 1 d δ → Dfd a (-1) 0 δ →
    FF a Z (-1) 1 b δ * FF a Z 0 d b δ = FF a Z (-1) d b δ * FF a Z 0 1 b δ + FF a Z 1 d b δ * FF a Z (-1) 0 b δ
  /-- (6.10) -/
  one : ∀ (b : ℝ) {y : ℂ}, gI a 1 y ≠ 0 → Z 1 b y = Complex.exp (b * fI a y)

/-- The first identity of (6.11) for row j at the angle a, multiplied out: ξ = x + iφ_u, D = u + v.  Its four functions are
defined at these arguments (`row_defined`). -/
def RowId (a z : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (j : ℕ) (b x : ℝ) : Prop :=
  (Real.exp (lE a b z j x) : ℂ) *
      (Z (row a j).v b (x + phU a j * Complex.I + ((row a j).u + (row a j).v) * eta a) *
        Z (row a j).v b (x + phU a j * Complex.I - ((row a j).u + (row a j).v) * eta a)) =
    Z (row a j).u b (x + phU a j * Complex.I) * Z ((row a j).u + 2 * (row a j).v) b (x + phU a j * Complex.I)

variable {z : ℝ} {Zn : ι → ℕ → ℝ → ℂ → ℂ} {Z : ℕ → ℝ → ℂ → ℂ}

/-- Z^{(n)}_d(y_n, b) → Z_d(y, b) for all y_n → y with g_d(y) ≠ 0, d ≥ 1 and real b. -/
def Moving (l : Filter ι) (α : ℝ) (Zn : ι → ℕ → ℝ → ℂ → ℂ) (Z : ℕ → ℝ → ℂ → ℂ) : Prop :=
  ∀ ⦃d : ℕ⦄ (b : ℝ) ⦃y : ι → ℂ⦄ ⦃y₀ : ℂ⦄, 1 ≤ d → gI α d y₀ ≠ 0 → Tendsto y l (𝓝 y₀) →
    Tendsto (fun n => Zn n d b (y n)) l (𝓝 (Z d b y₀))

/-- Locally uniform convergence on {g_d ≠ 0} to a continuous function allows moving arguments. -/
theorem moving_of_conv (hc : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → ContinuousOn (Z d b) {y | gI α d y ≠ 0})
    (h : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → TendstoLocallyUniformlyOn (fun n => Zn n d b) (Z d b) l {y | gI α d y ≠ 0}) :
    Moving l α Zn Z := fun d b _ y₀ hd h0 hy =>
  (h b hd).tendsto_comp (hc b hd y₀ h0) h0
    (tendsto_nhdsWithin_iff.2 ⟨hy, hy.eventually ((isOpen_gI α d).mem_nhds h0)⟩)

theorem Moving.FF_lim (hm : Moving l α Zn Z) (ha : Tendsto a l (𝓝 α)) {i j : ℤ} (hij : i < j) (b : ℝ) {δ : ℂ}
    (h : Dfd α i j δ) : (∀ᶠ n in l, Dfd (a n) i j δ) ∧
      Tendsto (fun n => FF (a n) (Zn n) i j b δ) l (𝓝 (FF α Z i j b δ)) := by
  have te : Tendsto (fun n => δ + (i + j) * eta (a n)) l (𝓝 (δ + (i + j) * eta α)) :=
    (((continuous_eta.tendsto _).comp ha).const_mul _).const_add _
  refine ⟨gI_near ha te h, ?_⟩
  simp only [FF_of_lt hij]
  exact hm b (by omega) h te

/-- (6.7) at b = 0, (6.9) and (6.10) pass to the limit a_n → α. -/
theorem Ident.limit [l.NeBot] (ha : Tendsto a l (𝓝 α)) (hm : Moving l α Zn Z) (H : ∀ᶠ n in l, Ident (a n) z (Zn n)) :
    Ident α z Z where
  zero {d y} hd hy := by
    refine tendsto_nhds_unique (hm 0 hd hy tendsto_const_nhds) (tendsto_const_nhds.congr' ?_)
    filter_upwards [H, gI_near ha tendsto_const_nhds hy] with n h1 h2
    exact (h1.zero hd h2).symm
  plucker {d} b {δ} hd h1 h2 h3 h4 h5 h6 := by
    have k1 := hm.FF_lim ha (by norm_num) b h1
    have k2 := hm.FF_lim ha (by omega) b h2
    have k3 := hm.FF_lim ha (by omega) b h3
    have k4 := hm.FF_lim ha (by norm_num) b h4
    have k5 := hm.FF_lim ha (by omega) b h5
    have k6 := hm.FF_lim ha (by norm_num) b h6
    refine tendsto_nhds_unique (k1.2.mul k2.2) (((k3.2.mul k4.2).add (k5.2.mul k6.2)).congr' ?_)
    filter_upwards [H, k1.1, k2.1, k3.1, k4.1, k5.1, k6.1] with n g g1 g2 g3 g4 g5 g6
    exact (g.plucker b hd g1 g2 g3 g4 g5 g6).symm
  one b {y} hy := by
    refine tendsto_nhds_unique (hm b le_rfl hy tendsto_const_nhds) ?_
    refine ((Complex.continuous_exp.tendsto _).comp ((tendsto_fI ha hy).const_mul (b:ℂ))).congr' ?_
    filter_upwards [H, gI_near ha tendsto_const_nhds hy] with n h1 h2
    exact (h1.one b h2).symm

/-- The first identity of (6.11) in a fixed row passes to the limit a_n → α. -/
theorem Moving.ratio [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (ha0 : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α)) (hm : Moving l α Zn Z) {j : ℕ} (hj : 1 ≤ j) (b x : ℝ)
    (hr : ∀ᶠ n in l, (j:ℕ∞) < len (a n) → RowId (a n) z (Zn n) j b x) : RowId α z Z j b x := by
  obtain ⟨c1, c2, c3⟩ := row_limit h0 h hi ha0 ha2 ha hj b z x
  obtain ⟨r1, r2, r3, r4⟩ := row_defined h0 h hj (by rw [(len_eq_top_iff h0 h).2 hi]; exact le_top) x
  have t0 : Tendsto (fun n => (x + phU (a n) j * Complex.I : ℂ)) l (𝓝 (x + phU α j * Complex.I)) :=
    (((Complex.continuous_ofReal.tendsto _).comp c2).mul_const _).const_add _
  have te : Tendsto (fun n => eta (a n)) l (𝓝 (eta α)) := (continuous_eta.tendsto _).comp ha
  have t1 := t0.add (te.const_mul ((row α j).u + (row α j).v : ℂ))
  have t2 := t0.sub (te.const_mul ((row α j).u + (row α j).v : ℂ))
  have hv := v_pos α j
  have hu := u_pos α j hj
  have L := ((Complex.continuous_ofReal.tendsto _).comp ((Real.continuous_exp.tendsto _).comp c3)).mul
    ((hm b hv r3 t1).mul (hm b hv r4 t2))
  have R := (hm b hu r1 t0).mul (hm b (by omega) r2 t0)
  refine tendsto_nhds_unique L (R.congr' ?_)
  filter_upwards [c1, hr] with n h1 h2
  have h3 := h2 h1.1
  unfold RowId at h3
  rw [h1.2.u, h1.2.v] at h3
  exact h3.symm

/-- **The first identity of (6.11) at an irrational angle** (13c_distinct.tex:124-125).  Let 0 < α < 1/2 be irrational and
a_n → α, for instance rational.  If the identity holds at a_n in the ordinary rows j < J_*(a_n), and if the functions at a_n
converge locally uniformly on {y | g_d(y) ≠ 0}, for every d ≥ 1 and real b, to functions that are continuous there, then the
limits satisfy the identity at α in every row. -/
theorem ratio_of_limit [l.NeBot] [l.IsCountablyGenerated] (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) (ha0 : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 1/2) (ha : Tendsto a l (𝓝 α))
    (hc : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → ContinuousOn (Z d b) {y | gI α d y ≠ 0})
    (hZ : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → TendstoLocallyUniformlyOn (fun n => Zn n d b) (Z d b) l {y | gI α d y ≠ 0})
    (hr : ∀ (n : ι) (j : ℕ) (b x : ℝ), 1 ≤ j → (j:ℕ∞) < len (a n) → RowId (a n) z (Zn n) j b x) (j : ℕ) (b x : ℝ)
    (hj : 1 ≤ j) : RowId α z Z j b x :=
  (moving_of_conv hc hZ).ratio h0 h hi ha0 ha2 ha hj b x (Eventually.of_forall fun n => hr n j b x hj)

/-! ### Holomorphic functions of two variables -/

/-- The difference quotients of a function that is holomorphic and bounded by M on the disc of radius ρ about c converge to the
derivative at c with a rate that depends only on M and ρ. -/
theorem slope_rate {f : ℂ → ℂ} {c : ℂ} {ρ M : ℝ} (hf : DifferentiableOn ℂ f (ball c ρ)) (hM : ∀ w ∈ ball c ρ, ‖f w‖ ≤ M)
    {w : ℂ} (hw : w ∈ ball c ρ) : dist (dslope f c w) (deriv f c) ≤ 4 * M / ρ / ρ * dist w c := by
  have hρ : 0 < ρ := nonempty_ball.1 ⟨w, hw⟩
  have hc : c ∈ ball c ρ := mem_ball_self hρ
  have two : ∀ {x y : ℂ} {B : ℝ}, ‖x‖ ≤ B → ‖y‖ ≤ B → dist x y ≤ 2 * B := fun {x y B} hx hy => by
    rw [dist_eq_norm]; linarith [norm_sub_le x y]
  have h1 : MapsTo f (ball c ρ) (closedBall (f c) (2 * M)) := fun x hx => two (hM x hx) (hM c hc)
  have h2 : ∀ x ∈ ball c ρ, ‖dslope f c x‖ ≤ 2 * M / ρ := fun x hx => Complex.norm_dslope_le_div_of_mapsTo_ball hf h1 hx
  have h3 : MapsTo (dslope f c) (ball c ρ) (closedBall (dslope f c c) (4 * M / ρ)) := fun x hx => by
    have h := two (h2 x hx) (h2 c hc)
    rwa [show 2 * (2 * M / ρ) = 4 * M / ρ by ring] at h
  have h4 := Complex.dist_le_div_mul_dist_of_mapsTo_ball
    ((Complex.differentiableOn_dslope (ball_mem_nhds c hρ)).2 hf) h3 hw
  rwa [dslope_same] at h4

/-- If F(y, w) is continuous and holomorphic in each variable near (y₀, w₀), then ∂_w F is continuous in (y, w) at (y₀, w₀), and
∂_w F(y, w₀) is holomorphic in y at y₀. -/
theorem partial_aux {F : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ}
    (hF : ∀ᶠ p in 𝓝 p₀, ContinuousAt F p ∧ DifferentiableAt ℂ (fun y => F (y, p.2)) p.1 ∧
      DifferentiableAt ℂ (fun w => F (p.1, w)) p.2) :
    ContinuousAt (fun p : ℂ × ℂ => deriv (fun w => F (p.1, w)) p.2) p₀ ∧
      DifferentiableAt ℂ (fun y => deriv (fun w => F (y, w)) p₀.2) p₀.1 := by
  obtain ⟨M, hM⟩ : ∃ M, M = ‖F p₀‖ + 1 := ⟨_, rfl⟩
  have b1 : ∀ᶠ p in 𝓝 p₀, ‖F p‖ ≤ M := by
    have h1 : ∀ᶠ p in 𝓝 p₀, ‖F p‖ < M :=
      hF.self_of_nhds.1.norm.eventually_lt continuousAt_const (by rw [hM]; exact lt_add_one _)
    exact h1.mono fun _ h => h.le
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hF.and b1)
  obtain ⟨R, hR, h2R⟩ : ∃ R : ℝ, 0 < R ∧ r = R + R := ⟨r / 2, by positivity, by ring⟩
  -- the points used below
  have inb : ∀ {p : ℂ × ℂ}, p ∈ ball p₀ R → ∀ w ∈ ball p.2 R, (p.1, w) ∈ ball p₀ r := fun {p} hp w hw => by
    rw [mem_ball, Prod.dist_eq] at hp ⊢
    rw [mem_ball] at hw
    have k1 := (max_lt_iff.1 hp).1
    have k2 := (max_lt_iff.1 hp).2
    refine max_lt (by change dist p.1 p₀.1 < r; linarith) ?_
    exact (dist_triangle w p.2 p₀.2).trans_lt (by linarith)
  have in0 : ∀ {p : ℂ × ℂ}, p ∈ ball p₀ R → p ∈ ball p₀ r := fun {p} hp => ball_subset_ball (by linarith) hp
  have hy : ∀ y ∈ ball p₀.1 R, (y, p₀.2) ∈ ball p₀ R := fun y hy => by
    rw [mem_ball, Prod.dist_eq]
    exact max_lt hy (by rw [dist_self]; exact hR)
  -- the steps of the difference quotients
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℂ, s = fun n : ℕ => ((R / ((n:ℝ) + 2) : ℝ) : ℂ) := ⟨_, rfl⟩
  have sn : ∀ n : ℕ, ‖s n‖ = R / ((n:ℝ) + 2) := fun n => by
    rw [hs, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have s0 : ∀ n, s n ≠ 0 := fun n => norm_ne_zero_iff.1 (by rw [sn]; positivity)
  have sR : ∀ n, ‖s n‖ < R := fun n => by
    rw [sn, div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have sl : Tendsto (fun n => 4 * M / R / R * ‖s n‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => R / ((n:ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have h2 := h1.const_mul (4 * M / R / R)
    rw [mul_zero] at h2
    simpa only [sn] using h2
  have wb : ∀ (w : ℂ) n, w + s n ∈ ball w R := fun w n => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact sR n
  -- the difference quotients converge uniformly
  have un : TendstoUniformlyOn (fun n (p : ℂ × ℂ) => (F (p.1, p.2 + s n) - F p) / s n)
      (fun p => deriv (fun w => F (p.1, w)) p.2) atTop (ball p₀ R) := by
    refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
    filter_upwards [sl.eventually (gt_mem_nhds hε)] with n hn p hp
    have h1 := slope_rate (f := fun w => F (p.1, w)) (c := p.2) (ρ := R) (M := M)
      (fun w hw => (hb _ (inb hp w hw)).1.2.2.differentiableWithinAt) (fun w hw => (hb _ (inb hp w hw)).2) (wb p.2 n)
    rw [dslope_of_ne _ (by simpa using s0 n), slope_def_field, dist_eq_norm (p.2 + s n), add_sub_cancel_left] at h1
    rw [dist_comm]
    exact h1.trans_lt hn
  constructor
  · refine (un.continuousOn (Frequently.of_forall fun n => ?_)).continuousAt (ball_mem_nhds _ hR)
    intro p hp
    have k1 : ContinuousAt F (p.1, p.2 + s n) := (hb _ (inb hp _ (wb p.2 n))).1.1
    have k2 : ContinuousAt F p := (hb _ (in0 hp)).1.1
    have k3 : ContinuousAt (fun p : ℂ × ℂ => F (p.1, p.2 + s n)) p :=
      ContinuousAt.comp (f := fun p : ℂ × ℂ => (p.1, p.2 + s n)) (g := F) k1 (by fun_prop)
    exact ((k3.sub k2).div_const _).continuousWithinAt
  · have sl' : TendstoUniformlyOn (fun n (y : ℂ) => (F (y, p₀.2 + s n) - F (y, p₀.2)) / s n)
        (fun y => deriv (fun w => F (y, w)) p₀.2) atTop (ball p₀.1 R) := by
      refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 un ε hε] with n hn y h
      exact hn (y, p₀.2) (hy y h)
    refine (sl'.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun n y h => ?_)
      isOpen_ball).differentiableAt (ball_mem_nhds _ hR)
    exact (((hb _ (inb (hy y h) _ (wb p₀.2 n))).1.2.1.sub (hb _ (in0 (hy y h))).1.2.1).div_const _).differentiableWithinAt

/-- A function of two variables that is continuous and holomorphic in each variable near a point is complex differentiable
there. -/
theorem differentiable_of_partial {F : ℂ × ℂ → ℂ} {p₀ : ℂ × ℂ}
    (hF : ∀ᶠ p in 𝓝 p₀, ContinuousAt F p ∧ DifferentiableAt ℂ (fun y => F (y, p.2)) p.1 ∧
      DifferentiableAt ℂ (fun w => F (p.1, w)) p.2) : DifferentiableAt ℂ F p₀ := by
  have sw : Tendsto (Prod.swap : ℂ × ℂ → ℂ × ℂ) (𝓝 p₀.swap) (𝓝 p₀) := by
    have h := (continuous_swap (X := ℂ) (Y := ℂ)).tendsto p₀.swap
    rwa [Prod.swap_swap] at h
  have c2 := (partial_aux hF).1
  have c1 : ContinuousAt (fun p : ℂ × ℂ => deriv (fun y => F (y, p.2)) p.1) p₀ := by
    have h1 := (partial_aux (F := fun p => F p.swap) (p₀ := p₀.swap) ((sw.eventually hF).mono fun p hp =>
      ⟨ContinuousAt.comp (f := Prod.swap) (g := F) hp.1 continuous_swap.continuousAt, hp.2.2, hp.2.1⟩)).1
    have h2 : ContinuousAt (fun p : ℂ × ℂ => (fun p : ℂ × ℂ => deriv (fun y => F (y, p.1)) p.2) p.swap) p₀ :=
      ContinuousAt.comp (f := Prod.swap) (g := fun p : ℂ × ℂ => deriv (fun y => F (y, p.1)) p.2) h1
        continuous_swap.continuousAt
    exact h2
  let T : ℂ →L[ℂ] (ℂ →L[ℂ] ℂ) := ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  have h := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℂ) (u := p₀) (f := fun y w => F (y, w))
    (f₁ := fun y w => T (deriv (fun y => F (y, w)) y)) (f₂ := fun y w => T (deriv (fun w => F (y, w)) w))
    (hF.mono fun p hp => hp.2.1.hasDerivAt.hasFDerivAt) (hF.mono fun p hp => hp.2.2.hasDerivAt.hasFDerivAt)
    (T.continuous.continuousAt.comp c1) (T.continuous.continuousAt.comp c2)
  exact h.hasFDerivAt.differentiableAt

/-- A locally uniform limit of holomorphic functions on an open subset of ℂ² is holomorphic. -/
theorem holo_of_tendsto [l.NeBot] {U : Set (ℂ × ℂ)} (hU : IsOpen U) {G : ι → ℂ × ℂ → ℂ} {F : ℂ × ℂ → ℂ}
    (hG : ∀ᶠ n in l, DifferentiableOn ℂ (G n) U) (h : TendstoLocallyUniformlyOn G F l U) : DifferentiableOn ℂ F U := by
  have hc : ContinuousOn F U := h.continuousOn (hG.frequently.mono fun n hn => hn.continuousOn)
  have key : ∀ {g : ℂ → ℂ × ℂ}, Differentiable ℂ g → DifferentiableOn ℂ (fun x => F (g x)) (g ⁻¹' U) := fun {g} hg =>
    (h.comp g (mapsTo_preimage g U) hg.continuous.continuousOn).differentiableOn
      (hG.mono fun n hn => hn.comp hg.differentiableOn (mapsTo_preimage g U)) (hU.preimage hg.continuous)
  refine fun p hp => (differentiable_of_partial ?_).differentiableWithinAt
  filter_upwards [hU.mem_nhds hp] with q hq
  have g1 : Differentiable ℂ fun y : ℂ => (y, q.2) := by fun_prop
  have g2 : Differentiable ℂ fun w : ℂ => (q.1, w) := by fun_prop
  exact ⟨hc.continuousAt (hU.mem_nhds hq), (key g1).differentiableAt ((hU.preimage g1.continuous).mem_nhds hq),
    (key g2).differentiableAt ((hU.preimage g2.continuous).mem_nhds hq)⟩

/-- Let the functions W_R(a, p) be continuous on an open set S ⊂ ℝ × ℂ² and holomorphic in p ∈ ℂ², and let them converge to Y
locally uniformly on S.  Then near every p₀ with (α, p₀) ∈ S the limits Y(a, ·) are holomorphic for a near α, and they converge
uniformly to Y(α, ·) as a → α. -/
theorem holo_in_angle {κ : Type*} {m : Filter κ} [m.NeBot] {S : Set (ℝ × ℂ × ℂ)} (hS : IsOpen S) {W : κ → ℝ × ℂ × ℂ → ℂ}
    {Y : ℝ × ℂ × ℂ → ℂ} (hW : ∀ᶠ R in m, ContinuousOn (W R) S)
    (hW' : ∀ᶠ R in m, ∀ a p, (a, p) ∈ S → DifferentiableAt ℂ (fun p => W R (a, p)) p) (h : TendstoLocallyUniformlyOn W Y m S)
    {p₀ : ℂ × ℂ} (hp : (α, p₀) ∈ S) : ∃ U ∈ 𝓝 p₀, (∀ᶠ a in 𝓝 α, DifferentiableOn ℂ (fun p => Y (a, p)) U) ∧
      TendstoUniformlyOn (fun a p => Y (a, p)) (fun p => Y (α, p)) (𝓝 α) U := by
  have h1 : ∀ᶠ p in 𝓝 (α, p₀), p ∈ S := hS.mem_nhds hp
  rw [nhds_prod_eq] at h1
  obtain ⟨A, hA, B, hB, hAB⟩ := eventually_prod_iff.1 h1
  obtain ⟨r, hr, hrB⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hB
  refine ⟨closedBall p₀ r, closedBall_mem_nhds _ hr, ?_, ?_⟩
  · filter_upwards [hA] with a ha
    have c : Continuous fun p : ℂ × ℂ => (a, p) := by fun_prop
    exact (holo_of_tendsto (hS.preimage c) (hW'.mono fun R hR p hp => (hR a p hp).differentiableWithinAt)
      (h.comp _ (mapsTo_preimage _ S) c.continuousOn)).mono fun p hp => hAB ha (hrB hp)
  · exact (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall _ _)).1
      ((conv_in_angle hS hW h tendsto_id).mono fun p hp => hAB hA.self_of_nhds (hrB hp))

/-- If W_b(y) is, for real b near b₀ and y near y₀, the restriction of a holomorphic function of (y, b), then W is holomorphic
in y, differentiable in b, and ∂_b W is holomorphic in y. -/
theorem deriv_of_holo {F : ℂ × ℂ → ℂ} {W : ℝ → ℂ → ℂ} {b₀ : ℝ} {y₀ : ℂ}
    (hF : ∀ᶠ p in 𝓝 (y₀, (b₀ : ℂ)), DifferentiableAt ℂ F p)
    (h : ∀ᶠ p : ℂ × ℝ in 𝓝 (y₀, b₀), W p.2 p.1 = F (p.1, (p.2 : ℂ))) : DifferentiableAt ℂ (W b₀) y₀ ∧
      DifferentiableAt ℝ (fun b => W b y₀) b₀ ∧ DifferentiableAt ℂ (fun y => deriv (fun b => W b y) b₀) y₀ := by
  have sep : ∀ p, DifferentiableAt ℂ F p → ContinuousAt F p ∧ DifferentiableAt ℂ (fun y => F (y, p.2)) p.1 ∧
      DifferentiableAt ℂ (fun w => F (p.1, w)) p.2 := fun p hp =>
    ⟨hp.continuousAt, DifferentiableAt.comp (f := fun y => (y, p.2)) (g := F) p.1 hp (by fun_prop),
      DifferentiableAt.comp (f := fun w => (p.1, w)) (g := F) p.2 hp (by fun_prop)⟩
  have c : Continuous fun y : ℂ => (y, (b₀ : ℂ)) := by fun_prop
  have c' : Continuous fun y : ℂ => (y, b₀) := by fun_prop
  have h1 : ∀ᶠ y in 𝓝 y₀, HasDerivAt (fun b : ℝ => W b y) (deriv (fun w => F (y, w)) b₀) b₀ := by
    have a1 : ∀ᶠ y in 𝓝 y₀, DifferentiableAt ℂ F (y, (b₀ : ℂ)) := c.continuousAt.eventually hF
    have a2 : ∀ᶠ y in 𝓝 y₀, ∀ᶠ b in 𝓝 b₀, W b y = F (y, (b : ℂ)) := by
      rw [nhds_prod_eq] at h; exact h.curry
    filter_upwards [a1, a2] with y h2 h3
    exact (sep _ h2).2.2.hasDerivAt.comp_ofReal.congr_of_eventuallyEq h3
  refine ⟨?_, h1.self_of_nhds.differentiableAt, ?_⟩
  · have a3 : ∀ᶠ y in 𝓝 y₀, W b₀ y = F (y, (b₀ : ℂ)) := c'.continuousAt.eventually h
    exact (sep _ hF.self_of_nhds).2.1.congr_of_eventuallyEq a3
  · exact (partial_aux (hF.mono sep)).2.congr_of_eventuallyEq (h1.mono fun y h => h.deriv)

/-! ### Lemma 6.4 with (6.11) at angles a_n → α -/

/-- The input of Lemma 6.4 at an irrational angle α, with the first identity of (6.11) only at angles a_n → α, for instance at
rational ones.  `Z` are the functions Z_d(y, b, z) of (6.7) at α and `Zn n` those at a_n. -/
structure ImpurityR (α z : ℝ) (Z : ℕ → ℝ → ℂ → ℂ) (a : ℕ → ℝ) (Zn : ℕ → ℕ → ℝ → ℂ → ℂ) : Prop where
  /-- Lemma 6.3 at α: near every (y₀, b₀) with g_d(y₀) ≠ 0 and b₀ real, Z_d is the restriction to real b of a holomorphic
  function of (y, b) -/
  joint : ∀ {d : ℕ} (b₀ : ℝ) {y₀ : ℂ}, 1 ≤ d → gI α d y₀ ≠ 0 → ∃ F : ℂ × ℂ → ℂ,
    (∀ᶠ p in 𝓝 (y₀, (b₀ : ℂ)), DifferentiableAt ℂ F p) ∧ ∀ᶠ p : ℂ × ℝ in 𝓝 (y₀, b₀), Z d p.2 p.1 = F (p.1, (p.2 : ℂ))
  /-- (6.7) at b = 0, (6.9) and (6.10) at α -/
  ident : Ident α z Z
  /-- the angles a_n -/
  angle : ∀ n, 0 < a n ∧ a n ≤ 1/2
  angle_lim : Tendsto a atTop (𝓝 α)
  /-- Lemma 6.3: the limit (6.7) is locally uniform in y and in the anisotropy (`conv_in_angle`) -/
  conv : ∀ {d : ℕ} (b : ℝ), 1 ≤ d → TendstoLocallyUniformlyOn (fun n => Zn n d b) (Z d b) atTop {y | gI α d y ≠ 0}
  /-- (6.11), first identity, at a_n in the ordinary rows j < J_*(a_n) -/
  ratio : ∀ (n j : ℕ) (b x : ℝ), 1 ≤ j → (j:ℕ∞) < len (a n) → RowId (a n) z (Zn n) j b x

namespace ImpurityR
variable {a : ℕ → ℝ} {Zn : ℕ → ℕ → ℝ → ℂ → ℂ} (H : ImpurityR α z Z a Zn)
include H

/-- The limit α of the angles lies in (0, 1/2]. -/
theorem angle_mem (hi : Irrational α) : 0 < α ∧ α ≤ 1/2 := by
  have h1 : 0 ≤ α := ge_of_tendsto' H.angle_lim fun n => (H.angle n).1.le
  exact ⟨lt_of_le_of_ne h1 hi.ne_zero.symm, le_of_tendsto' H.angle_lim fun n => (H.angle n).2⟩

/-- Z_d is holomorphic in y, differentiable in real b, and ∂_b Z_d is holomorphic in y. -/
theorem regular {d : ℕ} (b : ℝ) {y : ℂ} (hd : 1 ≤ d) (hy : gI α d y ≠ 0) : DifferentiableAt ℂ (Z d b) y ∧
    DifferentiableAt ℝ (fun b => Z d b y) b ∧ DifferentiableAt ℂ (fun y => deriv (fun b => Z d b y) b) y := by
  obtain ⟨F, h1, h2⟩ := H.joint b hd hy
  exact deriv_of_holo (W := Z d) h1 h2

/-- The input `Impurity` of Lemma 6.4 holds at α, with the first identity of (6.11) in every row. -/
theorem impurity (hi : Irrational α) : Impurity α z Z where
  holo b _ hd hy := (H.regular b hd hy).1
  diff b _ hd hy := (H.regular b hd hy).2.1
  holo_deriv b _ hd hy := (H.regular b hd hy).2.2
  zero := H.ident.zero
  plucker := H.ident.plucker
  one := H.ident.one
  ratio j b x hj := ratio_of_limit (H.angle_mem hi).1 (H.angle_mem hi).2 hi (fun n => (H.angle n).1) (fun n => (H.angle n).2)
    H.angle_lim (fun _ b hd _ hy => (H.regular b hd hy).1.continuousAt.continuousWithinAt) (fun _ b hd => H.conv b hd)
    H.ratio j b x hj

variable {b : ℝ} {j k : ℕ} (hi : Irrational α) (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k)
include hi hj hk hjk

/-- **Lemma 6.4 (lem:different) for the infinite table at an irrational easy-plane angle**, with (6.11) at the angles a_n only:
on every open interval the total densities T_j, T_k of two distinct rows are linearly independent, for all real b and z. -/
theorem lemma_6_4 {u v : ℝ} (huv : u < v) {p q : ℝ} (hpq : ∀ x ∈ Ioo u v, p * TE α b z j x + q * TE α b z k x = 0) :
    p = 0 ∧ q = 0 :=
  lemma_6_4_easyPlane (H.angle_mem hi).1 (H.angle_mem hi).2 hi (H.impurity hi) hj hk hjk huv hpq

/-- The ratio T_j/T_k of two distinct rows takes each value finitely often on a compact interval. -/
theorem ratio_finite (c u v : ℝ) : {x ∈ Icc u v | TE α b z j x = c * TE α b z k x}.Finite :=
  ratio_finite_easyPlane (H.angle_mem hi).1 (H.angle_mem hi).2 hi (H.impurity hi) hj hk hjk c u v

end ImpurityR

/-! ### Lemma 6.4 with all identities at rational angles -/

/-- The input of Lemma 6.4 at an irrational angle α with all identities at rational angles only, and with Lemma 6.3 as the
convergence of holomorphic functions when a → α through rational numbers.  `Z a d b y` is Z_d(y, b, z) at the angle a for complex
b near the real axis; the values at other b are not used. -/
structure ImpurityQ (α z : ℝ) (Z : ℝ → ℕ → ℂ → ℂ → ℂ) : Prop where
  /-- Lemma 6.3, uniform in the anisotropy: near every (y₀, b₀) with g_d(y₀) ≠ 0 at α and b₀ real, the functions Z_d at rational
  angles a near α are holomorphic in (y, b) and converge uniformly to Z_d at α -/
  conv : ∀ {d : ℕ} (b₀ : ℝ) {y₀ : ℂ}, 1 ≤ d → gI α d y₀ ≠ 0 → ∃ U ∈ 𝓝 (y₀, (b₀ : ℂ)),
    (∀ᶠ a in 𝓝[{a | ¬ Irrational a}] α, DifferentiableOn ℂ (fun p : ℂ × ℂ => Z a d p.2 p.1) U) ∧
      TendstoUniformlyOn (fun a (p : ℂ × ℂ) => Z a d p.2 p.1) (fun p => Z α d p.2 p.1) (𝓝[{a | ¬ Irrational a}] α) U
  /-- (6.7) at b = 0, (6.9) and (6.10) at rational angles -/
  ident : ∀ a : ℝ, 0 < a → a < 1/2 → ¬ Irrational a → Ident a z fun d b y => Z a d b y
  /-- (6.11), first identity, at rational angles in the ordinary rows j < J_*(a) -/
  ratio : ∀ a : ℝ, 0 < a → a < 1/2 → ¬ Irrational a → ∀ (j : ℕ) (b x : ℝ), 1 ≤ j → (j:ℕ∞) < len a →
    RowId a z (fun d b y => Z a d b y) j b x

/-- (6.7) gives the field `ImpurityQ.conv` if the limit is locally uniform also in the anisotropy.  For fixed d and z let
`W R a b y` be the quotient in (6.7) for R sites at the angle a, and let S be an open set of triples (a, y, b), for instance those
with g_d(y) ≠ 0 at the angle a and b in a neighbourhood of the real axis.  If the quotients are continuous on S, holomorphic in
(y, b), and converge to Y locally uniformly on S as R → ∞, then Y satisfies the condition in `conv` at all points
(α, y₀, b₀) of S. -/
theorem conv_of_limit {κ : Type*} {m : Filter κ} [m.NeBot] {S : Set (ℝ × ℂ × ℂ)} (hS : IsOpen S) {W : κ → ℝ → ℂ → ℂ → ℂ}
    {Y : ℝ → ℂ → ℂ → ℂ} (hW : ∀ᶠ R in m, ContinuousOn (fun p : ℝ × ℂ × ℂ => W R p.1 p.2.2 p.2.1) S)
    (hW' : ∀ᶠ R in m, ∀ (a : ℝ) (p : ℂ × ℂ), (a, p) ∈ S → DifferentiableAt ℂ (fun p : ℂ × ℂ => W R a p.2 p.1) p)
    (h : TendstoLocallyUniformlyOn (fun R (p : ℝ × ℂ × ℂ) => W R p.1 p.2.2 p.2.1) (fun p => Y p.1 p.2.2 p.2.1) m S)
    {y₀ b₀ : ℂ} (hp : (α, y₀, b₀) ∈ S) : ∃ U ∈ 𝓝 (y₀, b₀),
      (∀ᶠ a in 𝓝[{a | ¬ Irrational a}] α, DifferentiableOn ℂ (fun p : ℂ × ℂ => Y a p.2 p.1) U) ∧
        TendstoUniformlyOn (fun a (p : ℂ × ℂ) => Y a p.2 p.1) (fun p => Y α p.2 p.1) (𝓝[{a | ¬ Irrational a}] α) U := by
  obtain ⟨U, hU, h1, h2⟩ := holo_in_angle hS hW hW' h hp
  exact ⟨U, hU, h1.filter_mono nhdsWithin_le_nhds, fun u hu => (h2 u hu).filter_mono nhdsWithin_le_nhds⟩

namespace ImpurityQ
variable {Z : ℝ → ℕ → ℂ → ℂ → ℂ} (H : ImpurityQ α z Z)
include H

/-- Every sequence of rational angles a_n → α gives the input `ImpurityR`. -/
theorem toR {a : ℕ → ℝ} (ha : ∀ n, 0 < a n ∧ a n < 1/2 ∧ ¬ Irrational (a n)) (hl : Tendsto a atTop (𝓝 α)) :
    ImpurityR α z (fun d b y => Z α d b y) a fun n d b y => Z (a n) d b y := by
  have ht : Tendsto a atTop (𝓝[{a | ¬ Irrational a}] α) :=
    tendsto_nhdsWithin_iff.2 ⟨hl, Eventually.of_forall fun n => (ha n).2.2⟩
  -- the limits are holomorphic in (y, b)
  have hol : ∀ {d : ℕ} (b₀ : ℝ) {y₀ : ℂ}, 1 ≤ d → gI α d y₀ ≠ 0 →
      ∀ᶠ p in 𝓝 (y₀, (b₀ : ℂ)), DifferentiableAt ℂ (fun p : ℂ × ℂ => Z α d p.2 p.1) p := fun {d} b₀ {y₀} hd hy => by
    obtain ⟨U, hU, h1, h2⟩ := H.conv b₀ hd hy
    have h4 : TendstoUniformlyOn (fun n (p : ℂ × ℂ) => Z (a n) d p.2 p.1) (fun p => Z α d p.2 p.1) atTop U :=
      fun u hu => ht.eventually (h2 u hu)
    have h3 := holo_of_tendsto isOpen_interior ((ht.eventually h1).mono fun n h => h.mono interior_subset)
      (h4.mono interior_subset).tendstoLocallyUniformlyOn
    filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hU)] with p hp
    exact h3.differentiableAt (isOpen_interior.mem_nhds hp)
  have cv : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → TendstoLocallyUniformlyOn (fun n (y : ℂ) => Z (a n) d b y) (fun y => Z α d b y) atTop
      {y | gI α d y ≠ 0} := fun d b hd u hu y hy => by
    obtain ⟨U, hU, -, h2⟩ := H.conv b hd hy
    have c : Continuous fun y : ℂ => (y, (b : ℂ)) := by fun_prop
    exact ⟨{y | (y, (b : ℂ)) ∈ U}, mem_nhdsWithin_of_mem_nhds (c.continuousAt.preimage_mem_nhds hU),
      (ht.eventually (h2 u hu)).mono fun n hn y hy => hn _ hy⟩
  have ct : ∀ ⦃d : ℕ⦄ (b : ℝ), 1 ≤ d → ContinuousOn (fun y : ℂ => Z α d b y) {y | gI α d y ≠ 0} := fun d b hd y hy => by
    have c : ContinuousAt (fun y : ℂ => (y, (b : ℂ))) y := by fun_prop
    exact (ContinuousAt.comp (f := fun y : ℂ => (y, (b : ℂ))) (g := fun p : ℂ × ℂ => Z α d p.2 p.1)
      (hol b hd hy).self_of_nhds.continuousAt c).continuousWithinAt
  exact {
    joint := fun {d} b₀ {_} hd hy => ⟨fun p => Z α d p.2 p.1, hol b₀ hd hy, Eventually.of_forall fun _ => rfl⟩
    ident := Ident.limit hl (moving_of_conv ct cv) (Eventually.of_forall fun n => H.ident _ (ha n).1 (ha n).2.1 (ha n).2.2)
    angle := fun n => ⟨(ha n).1, (ha n).2.1.le⟩
    angle_lim := hl
    conv := fun {_} b hd => cv b hd
    ratio := fun n j b x h1 h2 => H.ratio _ (ha n).1 (ha n).2.1 (ha n).2.2 j b x h1 h2 }

variable (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α)
include h0 h hi

/-- The input `Impurity` of Lemma 6.4 holds at α. -/
theorem impurity : Impurity α z fun d b y => Z α d b y := by
  obtain ⟨a, ha, hl⟩ := exists_rat_seq (lt_of_le_of_ne h fun e => hi ⟨1/2, by rw [e]; norm_num⟩)
  exact (H.toR (fun n => ⟨h0.trans (ha n).1, (ha n).2⟩) hl).impurity hi

/-- **Lemma 6.4 (lem:different) for the infinite table at an irrational easy-plane angle**, with (6.9)-(6.11) at rational angles
only: on every open interval the total densities T_j, T_k of two distinct rows are linearly independent, for all real b and z. -/
theorem lemma_6_4 {b : ℝ} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) {u v : ℝ} (huv : u < v) {p q : ℝ}
    (hpq : ∀ x ∈ Ioo u v, p * TE α b z j x + q * TE α b z k x = 0) : p = 0 ∧ q = 0 :=
  lemma_6_4_easyPlane h0 h hi (H.impurity h0 h hi) hj hk hjk huv hpq

/-- The ratio T_j/T_k of two distinct rows takes each value finitely often on a compact interval. -/
theorem ratio_finite {b : ℝ} {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) (hjk : j ≠ k) (c u v : ℝ) :
    {x ∈ Icc u v | TE α b z j x = c * TE α b z k x}.Finite :=
  ratio_finite_easyPlane h0 h hi (H.impurity h0 h hi) hj hk hjk c u v

end ImpurityQ

#print axioms row_defined
#print axioms conv_in_angle
#print axioms Ident.limit
#print axioms ratio_of_limit
#print axioms holo_of_tendsto
#print axioms holo_in_angle
#print axioms conv_of_limit
#print axioms deriv_of_holo
#print axioms ImpurityR.impurity
#print axioms ImpurityR.lemma_6_4
#print axioms ImpurityR.ratio_finite
#print axioms ImpurityQ.toR
#print axioms ImpurityQ.lemma_6_4
#print axioms ImpurityQ.ratio_finite
end XXZ.AnnalsGibbs.TBA.Imp
end
