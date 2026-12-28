import Bridge.StepsLocalAsym
import AnnalsGibbs.ClaudeTBAImpR

/-!
The free chain at complex parameters (03_gibbs.tex:83-89).  In a complex neighbourhood of each real point (b, z),
  Z_L^0 = Tr e^{K_0} = e^{Lp(b,z)}(A(b,z) + O(e^{-γL})),
and p and A are holomorphic in (b, z) jointly (`complex_asymptotics`).  At real points p is `Chain.press` and A is the
amplitude of `StepsLocalAsym`, so that A > 0 there.  The anisotropy Δ is a fixed real number.  The radius of the neighbourhood
and the constants depend on Δ, b and z.

Proof.  Let u_n(q) = Z_n^0(q)/Z_n^0(b,z) for q ∈ ℂ² near (b, z).  At real q the difference u_{n+2}u_n - u_{n+1}^2 is
exponentially small against its two terms, because the second difference of log Z_n^0 in n is exponentially small, uniformly for
real (b, z) in a bounded set (`second_diff`).  The complex line w ↦ Re q + 16w Im q passes through q at w = i/16, and its real
points are real pairs (b', z').  The interpolation lemma `half_estimate` of StringsIX on this line gives the estimate at q
(`det_small`).  Therefore u_n(q) ≠ 0 near (b, z) (`zero_free`), the ratios u_{n+1}/u_n converge geometrically to a function V, and
u_n/V^n converges geometrically to a function a.  The convergence is uniform, so that V and a are holomorphic.  The pressure is
p(b,z) + log V(q) and the amplitude is A(b,z) a(q).

The paper takes p = log Λ_z - z/2 and A from the spectral projection of the transfer operator 𝒯_z; this operator is not used here.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
open Matrix Finset
open Filter hiding join
open scoped Matrix.Norms.L2Operator Topology

namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Step61.Site.Fusion.Spin.Pass Product Gibbs Gibbs.Bond Gibbs.Bond.Energy Gibbs.Centered Gibbs.Centered.Cluster
open StringsIX.TraceLimit StringsIX.Resonance.Model Distinct.ColumnTrace.Charge.Grid.Impurity

/-! ### The partition function at complex (b, z) -/

/-- Z_L^0 = Tr e^{K_0}, K_0 = -b𝐇 + z(N - L/2), at the complex point q = (b, z). -/
def freeTrace (Δ : ℝ) (L : ℕ) (q : ℂ × ℂ) : ℂ := (NormedSpace.exp (q.1 • Energy.bonds Δ L + q.2 • centeredNumber L)).trace

theorem freeTrace_real (Δ b z : ℝ) (L : ℕ) : freeTrace Δ L ((b:ℂ), (z:ℂ)) = partition (freeExponent b z Δ L) := by
  rw [← Clu.partition_real (free_self b z Δ L), free_split]
  unfold freeTrace
  rw [Complex.coe_smul, Complex.coe_smul, add_comm]

theorem freeTrace_differentiable (Δ : ℝ) (L : ℕ) : Differentiable ℂ (freeTrace Δ L) := by
  let f := (Matrix.traceLinearMap (Bits L) ℂ ℂ).toContinuousLinearMap
  have h1 : Differentiable ℂ fun q : ℂ × ℂ => q.1 • Energy.bonds Δ L + q.2 • centeredNumber L := by fun_prop
  intro q
  exact f.differentiableAt.comp q ((NormedSpace.exp_analytic (𝕂 := ℂ) _).differentiableAt.comp q (h1 q))

/-- ‖N - L/2‖ ≤ L. -/
theorem number_norm (L : ℕ) : ‖centeredNumber L‖ ≤ L := by
  unfold centeredNumber
  rw [norm_neg]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => Sz_norm L i).trans ?_)
  rw [sum_const, card_range, nsmul_eq_mul, mul_one]

/-- Z_n^0(q)/Z_n^0(b,z). -/
def quot (Δ b z : ℝ) (n : ℕ) (q : ℂ × ℂ) : ℂ := freeTrace Δ n q / partition (freeExponent b z Δ n)

theorem quot_diff (Δ b z : ℝ) (n : ℕ) : Differentiable ℂ (quot Δ b z n) :=
  (freeTrace_differentiable Δ n).mul_const (partition (freeExponent b z Δ n) : ℂ)⁻¹

/-- The growth of Z_L^0(q)/Z_L^0(b,z) away from the real point (b, z). -/
theorem quot_norm (Δ b z : ℝ) (L : ℕ) (q : ℂ × ℂ) :
    ‖quot Δ b z L q‖ ≤ Real.exp ((pairBound 1 Δ + 1) * ‖q - ((b:ℂ), (z:ℂ))‖ * L) := by
  obtain ⟨M, hM⟩ : ∃ M, M = (q.1 - b) • Energy.bonds Δ L + (q.2 - z) • centeredNumber L := ⟨_, rfl⟩
  have h1 : q.1 • Energy.bonds Δ L + q.2 • centeredNumber L = freeExponent b z Δ L + M := by
    rw [hM, free_split, sub_smul, sub_smul, Complex.coe_smul, Complex.coe_smul]; abel
  have h2 : Commute (freeExponent b z Δ L) M := by
    have hc : Commute (centeredNumber L) (Energy.bonds Δ L) := by simpa using commutes 1 Δ L
    rw [free_split, hM]
    exact (((hc.smul_left z).smul_right _).add_right (((Commute.refl _).smul_left z).smul_right _)).add_left
      ((((Commute.refl _).smul_left b).smul_right _).add_right ((hc.symm.smul_left b).smul_right _))
  have h3 : quot Δ b z L q = (state (freeExponent b z Δ L) * NormedSpace.exp M).trace := by
    unfold quot freeTrace Gibbs.state Gibbs.normalized
    rw [h1, Matrix.exp_add_of_commute _ _ h2, Matrix.smul_mul, trace_smul, smul_eq_mul, div_eq_inv_mul]
    rfl
  have k1 : ‖q.1 - b‖ ≤ ‖q - ((b:ℂ), (z:ℂ))‖ := norm_fst_le (q - ((b:ℂ), (z:ℂ)))
  have k2 : ‖q.2 - z‖ ≤ ‖q - ((b:ℂ), (z:ℂ))‖ := norm_snd_le (q - ((b:ℂ), (z:ℂ)))
  have k3 := bonds_norm Δ L
  have k4 := number_norm L
  rw [h3]
  refine (norm_state_trace (free_self b z Δ L) _).trans ((exp_operator_bound M).trans (Real.exp_le_exp.2 ?_))
  rw [hM]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc _ ≤ ‖q - ((b:ℂ), (z:ℂ))‖ * (pairBound 1 Δ * L) + ‖q - ((b:ℂ), (z:ℂ))‖ * L := by gcongr
    _ = _ := by ring

theorem quot_real (Δ b z x y : ℝ) (n : ℕ) :
    quot Δ b z n ((x:ℂ), (y:ℂ)) = (Real.exp (freeLog x y Δ n - freeLog b z Δ n) : ℂ) := by
  unfold quot freeLog
  rw [freeTrace_real, Real.exp_sub, Real.exp_log (partition_pos (free_self x y Δ n)),
    Real.exp_log (partition_pos (free_self b z Δ n)), Complex.ofReal_div]

theorem quot_base (Δ b z : ℝ) (n : ℕ) : quot Δ b z n ((b:ℂ), (z:ℂ)) = 1 := by
  rw [quot_real, sub_self, Real.exp_zero, Complex.ofReal_one]

theorem quot_zero (Δ b z : ℝ) (q : ℂ × ℂ) : quot Δ b z 0 q = 1 := by
  have h1 : Energy.bonds Δ 0 = 0 := norm_le_zero_iff.1 (by simpa using bonds_norm Δ 0)
  have h2 : centeredNumber 0 = 0 := norm_le_zero_iff.1 (by simpa using number_norm 0)
  refine Eq.trans ?_ (quot_base Δ b z 0)
  simp only [quot, freeTrace, h1, h2, smul_zero]

/-! ### The second difference near a real point -/

/-- The complex line w ↦ Re q + 16w Im q.  Its real points are real pairs (b', z'), and w = i/16 gives q. -/
def line (q : ℂ × ℂ) (w : ℂ) : ℂ × ℂ := (q.1.re + 16*w*q.1.im, q.2.re + 16*w*q.2.im)

theorem line_point (q : ℂ × ℂ) : line q (Complex.I / 16) = q := by
  have key : ∀ u : ℂ, u.re + 16*(Complex.I/16)*u.im = u := fun u => by
    rw [mul_div_cancel₀ _ (by norm_num), mul_comm, Complex.re_add_im]
  exact Prod.ext (key q.1) (key q.2)

theorem line_near (b z : ℝ) (q : ℂ × ℂ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖line q w - ((b:ℂ), (z:ℂ))‖ ≤ 17 * ‖q - ((b:ℂ), (z:ℂ))‖ := by
  have key : ∀ (u : ℂ) (c : ℝ), ‖u - c‖ ≤ ‖q - ((b:ℂ), (z:ℂ))‖ → ‖u.re + 16*w*u.im - c‖ ≤ 17 * ‖q - ((b:ℂ), (z:ℂ))‖ :=
    fun u c hu => by
    have h1 : |u.re - c| ≤ ‖u - c‖ := by simpa using Complex.abs_re_le_norm (u - c)
    have h2 : |u.im| ≤ ‖u - c‖ := by simpa using Complex.abs_im_le_norm (u - c)
    have h3 : ‖w‖ * |u.im| ≤ 1 * |u.im| := mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    rw [show u.re + 16*w*u.im - (c:ℂ) = ((u.re - c : ℝ) : ℂ) + 16*(w*(u.im : ℝ)) by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Complex.norm_ofNat]
    linarith
  rw [Prod.norm_def]
  exact max_le (key q.1 b (norm_fst_le (q - ((b:ℂ), (z:ℂ))))) (key q.2 z (norm_snd_le (q - ((b:ℂ), (z:ℂ)))))

/-- Z_{n+2}^0 Z_n^0 - (Z_{n+1}^0)^2 is exponentially small, relative to its two terms, in a complex neighbourhood of (b, z).  At
real points this is `second_diff`; `half_estimate` of StringsIX carries it to complex points along the lines `line q`. -/
theorem det_small (Δ b z : ℝ) : ∃ p Q B : ℝ, 0 < p ∧ p < 1 ∧ 0 < Q ∧ Q < 1 ∧ 0 ≤ B ∧ ∀ᶠ q in 𝓝 ((b:ℂ), (z:ℂ)), ∀ n : ℕ,
    ‖quot Δ b z (n+2) q * quot Δ b z n q - quot Δ b z (n+1) q * quot Δ b z (n+1) q‖ ≤ B * (Q * p^2)^n := by
  obtain ⟨a1, a2, a3⟩ : 0 ≤ |Δ| ∧ 0 ≤ |b| ∧ 0 ≤ |z| := ⟨abs_nonneg _, abs_nonneg _, abs_nonneg _⟩
  have hκ := pairBound_nonneg 1 Δ
  obtain ⟨d, E, hd, hE, H⟩ := second_diff (R := |Δ| + |b| + |z| + 1) (by linarith)
  obtain ⟨η, hη, hη2⟩ : ∃ η, 0 < η ∧ (pairBound 1 Δ + 1)*(17*η) = min 1 d :=
    ⟨min 1 d / (17*(pairBound 1 Δ + 1)), by positivity, by field_simp⟩
  have hη1 : 17*η ≤ 1 := by nlinarith [min_le_left 1 d]
  refine ⟨Real.exp (-d), Real.exp (-4*d), (2 + 2*E) * Real.exp (2*d), Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith),
    Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith), by positivity, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds _ hη] with q hq n
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  have hl : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖line q w - ((b:ℂ), (z:ℂ))‖ ≤ 17*η := fun w hw => (line_near b z q hw).trans (by linarith)
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℂ → ℂ, Z = fun n w => quot Δ b z n (line q w) := ⟨_, rfl⟩
  have h1 : ∀ n w, ‖w‖ ≤ 1 → ‖Z n w‖ ≤ Real.exp (d*n) := fun n w hw => by
    rw [hZ]
    refine (quot_norm Δ b z n _).trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg n)))
    exact (mul_le_mul_of_nonneg_left (hl w hw) (by linarith)).trans (hη2.le.trans (min_le_right 1 d))
  have h2 : ∀ n, Differentiable ℂ (Z n) := fun n => by
    rw [hZ]
    exact (quot_diff Δ b z n).comp (by unfold line; fun_prop)
  have h3 : ∀ n w, ‖w‖ ≤ 1 → ‖nextZ Z n w‖ ≤ Real.exp d * Real.exp (d*n) := fun n w hw => by
    rw [← Real.exp_add, show d + d*n = d*((n+1:ℕ):ℝ) by push_cast; ring]
    exact h1 (n+1) w hw
  have h4 := fast_disk hd le_rfl h1 h3 (B := (2 + 2*E) * Real.exp (2*d)) (by
    rw [mul_assoc, ← Real.exp_add, ← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  have F : Fast Z (nextZ Z) d ((2 + 2*E) * Real.exp (2*d)) := by
    refine ⟨by positivity, delta_diff h2 (fun n => h2 (n+1)), h4, ?_⟩
    rintro (_ | n) x hx
    · simpa using h4 0 x (by simpa using hx)
    have hx' : ‖(x:ℂ)‖ ≤ 1 := by rwa [Complex.norm_real, Real.norm_eq_abs]
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = q.1.re + 16*x*q.1.im := ⟨_, rfl⟩
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = q.2.re + 16*x*q.2.im := ⟨_, rfl⟩
    have e1 : line q x = ((X:ℂ), (Y:ℂ)) := by unfold line; rw [hX, hY]; push_cast; rfl
    have h5 := (hl x hx').trans hη1
    rw [e1, Prod.mk_sub_mk, ← Complex.ofReal_sub, ← Complex.ofReal_sub] at h5
    have h6 : |X - b| ≤ 1 := (Complex.norm_real (X - b)).symm.le.trans ((norm_fst_le _).trans h5)
    have h7 : |Y - z| ≤ 1 := (Complex.norm_real (Y - z)).symm.le.trans ((norm_snd_le _).trans h5)
    have h8 := H X Y Δ (by linarith [abs_sub_abs_le_abs_sub X b]) (by linarith [abs_sub_abs_le_abs_sub Y z]) (by linarith) n
    have h9 := H b z Δ (by linarith) (by linarith) (by linarith) n
    obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun i => freeLog X Y Δ i - freeLog b z Δ i := ⟨_, rfl⟩
    have e2 : ∀ i, Z i x = (Real.exp (f i) : ℂ) := fun i => by rw [hZ, hf]; simp only [e1, quot_real]
    have e3 : ∀ i, f i ≤ d*i := fun i => by
      have := h1 i x hx'
      rwa [e2, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp] at this
    have e4 : ∀ i j, i + j = 2*(n+2) → Real.exp (f i + f j) ≤ Real.exp (2*d*(n+2)) := fun i j hij => by
      have : (i:ℝ) + j = 2*(n+2) := by exact_mod_cast hij
      exact Real.exp_le_exp.2 (by nlinarith [e3 i, e3 j])
    have e5 : f (n+3) + f (n+1) - (f (n+2) + f (n+2)) = diffLog Y Δ (n+1) X - diffLog z Δ (n+1) b := by
      rw [hf]; unfold diffLog; ring
    unfold StringsIX.TraceLimit.delta nextZ
    rw [e2, e2, e2, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Real.exp_add, ← Real.exp_add,
      Complex.norm_real, Real.norm_eq_abs]
    refine (real_exp_gap (e4 _ _ (by omega)) (e4 _ _ (by omega))).trans ?_
    rw [e5]
    calc _ ≤ (E * Real.exp (-12*d*(n+1)) + E * Real.exp (-12*d*(n+1))) * Real.exp (2*d*(n+2)) :=
          mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add h8 h9)) (Real.exp_pos _).le
      _ = 2*E * (Real.exp (-12*d*(n+1)) * Real.exp (2*d*(n+2))) := by ring
      _ ≤ (2 + 2*E) * (Real.exp (2*d) * Real.exp (-9*d*(n+1:ℕ))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          refine mul_le_mul (by linarith) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
          push_cast
          nlinarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) n)]
      _ = _ := by ring
  have h5 := F.spread hd (t := Complex.I / 16) (by rw [norm_div, Complex.norm_I]; norm_num) n
  simpa only [StringsIX.TraceLimit.delta, nextZ, hZ, line_point] using h5

/-- The zero-free neighbourhood: `zero_free` of StringsIX for functions of two variables.  It is applied to Z_n(ψ(t)), where ψ(t)
is a point at distance at most |t| from q₀ that violates the bound, if there is one. -/
theorem zero_free_near {Z : ℕ → ℂ × ℂ → ℂ} {q₀ : ℂ × ℂ} {p q x : ℝ} (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1)
    (hx : 0 ≤ x) (hzero : ∀ w, Z 0 w = 1) (hz : ∀ n, Z n q₀ = 1) (hc : ∀ n, ContinuousAt (Z n) q₀)
    (he : ∀ᶠ w in 𝓝 q₀, ∀ n : ℕ, ‖Z (n+2) w * Z n w - Z (n+1) w * Z (n+1) w‖ ≤ x*(q*p^2)^n) :
    ∀ᶠ w in 𝓝 q₀, ∀ n, p^n ≤ ‖Z n w‖ := by
  have h : ∀ t : ℂ, ∃ w, dist w q₀ ≤ ‖t‖ ∧ ((∀ n, p^n ≤ ‖Z n w‖) → ∀ v, dist v q₀ ≤ ‖t‖ → ∀ n, p^n ≤ ‖Z n v‖) := fun t => by
    by_cases h : ∀ v, dist v q₀ ≤ ‖t‖ → ∀ n, p^n ≤ ‖Z n v‖
    · exact ⟨q₀, by simp, fun _ => h⟩
    · push Not at h
      obtain ⟨v, hv, n, hn⟩ := h
      exact ⟨v, hv, fun h' => absurd (h' n) hn.not_ge⟩
  choose ψ h1 h2 using h
  have h3 : ψ 0 = q₀ := dist_le_zero.1 (by simpa using h1 0)
  have h4 : Tendsto ψ (𝓝 0) (𝓝 q₀) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) h1 tendsto_norm_zero)
  have h5 := zero_free (Z := fun n t => Z n (ψ t)) hp hp' hq hq' hx (fun _ => hzero _) (fun n => by rw [h3]; exact hz n)
    (fun n => by change Tendsto _ _ (𝓝 (Z n (ψ 0))); rw [h3]; exact (hc n).tendsto.comp h4) (h4.eventually he)
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 h5
  have h6 : ‖((r/2 : ℝ) : ℂ)‖ = r/2 := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine Metric.eventually_nhds_iff.2 ⟨r/2, by positivity, fun {v} hv => h2 ((r/2 : ℝ) : ℂ) (hr' ?_) v (by rw [h6]; exact hv.le)⟩
  rw [dist_zero_right, h6]; linarith

/-- A limit with a geometric rate, uniform on an open set of ℂ², of holomorphic functions is holomorphic. -/
theorem holo_of_rate {U : Set (ℂ × ℂ)} (hU : IsOpen U) {G : ℕ → ℂ × ℂ → ℂ} {F : ℂ × ℂ → ℂ} {K Q : ℝ} (hQ : 0 ≤ Q) (hQ1 : Q < 1)
    (hG : ∀ n, DifferentiableOn ℂ (G n) U) (h : ∀ q ∈ U, ∀ n, ‖G n q - F q‖ ≤ K * Q ^ n) : DifferentiableOn ℂ F U := by
  refine Imp.holo_of_tendsto (l := atTop) hU (.of_forall hG) (TendstoUniformlyOn.tendstoLocallyUniformlyOn
    (Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_))
  have hQt : Tendsto (fun n => K * Q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hQ hQ1).const_mul K
  filter_upwards [hQt.eventually_lt_const hε] with n hn q hq
  rw [dist_comm, dist_eq_norm]
  exact (h q hq n).trans_lt hn

/-- If u_{n+1} = V u_n (1 + O(Q^n)), then u_n = V^n (a + O(Q^n)), with constants that depend on K and Q only. -/
theorem product_limit {u : ℕ → ℂ} {V : ℂ} {K Q : ℝ} (hQ : 0 ≤ Q) (hQ1 : Q < 1) (hK : 0 ≤ K) (hV : V ≠ 0) (h0 : ‖u 0‖ ≤ 1)
    (h : ∀ n, ‖u (n+1) - V * u n‖ ≤ ‖V‖ * (K * Q ^ n) * ‖u n‖) :
    ∃ a, ∀ n, ‖u n / V ^ n‖ ≤ Real.exp (K / (1-Q)) * (1 + K / (1-Q)) ∧
      ‖u n / V ^ n - a‖ ≤ Real.exp (K / (1-Q)) * (1 + K / (1-Q)) * Q ^ n := by
  have hv := norm_pos_iff.2 hV
  have hq : 0 < 1 - Q := by linarith
  have s1 : ∀ n, ‖u (n+1) / V ^ (n+1) - u n / V ^ n‖ ≤ K * Q ^ n * ‖u n / V ^ n‖ := fun n => by
    have e : u (n+1) / V ^ (n+1) - u n / V ^ n = (u (n+1) - V * u n) / V ^ (n+1) := by field_simp; ring
    rw [e, norm_div, norm_div, norm_pow, norm_pow, div_le_iff₀ (by positivity)]
    refine (h n).trans (le_of_eq ?_)
    field_simp
    ring
  have s2 : ∀ n, ‖u n / V ^ n‖ ≤ Real.exp (K * (1 - Q ^ n) / (1-Q)) := fun n => by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      have h1 := norm_le_norm_add_norm_sub' (u (n+1) / V ^ (n+1)) (u n / V ^ n)
      have h2 := Real.add_one_le_exp (K * Q ^ n)
      calc _ ≤ (K * Q ^ n + 1) * ‖u n / V ^ n‖ := by linarith [s1 n]
        _ ≤ Real.exp (K * Q ^ n) * Real.exp (K * (1 - Q ^ n) / (1-Q)) := by gcongr
        _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring
  have s3 : ∀ n, ‖u n / V ^ n‖ ≤ Real.exp (K / (1-Q)) := fun n => (s2 n).trans (Real.exp_le_exp.2 (by
    gcongr; exact mul_le_of_le_one_right hK (by linarith [pow_nonneg hQ n])))
  have s4 : ∀ n, dist (u n / V ^ n) (u (n+1) / V ^ (n+1)) ≤ Real.exp (K / (1-Q)) * K * Q ^ n := fun n => by
    rw [dist_comm, dist_eq_norm]
    calc _ ≤ K * Q ^ n * Real.exp (K / (1-Q)) := (s1 n).trans (mul_le_mul_of_nonneg_left (s3 n) (by positivity))
      _ = _ := by ring
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric Q _ hQ1 s4)
  refine ⟨a, fun n => ⟨(s3 n).trans (le_mul_of_one_le_right (Real.exp_pos _).le (le_add_of_nonneg_right (by positivity))), ?_⟩⟩
  rw [← dist_eq_norm]
  refine (dist_le_of_le_geometric_of_tendsto Q _ hQ1 s4 ha n).trans ?_
  calc _ = Real.exp (K / (1-Q)) * (K / (1-Q)) * Q ^ n := by ring
    _ ≤ _ := by gcongr; linarith

/-- Near the real point, Z_n^0(q)/Z_n^0(b,z) = V(q)^n (a(q) + O(Q^n)) with holomorphic V and a. -/
theorem near_limit (Δ b z : ℝ) : ∃ (r K Q : ℝ) (V a : ℂ × ℂ → ℂ), 0 < r ∧ 0 < Q ∧ Q < 1 ∧
    DifferentiableOn ℂ V (Metric.ball ((b:ℂ), (z:ℂ)) r) ∧ DifferentiableOn ℂ a (Metric.ball ((b:ℂ), (z:ℂ)) r) ∧
    ∀ q ∈ Metric.ball ((b:ℂ), (z:ℂ)) r, ‖V q - 1‖ < 1 ∧
      Tendsto (fun n => quot Δ b z (n+1) q / quot Δ b z n q) atTop (𝓝 (V q)) ∧ ∀ n, ‖quot Δ b z n q / V q ^ n‖ ≤ K ∧
        ‖quot Δ b z n q / V q ^ n - a q‖ ≤ K * Q ^ n := by
  obtain ⟨p, Q, B, hp, hp1, hQ, hQ1, hB, H⟩ := det_small Δ b z
  have hs := quot_diff Δ b z
  have hz := quot_zero Δ b z
  have hc := quot_base Δ b z
  have hq : 0 < 1 - Q := by linarith
  generalize quot Δ b z = u at *
  generalize ((b:ℂ), (z:ℂ)) = q₀ at *
  have hl := zero_free_near hp hp1 hQ hQ1 hB hz hc (fun n => (hs n).continuous.continuousAt) H
  obtain ⟨r₀, h0, hr0⟩ := Metric.eventually_nhds_iff_ball.1 (hl.and H)
  have hn0 : ∀ q ∈ Metric.ball q₀ r₀, ∀ n, u n q ≠ 0 := fun q hq n =>
    norm_pos_iff.1 ((pow_pos hp n).trans_le ((hr0 q hq).1 n))
  have h6 : ∀ q ∈ Metric.ball q₀ r₀, ∀ n, dist (u (n+1) q / u n q) (u (n+1+1) q / u (n+1) q) ≤ B/p * Q ^ n := fun q hq n => by
    rw [dist_comm, dist_eq_norm]
    exact ratio_bound (Z := fun n _ => u n q) (A := nextZ fun n _ => u n q) (t := 0) hp ((hr0 q hq).1 n) ((hr0 q hq).1 (n+1))
      ((hr0 q hq).2 n)
  choose! V hV using fun q (hq : q ∈ Metric.ball q₀ r₀) =>
    cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric Q _ hQ1 (h6 q hq))
  have h7 : ∀ q ∈ Metric.ball q₀ r₀, ∀ n, ‖u (n+1) q / u n q - V q‖ ≤ B/p/(1-Q) * Q ^ n := fun q hq n => by
    rw [← dist_eq_norm, div_mul_eq_mul_div]
    exact dist_le_of_le_geometric_of_tendsto Q _ hQ1 (h6 q hq) (hV q hq) n
  have hVd : DifferentiableOn ℂ V (Metric.ball q₀ r₀) := holo_of_rate Metric.isOpen_ball hQ.le hQ1
    (fun n => (hs (n+1)).differentiableOn.mul ((hs n).differentiableOn.inv fun q hq => hn0 q hq n)) h7
  have hV0 : V q₀ = 1 := by
    refine tendsto_nhds_unique (hV q₀ (Metric.mem_ball_self h0)) (tendsto_const_nhds.congr fun n => ?_)
    rw [hc, hc, div_one]
  -- a smaller ball
  have hnear : ∀ᶠ q in 𝓝 q₀, ‖V q - 1‖ < 1/2 := by
    have h2 : ContinuousAt (fun q => ‖V q - 1‖) q₀ :=
      ((hVd.continuousOn.continuousAt (Metric.ball_mem_nhds q₀ h0)).sub continuousAt_const).norm
    exact h2.eventually_lt_const (by change ‖V q₀ - 1‖ < 1/2; rw [hV0, sub_self, norm_zero]; norm_num)
  obtain ⟨r, hr, hr'⟩ := Metric.mem_nhds_iff.1 (hnear.and (Metric.ball_mem_nhds q₀ h0))
  obtain ⟨K, hKe⟩ : ∃ K, K = 2 * (B/p/(1-Q)) := ⟨_, rfl⟩
  have hK : 0 ≤ K := by rw [hKe]; positivity
  have hV1 : ∀ q ∈ Metric.ball q₀ r, 1/2 ≤ ‖V q‖ := fun q hq => by
    have := norm_sub_norm_le (1:ℂ) (1 - V q)
    rw [sub_sub_cancel, norm_one, norm_sub_rev] at this
    linarith [(hr' hq).1]
  have hV2 : ∀ q ∈ Metric.ball q₀ r, V q ≠ 0 := fun q hq => norm_pos_iff.1 (by linarith [hV1 q hq])
  have hVr := hVd.mono fun q hq => (hr' hq).2
  choose! a ha using fun q (hq : q ∈ Metric.ball q₀ r) => show ∃ a, ∀ n, ‖u n q / V q ^ n‖ ≤ _ ∧ ‖u n q / V q ^ n - a‖ ≤ _ by
    refine product_limit hQ.le hQ1 hK (hV2 q hq) (by rw [hz, norm_one]) fun n => ?_
    have h8 : u (n+1) q - V q * u n q = (u (n+1) q / u n q - V q) * u n q := by
      rw [sub_mul, div_mul_cancel₀ _ (hn0 q (hr' hq).2 n)]
    rw [h8, norm_mul]
    refine mul_le_mul_of_nonneg_right ((h7 q (hr' hq).2 n).trans ?_) (norm_nonneg _)
    calc _ = 1/2 * (K * Q ^ n) := by rw [hKe]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hV1 q hq) (by positivity)
  exact ⟨r, _, Q, V, a, hr, hQ, hQ1, hVr, holo_of_rate Metric.isOpen_ball hQ.le hQ1
    (fun n => (hs n).differentiableOn.mul ((hVr.pow n).inv fun q hq => pow_ne_zero n (hV2 q hq))) fun q hq n => (ha q hq n).2,
    fun q hq => ⟨(hr' hq).1.trans (by norm_num), hV q (hr' hq).2, ha q hq⟩⟩

/-- **Z_L^0 = Tr e^{K_0} = e^{Lp(b,z)}(A(b,z) + O(e^{-γL}))** in a complex neighbourhood of each real point (b, z)
(03_gibbs.tex:83-89).  P and A are holomorphic in (b, z) jointly.  At real points P is the pressure and A is the amplitude of
`free_asymptotics`, which is positive. -/
theorem complex_asymptotics (Δ b z : ℝ) : ∃ (r γ C : ℝ) (P A : ℂ × ℂ → ℂ), 0 < r ∧ 0 < γ ∧
    DifferentiableOn ℂ P (Metric.ball ((b:ℂ), (z:ℂ)) r) ∧ DifferentiableOn ℂ A (Metric.ball ((b:ℂ), (z:ℂ)) r) ∧
    (∀ x y : ℝ, ((x:ℂ), (y:ℂ)) ∈ Metric.ball ((b:ℂ), (z:ℂ)) r →
      P ((x:ℂ), (y:ℂ)) = Chain.press Δ x y ∧ A ((x:ℂ), (y:ℂ)) = amplitude Δ x y) ∧
    ∀ q ∈ Metric.ball ((b:ℂ), (z:ℂ)) r, ∀ L : ℕ,
      ‖freeTrace Δ L q * Complex.exp (-(L * P q)) - A q‖ ≤ C * Real.exp (-(γ * L)) := by
  obtain ⟨r, K, Q, V, a, hr, hQ, hQ1, hV, ha, H⟩ := near_limit Δ b z
  have hK : 0 ≤ K := (norm_nonneg _).trans ((H _ (Metric.mem_ball_self hr)).2.2 0).1
  obtain ⟨γ, C, hγ, hC, h1⟩ := free_asymptotics (max |Δ| (max |b| |z|))
  obtain ⟨-, hA, hE⟩ := h1 Δ b z (le_max_left _ _) ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))
  have hA0 := amplitude_pos Δ b z
  have hslit : ∀ q ∈ Metric.ball ((b:ℂ), (z:ℂ)) r, V q ∈ Complex.slitPlane := fun q hq => by
    have := Complex.mem_slitPlane_of_norm_lt_one (H q hq).1
    rwa [add_sub_cancel] at this
  obtain ⟨δ, hδ, hδ1, hδ2⟩ : ∃ δ, 0 < δ ∧ δ ≤ γ ∧ δ ≤ -Real.log Q :=
    ⟨min γ (-Real.log Q), lt_min hγ (neg_pos.2 (Real.log_neg hQ hQ1)), min_le_left _ _, min_le_right _ _⟩
  have main : ∀ q ∈ Metric.ball ((b:ℂ), (z:ℂ)) r, ∀ L : ℕ, ‖freeTrace Δ L q *
      Complex.exp (-(L * (Chain.press Δ b z + Complex.log (V q)))) - amplitude Δ b z * a q‖ ≤
        2 * C * K * Real.exp (-(δ * L)) := fun q hq L => by
    have h3 := Complex.slitPlane_ne_zero (hslit q hq)
    have hp : (partition (freeExponent b z Δ L) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (partition_pos (free_self b z Δ L)).ne'
    have e2 : freeTrace Δ L q * Complex.exp (-(L * (Chain.press Δ b z + Complex.log (V q)))) =
        ((partition (freeExponent b z Δ L) * Real.exp (-(L * Chain.press Δ b z)) : ℝ) : ℂ) * (quot Δ b z L q / V q ^ L) := by
      rw [show -((L:ℂ) * (Chain.press Δ b z + Complex.log (V q))) = -(L * Chain.press Δ b z) + -(L * Complex.log (V q)) by ring,
        Complex.exp_add, Complex.exp_neg (L * Complex.log (V q)), Complex.exp_nat_mul, Complex.exp_log h3]
      unfold quot
      push_cast
      field_simp
    have hL : (0:ℝ) ≤ L := Nat.cast_nonneg L
    have h7 : Q ^ L ≤ Real.exp (-(δ * L)) := by
      rw [← Real.exp_log hQ, ← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by nlinarith)
    have h8 := (hE L).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith : -(γ * L) ≤ -(δ * L))) hC.le)
    obtain ⟨h5, h6⟩ := (H q hq).2.2 L
    rw [e2, show ∀ w : ℝ, ∀ v c : ℂ, (w:ℂ) * v - amplitude Δ b z * c =
      ((w - amplitude Δ b z : ℝ) : ℂ) * v + amplitude Δ b z * (v - c) from fun w v c => by push_cast; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg hA0.le]
    calc _ ≤ C * Real.exp (-(δ * L)) * K + C * (K * Real.exp (-(δ * L))) :=
          add_le_add (mul_le_mul h8 h5 (norm_nonneg _) (by positivity))
            (mul_le_mul hA (h6.trans (mul_le_mul_of_nonneg_left h7 hK)) (norm_nonneg _) hC.le)
      _ = _ := by ring
  refine ⟨r, δ, 2*C*K, fun q => Chain.press Δ b z + Complex.log (V q), fun q => amplitude Δ b z * a q, hr, hδ,
    (differentiableOn_const _).add (hV.clog hslit), (differentiableOn_const _).mul ha, fun x y hq => ?_, main⟩
  -- real points
  have hP : (Chain.press Δ b z : ℂ) + Complex.log (V ((x:ℂ), (y:ℂ))) = Chain.press Δ x y := by
    have h3 : Tendsto (fun n => quot Δ b z (n+1) ((x:ℂ), (y:ℂ)) / quot Δ b z n ((x:ℂ), (y:ℂ))) atTop
        (𝓝 ((Real.exp (Chain.press Δ x y - Chain.press Δ b z) : ℝ) : ℂ)) := by
      refine ((Complex.continuous_ofReal.comp Real.continuous_exp).tendsto _ |>.comp
        ((free_tendsto Δ x y).2.sub (free_tendsto Δ b z).2)).congr fun n => ?_
      rw [quot_real, quot_real, ← Complex.ofReal_div, ← Real.exp_sub]
      simp only [Function.comp_apply]
      congr 2
      ring
    rw [tendsto_nhds_unique (H _ hq).2.1 h3, ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp]
    push_cast
    ring
  refine ⟨hP, ?_⟩
  have h2 : Tendsto (fun L : ℕ => freeTrace Δ L ((x:ℂ), (y:ℂ)) * Complex.exp (-(L * Chain.press Δ x y))) atTop
      (𝓝 (amplitude Δ b z * a ((x:ℂ), (y:ℂ)))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun L => ?_) (exp_tendsto hδ (2*C*K)))
    have := main _ hq L
    rwa [hP] at this
  refine tendsto_nhds_unique h2 (((Complex.continuous_ofReal.tendsto _).comp (free_tendsto Δ x y).1).congr fun L => ?_)
  rw [Function.comp_apply, freeTrace_real]
  push_cast
  rfl

#print axioms complex_asymptotics
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
