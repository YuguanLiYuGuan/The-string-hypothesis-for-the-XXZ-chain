import AnnalsGibbs.ClaudeTBARootsL

/-!
Theorem A(i), (1.6), for Δ > 1 from (3.15).

The rapidity space is the cylinder ℂ/2πℤ with its two ends ±i∞, φ(w) = sin(w/2) and η = it, t = arcosh Δ.  A root is given
by a lift w_i ∈ ℂ or is one of the ends, which record the losses of degree; its factor in the Baxter polynomial is
sin((w-w_i)/2) or e^{±iw/2}.  Weak convergence on the cylinder with its two ends is weak convergence on the sphere in the
coordinate ζ = e^{iw}.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-- The point of the cylinder with its ends given by a lift or by an end (true = +i∞). -/
def cyl : ℂ ⊕ Bool → Cyl := Sum.elim (fun w' => .inl (((w'.re : ℝ) : Circ), w'.im)) .inr

/-- The factor sin((w-w_i)/2), or e^{iw/2} at +i∞ and e^{-iw/2} at -i∞. -/
def facC (w : ℂ) : ℂ ⊕ Bool → ℂ := Sum.elim (fun w' => Complex.sin ((w - w') / 2)) fun b => Complex.exp (cond b 1 (-1) * (Complex.I * w / 2))

/-- The Baxter polynomial for φ(w) = sin(w/2) with the given roots. -/
def Qcirc {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (w : ℂ) : ℂ := ∏ i, facC w (r i)

/-- The constant between N⁻¹ log|Q| and V. -/
def κcirc (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : ℝ := (N:ℝ)⁻¹ * ∑ i, Sum.elim (fun w' : ℂ => |w'.im| / 2 - Real.log 2) (fun _ => 0) (r i)

theorem facC_log {p : ℝ × ℝ} {c : ℂ ⊕ Bool} (h : p.2 ≠ Sum.elim Complex.im (fun _ => p.2 + 1) c) :
    facC (wL p) c ≠ 0 ∧ Real.log ‖facC (wL p) c‖ = kerCyl (p.1 : Circ) p.2 (cyl c) + Sum.elim (fun w' : ℂ => |w'.im| / 2 - Real.log 2) (fun _ => 0) c := by
  rcases c with w' | b
  · simp only [Sum.elim_inl] at h
    constructor
    · intro h0
      obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h0
      have h1 := congrArg Complex.im hk
      have h2 : ((wL p - w') / 2).im = (p.2 - w'.im) / 2 := by
        rw [show (wL p - w') / 2 = (wL p - w') / ((2:ℝ):ℂ) by push_cast; rfl, Complex.div_ofReal_im]
        simp [wL]
      have h3 : ((k:ℂ) * (π:ℂ)).im = 0 := by simp
      rw [h2, h3] at h1
      exact h (by linarith)
    · change Real.log ‖Complex.sin ((wL p - w') / 2)‖ = UCirc ((p.1 : Circ) - (w'.re : Circ)) (p.2 - w'.im) - (|w'.im| / 2 - Real.log 2) + (|w'.im| / 2 - Real.log 2)
      rw [sub_add_cancel, ← AddCircle.coe_sub, UCirc_coe]
      unfold USin
      congr 3
      unfold wL
      apply Complex.ext <;> simp
  · refine ⟨Complex.exp_ne_zero _, ?_⟩
    change Real.log ‖Complex.exp _‖ = _
    rw [Complex.norm_exp, Real.log_exp]
    cases b
    · change _ = p.2 / 2 + 0
      simp [wL]
      ring
    · change _ = -p.2 / 2 + 0
      simp [wL]

theorem Qcirc_lg (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {p : ℝ × ℝ} (hm : Measurable (kerCyl (p.1 : Circ) p.2))
    (h : ∀ i, p.2 ≠ Sum.elim Complex.im (fun _ => p.2 + 1) (r i)) :
    Qcirc r (wL p) ≠ 0 ∧ lg N (Qcirc r (wL p)) = VC (rootM N (cyl ∘ r)) p.1 p.2 + κcirc N r := by
  have h0 := fun i => facC_log (h i)
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => (h0 i).1, ?_⟩
  unfold Qcirc
  rw [lg_prod _ _ _ fun i _ => (h0 i).1]
  unfold VC κcirc
  rw [integral_rootM N _ hm, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (h0 i).2

theorem UCirc_even (x : Circ) (u : ℝ) : UCirc x (-u) = UCirc x u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective x
  change UCirc (x : Circ) (-u) = UCirc (x : Circ) u
  rw [UCirc_coe, UCirc_coe, USin_eq, USin_eq, Real.cosh_neg]

theorem KiC_odd (t y : ℝ) (u : Circ) : KiC t (-y) u = -KiC t y u := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective u
  change KiC t (-y) (x : Circ) = -KiC t y (x : Circ)
  rw [KiC_coe, KiC_coe, ← tsum_neg]
  exact tsum_congr fun n => KiL_odd _ _ _

/-- The section of ℝ → ℝ/2πℤ with values in (0, 2π]. -/
def secC (x : Circ) : ℝ := (AddCircle.equivIoc (2*π) 0 x : ℝ)

theorem secC_coe (x : Circ) : ((secC x : ℝ) : Circ) = x := AddCircle.coe_equivIoc

theorem secC_qmp : QuasiMeasurePreserving secC (volume : Measure Circ) (volume.restrict (Ioc (0:ℝ) (2*π))) := by
  have h1 := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ)) (s := Ioc (0:ℝ) (0 + 2*π)) measurableSet_Ioc).comp
    (AddCircle.measurePreserving_equivIoc (2*π) (a := 0))
  have h2 : QuasiMeasurePreserving secC (volume : Measure Circ) (volume.restrict (Ioc (0:ℝ) (0 + 2*π))) := h1.quasiMeasurePreserving
  rwa [zero_add] at h2

theorem secC_meas : Measurable secC := measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2*π) 0).measurable

theorem meas_USin : Measurable fun q : ℝ × ℝ => USin q.2 q.1 := by
  have : (fun q : ℝ × ℝ => USin q.2 q.1) = fun q : ℝ × ℝ => Real.log ((Real.cosh q.2 - Real.cos q.1) / 2) / 2 := funext fun q => USin_eq _ _
  rw [this]; fun_prop

theorem UCirc_sec (x : Circ) (u : ℝ) : UCirc x u = USin u (secC x) := by
  rw [← UCirc_coe, secC_coe]

theorem meas_UCirc₂ : Measurable fun p : Circ × ℝ => UCirc p.1 p.2 := by
  have h1 : Measurable fun p : Circ × ℝ => (secC p.1, p.2) := (secC_meas.comp measurable_fst).prodMk measurable_snd
  have h2 := meas_USin.comp h1
  have h3 : (fun p : Circ × ℝ => UCirc p.1 p.2) = (fun q : ℝ × ℝ => USin q.2 q.1) ∘ fun p : Circ × ℝ => (secC p.1, p.2) :=
    funext fun p => UCirc_sec _ _
  rw [h3]; exact h2

theorem meas_kerCyl (x : Circ) (u : ℝ) : Measurable (kerCyl x u) := by
  have h1 : Measurable fun p : Circ × ℝ => UCirc (x - p.1) (u - p.2) - (|p.2| / 2 - Real.log 2) := by
    refine (meas_UCirc₂.comp ((measurable_const.sub measurable_fst).prodMk (measurable_const.sub measurable_snd))).sub ?_
    exact ((continuous_abs.measurable.comp measurable_snd).div_const 2).sub_const _
  exact measurable_fun_sum h1 (measurable_of_finite _)

theorem VC_even {μ : Measure Cyl} (hμ : μ.map conjCyl = μ) (x : Circ) (u : ℝ) : VC μ x (-u) = VC μ x u := by
  unfold VC
  conv_lhs => rw [← hμ]
  rw [integral_map meas_conjCyl.aemeasurable (meas_kerCyl x (-u)).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  rcases c with ⟨x', v⟩ | b
  · change UCirc (x - x') (-u - -v) - (|(-v)| / 2 - Real.log 2) = UCirc (x - x') (u - v) - (|v| / 2 - Real.log 2)
    rw [abs_neg, show -u - -v = -(u - v) by ring, UCirc_even]
  · cases b
    · change -(-u) / 2 = u / 2; rw [neg_neg]
    · rfl

theorem boxC_eq (R : ℝ) : boxC R = ((volume : Measure Circ).prod (volume : Measure ℝ)).restrict (univ ×ˢ Icc (-R) R) := by
  unfold boxC
  rw [← Measure.prod_restrict, Measure.restrict_univ]

/-- A bounded sequence of conjugation invariant measures on the cylinder has a subsequence that converges weakly on the
cylinder with its two ends and whose potentials converge almost everywhere. -/
theorem comp_circ {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] (hc : ∀ k, (m k).map conjCyl = m k)
    {ν : ℝ} (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) :
    ∃ (ψ : ℕ → ℕ) (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), StrictMono ψ ∧ Tendsto (fun k => sph (m (ψ k))) atTop (𝓝 (sph m₀)) ∧
      m₀.map conjCyl = m₀ ∧ m₀.real univ = ν ∧
      ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := by
  obtain ⟨C, hC⟩ := hm.bddAbove_range
  have hu : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], (((sph ρ).mass : NNReal) : ℝ) = ρ.real univ := fun ρ _ => by
    rw [measureReal_def, ← sph_univ, ← FiniteMeasure.ennreal_mass]; rfl
  have h1 : ∀ k, (sph (m k)).mass ≤ C.toNNReal := fun k => by
    rw [← NNReal.coe_le_coe, hu]
    exact (hC (mem_range_self k)).trans (Real.le_coe_toNNReal C)
  obtain ⟨φ, π₀, hφ, h2⟩ := seq_compact h1
  obtain ⟨m₀, hm₀, h3, h4⟩ := circ_limit (m := fun k => m (φ k)) h2 fun k => hc _
  have h2' : Tendsto (fun k => sph (m (φ k))) atTop (𝓝 (sph m₀)) := by rw [h3]; exact h2
  have hmeas : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], Measurable fun q : Circ × ℝ => ∫ c, kC0 q c ∂ρ := fun ρ _ =>
    meas_pot (k := kC0) (kC_meas LogQuad.measurable_ker) ρ
  have h5 : ∀ i : ℕ, Tendsto (fun k => ∫⁻ q, ENNReal.ofReal |∫ c, kC0 q c ∂(m (φ k)) - ∫ c, kC0 q c ∂m₀| ∂(boxC i)) atTop (𝓝 0) := fun i => by
    refine (pot_circ h2' (i:ℝ)).congr fun k => lintegral_congr_ae ?_
    filter_upwards [VC_ae (m (φ k)) i, VC_ae m₀ i] with q a1 a2
    rw [a1, a2]
  obtain ⟨ψ, hψ, h6⟩ := ae_subseq (lam := fun i : ℕ => boxC i) (g := fun k (q : Circ × ℝ) => ∫ c, kC0 q c ∂(m (φ k)))
    (g₀ := fun q : Circ × ℝ => ∫ c, kC0 q c ∂m₀) (fun k => hmeas _) (hmeas _) h5
  refine ⟨φ ∘ ψ, m₀, hm₀, hφ.comp hψ, h2'.comp hψ.tendsto_atTop, h4, ?_, ?_⟩
  · have h7 : Tendsto (fun k => (m (φ k)).real univ) atTop (𝓝 (m₀.real univ)) := by
      have h8 := NNReal.tendsto_coe.2 h2'.mass
      rw [hu m₀] at h8
      exact h8.congr fun k => hu _
    exact tendsto_nhds_unique h7 (hm.comp hφ.tendsto_atTop)
  · have h7 : ∀ i : ℕ, ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), q ∈ (univ ×ˢ Icc (-(i:ℝ)) i : Set (Circ × ℝ)) →
        Tendsto (fun k => VC (m (φ (ψ k))) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := fun i => by
      have h8 : ∀ᵐ q ∂(boxC i), Tendsto (fun k => VC (m (φ (ψ k))) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := by
        filter_upwards [h6 i, ae_all_iff.2 fun k => VC_ae (m (φ (ψ k))) i, VC_ae m₀ i] with q a1 a2 a3
        rw [a3]
        exact a1.congr fun k => (a2 k).symm
      rw [boxC_eq] at h8
      exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).1 h8
    filter_upwards [ae_all_iff.2 h7] with q hq
    obtain ⟨i, hi⟩ := exists_nat_ge |q.2|
    exact hq i ⟨mem_univ _, abs_le.1 hi⟩

/-- **(1.6) for Δ > 1 in probability, from (3.15).**  Let l, T be the solution of (4.2)–(4.4), H = q T, ρ = T - H, and let I
satisfy (4.14).  Let the roots r_L(ω) on the cylinder with its two ends be invariant under conjugation, let their number
divided by N_L = rL converge in probability to ν = Σ_j j∫ρ_j, and let the fused eigenvalues (eq:finite) satisfy (3.15).
Then μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with its two ends, in probability, to the string measure
Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = (2k-j-1)t, t = arcosh Δ. -/
theorem roots_easyAxis {Δ : ℝ} (hΔ : 1 < Δ) {b z : ℝ} {l T : ℕ → Circ → ℝ}
    (hl : NonlinearTBA volume (sCirc (Real.arcosh Δ)) (Real.sinh (Real.arcosh Δ)) b z l)
    (hT : LinearTBA volume (sCirc (Real.arcosh Δ)) (fun j x => fill (l j x)) T)
    {I : ℕ → Circ → ℝ → ℝ} (hI : (circHeights Δ hΔ).Momentum (holes l T) I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cyl (r L ω (σ i)) = conjCyl (cyl (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / N L - densityTBA volume (holes l T) T|}) atTop (𝓝 0))
    {c : ℕ → ℕ → ℂ → ℂ} (hc : ∀ l, ∀ᵐ p : ℝ × ℝ, (∀ L, c L l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L l (wL p))) atTop (𝓝 0))
    (h315 : LimitAB (circHeights Δ hΔ) P I (fun x : ℝ => (x : Circ)) (volume.restrict (Ioc (0:ℝ) (2*π))) (fun L => (N L : ℝ)) fun L ω =>
      fused (fun l w => c L l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ N L) (Qcirc (r L ω)) (Real.arcosh Δ))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (N L) (cyl ∘ r L ω)) -
      ∫ q, f (zeta q) ∂(target volume (Real.arcosh Δ) (fun j x => T j x - holes l T j x) (fun x v => (Sum.inl (x, v) : Cyl)))|}) atTop (𝓝 0) := by
  have hd := holes_data (circleModel Δ hΔ) hl hT
  have ht : (circHeights Δ hΔ).t = Real.arcosh Δ := rfl
  refine prob_main (μ := (volume : Measure Circ)) (M := circleModel Δ hΔ) (Γ := circChars) (mX := volume.restrict (Ioc (0:ℝ) (2*π)))
    (pr := fun x : ℝ => (x : Circ)) (sec := secC)
    (circHeights Δ hΔ) P (H := holes l T) (I := I) hd.1 hd.2 hI (fun y x => KiC_odd (Real.arcosh Δ) y x) (fun x u => UCirc_even x u)
    secC_qmp secC_coe (N := fun L => (N L : ℝ)) (tendsto_natCast_atTop_atTop.comp hN)
    (e := fun L l w => c L l w * Complex.sin ((w + 2 * l * Real.arcosh Δ * Complex.I) / 2) ^ N L) (fun k => ?_)
    (Q := fun L ω => Qcirc (r L ω)) (Vr := fun L ω => VC (rootM (N L) (cyl ∘ r L ω))) (κr := fun L ω => κcirc (N L) (r L ω)) (fun L ω => ?_)
    h315 (mass := fun L ω => (n L ω : ℝ) / N L) hν (fun φ ω hφ hm => ?_)
  · have h1 : ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), p.2 ≠ -(2 * (k:ℝ) * Real.arcosh Δ) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    have h0 : ∀ᵐ p ∂((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)), (∀ L, c L k (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L k (wL p))) atTop (𝓝 0) := by
      have h2 : ((volume.restrict (Ioc (0:ℝ) (2*π))).prod (volume : Measure ℝ)) ≪ (volume : Measure (ℝ × ℝ)) :=
        Measure.AbsolutelyContinuous.prod Measure.restrict_le_self.absolutelyContinuous Measure.AbsolutelyContinuous.rfl
      exact h2.ae_le (hc k)
    filter_upwards [h0, h1] with p hp hp1
    have h2 : facC (wL p) (.inl (-(2 * k * Real.arcosh Δ * Complex.I))) = Complex.sin ((wL p + 2 * k * Real.arcosh Δ * Complex.I) / 2) := by
      change Complex.sin _ = _
      rw [sub_neg_eq_add]
    have h3 := facC_log (p := p) (c := .inl (-(2 * k * Real.arcosh Δ * Complex.I))) (by simpa using hp1)
    rw [h2] at h3
    have h4 := edge_lim hN h3.1 hp.1 hp.2
    refine ⟨h4.1, ?_⟩
    have e : (circHeights Δ hΔ).U (p.1 : Circ) (p.2 + 2 * k * (circHeights Δ hΔ).t) = Real.log ‖Complex.sin ((wL p + 2 * k * Real.arcosh Δ * Complex.I) / 2)‖ := by
      rw [ht]
      change UCirc (p.1 : Circ) (p.2 + 2 * k * Real.arcosh Δ) = _
      rw [UCirc_coe]
      unfold USin wL
      congr 4
      push_cast; ring
    rw [e]
    exact h4.2
  · filter_upwards [ae_not_root (mX := volume.restrict (Ioc (0:ℝ) (2*π))) fun i => Sum.elim Complex.im (fun _ => (0:ℝ)) (r L ω i)] with p hp
    refine Qcirc_lg (N L) (r L ω) (meas_kerCyl _ _) fun i => ?_
    have h1 := hp i
    generalize r L ω i = s at h1
    rcases s with w' | b
    · exact h1
    · simp
  · let m : ℕ → Measure Cyl := fun k => rootM (N (φ k)) (cyl ∘ r (φ k) (ω k))
    haveI hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
    have h1 : ∀ k, (m k).map conjCyl = m k := fun k => by
      change (rootM (N (φ k)) (cyl ∘ r (φ k) (ω k))).map _ = rootM (N (φ k)) (cyl ∘ r (φ k) (ω k))
      obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
      rw [rootM_map _ _ meas_conjCyl, ← rootM_perm (N (φ k)) (cyl ∘ r (φ k) (ω k)) σ]
      congr 1
      exact (funext fun i => hσ i).symm
    have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 (densityTBA volume (holes l T) T)) :=
      hm.congr fun k => (rootM_univ _ _).symm
    obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_circ h1 h2
    refine ⟨ψ, VC m₀, hψ, fun x u => VC_even h4 x u, ?_, fun h7 => ?_⟩
    · have h8 : MeasurePreserving (Prod.map (fun x : ℝ => (x : Circ)) (id : ℝ → ℝ)) ((volume.restrict (Ioc (0:ℝ) (2*π))).prod volume)
          ((volume : Measure Circ).prod volume) := by
        have h9 := AddCircle.measurePreserving_mk (2*π) 0
        rw [zero_add] at h9
        exact h9.prod (MeasurePreserving.id _)
      exact h8.quasiMeasurePreserving.ae h6
    have h8 := strings_easyAxis hΔ hl hT hI h4 h5 h7
    have h9 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h3) (BoundedContinuousFunction.mkOfCompact f)
    have h10 : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], ∫ p, f p ∂(ρ.map zeta) = ∫ q, f (zeta q) ∂ρ := fun ρ _ =>
      integral_map zeta_meas.aemeasurable f.continuous.aestronglyMeasurable
    have h11 : Tendsto (fun k => ∫ p, f p ∂((m (ψ k)).map zeta)) atTop (𝓝 (∫ p, f p ∂(m₀.map zeta))) := h9
    rw [h10 m₀] at h11
    have h12 : Tendsto (fun k => ∫ q, f (zeta q) ∂(m (ψ k))) atTop (𝓝 (∫ q, f (zeta q) ∂m₀)) := h11.congr fun k => h10 _
    rw [h8] at h12
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h12) ε hε
    refine ⟨k, fun h13 => ?_⟩
    have h14 := hk k le_rfl
    rw [Real.dist_eq] at h14
    exact absurd h13 (not_le.2 h14)

#print axioms comp_circ
#print axioms roots_easyAxis

end XXZ.AnnalsGibbs.TBA.Lim
