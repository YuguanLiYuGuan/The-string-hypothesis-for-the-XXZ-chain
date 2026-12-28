import AnnalsGibbs.ClaudeTBAProb
import AnnalsGibbs.ClaudeTBAField

/-!
Theorem A(i), (1.6), at Δ = 1 from (3.15).

The roots w_1, …, w_n of the Baxter polynomial are points of the sphere ℂ ∪ {∞}, a root at infinity recording a loss of
degree, μ_L = N⁻¹ Σ_i δ_{w_i} with N = rL as in (1.3), and F_ij are the fused eigenvalues (eq:finite) with the edge
factors h_l(w) = c_l(w) φ(w + 2lη)^N, φ(w) = w/2, η = i.  The factors c_l are 𝔱^{-l} for periodic chains and
r_l 𝗌(2u_l)/B(-u_l) for open chains; only N⁻¹ log|c_l| → 0 almost everywhere is used.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open scoped LogQuad

/-! ### The measure of the roots -/
section RootM
variable {E : Type*} [MeasurableSpace E] {n : ℕ}

/-- μ_L = N⁻¹ Σ_i δ_{w_i}, (1.3). -/
def rootM (N : ℕ) (r : Fin n → E) : Measure E := ((N:NNReal)⁻¹) • ∑ i, Measure.dirac (r i)

instance (N : ℕ) (r : Fin n → E) : IsFiniteMeasure (rootM N r) := by unfold rootM; infer_instance

theorem rootM_map {F : Type*} [MeasurableSpace F] (N : ℕ) (r : Fin n → E) {g : E → F} (hg : Measurable g) :
    (rootM N r).map g = rootM N (g ∘ r) := by
  unfold rootM
  rw [Measure.map_smul, Measure.map_finset_sum hg.aemeasurable]
  · congr 1
    exact Finset.sum_congr rfl fun i _ => Measure.map_dirac' hg _
  · exact hg.aemeasurable

theorem rootM_perm (N : ℕ) (r : Fin n → E) (σ : Equiv.Perm (Fin n)) : rootM N (r ∘ σ) = rootM N r := by
  unfold rootM
  congr 1
  exact Equiv.sum_comp σ fun i => Measure.dirac (r i)

theorem integral_rootM (N : ℕ) (r : Fin n → E) {f : E → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂(rootM N r) = (N:ℝ)⁻¹ * ∑ i, f (r i) := by
  unfold rootM
  rw [integral_smul_nnreal_measure, integral_finsetSum_measure fun i _ => integrable_dirac' hf.stronglyMeasurable (by simp)]
  simp only [integral_dirac' _ _ hf.stronglyMeasurable]
  rfl

theorem rootM_univ (N : ℕ) (r : Fin n → E) : (rootM N r).real univ = (n:ℝ) / N := by
  have h1 := integral_rootM N r (f := fun _ => 1) measurable_const
  rw [integral_const, smul_eq_mul, mul_one] at h1
  rw [h1]; simp [div_eq_inv_mul]
end RootM

theorem lg_prod {ι : Type*} (s : Finset ι) (N : ℝ) (f : ι → ℂ) (hf : ∀ i ∈ s, f i ≠ 0) :
    lg N (∏ i ∈ s, f i) = N⁻¹ * ∑ i ∈ s, Real.log ‖f i‖ := by
  unfold lg
  rw [norm_prod, Real.log_prod fun i hi => norm_ne_zero_iff.2 (hf i hi), div_eq_inv_mul]

/-- The normalized logarithm of an edge factor h = c φ^N. -/
theorem edge_lim {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {c : ℕ → ℂ} {φ : ℂ} (hφ : φ ≠ 0) (hc : ∀ L, c L ≠ 0)
    (h : Tendsto (fun L => lg (N L) (c L)) atTop (𝓝 0)) :
    (∀ L, c L * φ ^ N L ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L * φ ^ N L)) atTop (𝓝 (Real.log ‖φ‖)) := by
  refine ⟨fun L => mul_ne_zero (hc L) (pow_ne_zero _ hφ), ?_⟩
  have h1 := h.add_const (Real.log ‖φ‖)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [hN.eventually_gt_atTop 0] with L hL
  have hL' : (N L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  unfold lg
  rw [norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.2 (hc L)) (pow_ne_zero _ (norm_ne_zero_iff.2 hφ)), Real.log_pow]
  field_simp

/-- A factor independent of the length satisfies the condition on c. -/
theorem edge_fixed {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) (c : ℂ) : Tendsto (fun L => lg (N L) c) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L => ((N L : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hN
  exact tendsto_const_nhds.div_atTop h1

/-! ### The potential on the sphere -/

/-- The projective Baxter polynomial for φ(w) = w/2 with roots w_i on the sphere; a root at infinity contributes 1. -/
def Qline {n : ℕ} (r : Fin n → OnePoint ℂ) (w : ℂ) : ℂ := ∏ i, (r i).elim 1 fun w' => (w - w') / 2

/-- The constant between N⁻¹ log|Q| and V. -/
def κline (N : ℕ) {n : ℕ} (r : Fin n → OnePoint ℂ) : ℝ := (N:ℝ)⁻¹ * ∑ i, (r i).elim 0 fun w' => Real.log ((1 + ‖w'‖) / 2)

theorem meas_kerInf (w : ℂ) : Measurable (LogQuad.kerInf w) := by
  have h1 : Measurable fun w' : ℂ => LogQuad.ker w w' :=
    comp2 (f := LogQuad.ker) LogQuad.measurable_ker (a := fun _ : ℂ => w) (b := fun w' : ℂ => w') measurable_const measurable_id
  exact meas_elim_gen (f := fun w' : ℂ => LogQuad.ker w w') h1

theorem Qline_lg (N : ℕ) {n : ℕ} (r : Fin n → OnePoint ℂ) {w : ℂ} (hw : ∀ i, r i ≠ (w : OnePoint ℂ)) :
    Qline r w ≠ 0 ∧ lg N (Qline r w) = LogQuad.V (rootM N r) w + κline N r := by
  have h0 : ∀ i, ((r i).elim 1 fun w' => (w - w') / 2 : ℂ) ≠ 0 := by
    intro i
    have h1 := hw i
    generalize r i = p at h1
    induction p using OnePoint.rec with
    | infty => simp
    | coe w' =>
      simp only [OnePoint.elim_some]
      refine div_ne_zero (sub_ne_zero.2 fun h2 => h1 (by rw [h2])) two_ne_zero
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => h0 i, ?_⟩
  unfold Qline
  rw [lg_prod _ _ _ fun i _ => h0 i]
  unfold LogQuad.V κline
  rw [integral_rootM N r (meas_kerInf w), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize r i = p
  induction p using OnePoint.rec with
  | infty => simp [LogQuad.kerInf]
  | coe w' => simp [LogQuad.kerInf, LogQuad.ker]

theorem VL_even {μ : Measure (OnePoint ℂ)} (hμ : μ.map (OnePoint.map (starRingEnd ℂ)) = μ) (x u : ℝ) : VL μ x (-u) = VL μ x u := by
  unfold VL LogQuad.V
  conv_lhs => rw [← hμ]
  rw [integral_map conj_cont.measurable.aemeasurable (meas_kerInf _).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  induction p using OnePoint.rec with
  | infty => rfl
  | coe w' =>
    change LogQuad.ker _ (starRingEnd ℂ w') = LogQuad.ker _ w'
    unfold LogQuad.ker
    have e : (x:ℂ) + ((-u : ℝ):ℂ) * Complex.I - starRingEnd ℂ w' = starRingEnd ℂ ((x:ℂ) + (u:ℂ) * Complex.I - w') := by
      simp
    rw [e, RCLike.norm_conj, norm_div, RCLike.norm_conj, ← norm_div]

theorem VL_meas (μ : Measure (OnePoint ℂ)) [IsFiniteMeasure μ] : Measurable fun p : ℝ × ℝ => VL μ p.1 p.2 :=
  meas_pot (k := kL0) kL0_meas μ

/-- A bounded sequence of conjugation invariant measures on the sphere has a subsequence that converges weakly and whose
potentials converge almost everywhere. -/
theorem comp_line {m : ℕ → FiniteMeasure (OnePoint ℂ)} (hc : ∀ k, (m k : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = m k)
    {ν : ℝ} (hm : Tendsto (fun k => (m k : Measure (OnePoint ℂ)).real univ) atTop (𝓝 ν)) :
    ∃ (ψ : ℕ → ℕ) (m₀ : FiniteMeasure (OnePoint ℂ)), StrictMono ψ ∧ Tendsto (m ∘ ψ) atTop (𝓝 m₀) ∧
      (m₀ : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = m₀ ∧ (m₀ : Measure (OnePoint ℂ)).real univ = ν ∧
      ∀ᵐ p : ℝ × ℝ, Tendsto (fun k => VL (m (ψ k)) p.1 p.2) atTop (𝓝 (VL m₀ p.1 p.2)) := by
  obtain ⟨C, hC⟩ := hm.bddAbove_range
  have h1 : ∀ k, (m k).mass ≤ C.toNNReal := fun k => by
    rw [← NNReal.coe_le_coe]
    exact (hC (mem_range_self k)).trans (Real.le_coe_toNNReal C)
  obtain ⟨φ, m₀, hφ, h2⟩ := seq_compact h1
  obtain ⟨ψ, hψ, h4⟩ := ae_subseq (lam := fun i : ℕ => box i) (g := fun k (p : ℝ × ℝ) => VL (m (φ k) : Measure (OnePoint ℂ)) p.1 p.2)
    (g₀ := fun p : ℝ × ℝ => VL (m₀ : Measure (OnePoint ℂ)) p.1 p.2) (fun k => VL_meas _) (VL_meas _) (fun i => pot_line h2 (i:ℝ))
  refine ⟨φ ∘ ψ, m₀, hφ.comp hψ, h2.comp hψ.tendsto_atTop, inv_lim conj_cont h2 fun k => hc _, ?_, ?_⟩
  · have h5 : Tendsto (fun k => ((m (φ k) : Measure (OnePoint ℂ)).real univ)) atTop (𝓝 ((m₀ : Measure (OnePoint ℂ)).real univ)) :=
      NNReal.tendsto_coe.2 h2.mass
    exact tendsto_nhds_unique h5 (hm.comp hφ.tendsto_atTop)
  · have h5 : ∀ i : ℕ, ∀ᵐ p : ℝ × ℝ, p ∈ (Icc (-(i:ℝ)) i ×ˢ Icc (-(i:ℝ)) i : Set (ℝ × ℝ)) →
        Tendsto (fun k => VL (m (φ (ψ k))) p.1 p.2) atTop (𝓝 (VL m₀ p.1 p.2)) := fun i => by
      have h6 := h4 i
      unfold box at h6
      rw [Measure.prod_restrict] at h6
      exact (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).1 h6
    filter_upwards [ae_all_iff.2 h5] with p hp
    obtain ⟨i, hi⟩ := exists_nat_ge (max |p.1| |p.2|)
    exact hp i ⟨abs_le.1 ((le_max_left _ _).trans hi), abs_le.1 ((le_max_right _ _).trans hi)⟩

/-- Almost every point is not a root. -/
theorem ae_not_root {mX : Measure ℝ} [SFinite mX] {n : ℕ} (v : Fin n → ℝ) : ∀ᵐ p ∂(mX.prod (volume : Measure ℝ)), ∀ i, p.2 ≠ v i :=
  ae_all_iff.2 fun i => Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume (v i))

/-! ### Theorem A(i) at Δ = 1 -/

/-- **(1.6) at Δ = 1 in probability, from (3.15).**  Let l, T be the solution of (4.2)–(4.4) at Δ = 1, H = q T,
ρ = T - H, and let I satisfy (4.14).  Let the roots r_L(ω) on the sphere be invariant under conjugation, let their number
divided by N_L = rL converge in probability to ν = Σ_j j∫ρ_j, and let the fused eigenvalues (eq:finite) satisfy (3.15).
Then μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the sphere, in probability, to the string measure
Σ_j Σ_{k=1}^j (x ↦ x + iθ_{j,k})_*(ρ_j dx), θ_{j,k} = 2k-j-1. -/
theorem roots_isotropic {b z : ℝ} {l T : ℕ → ℝ → ℝ}
    (hl : NonlinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) 1 b z l)
    (hT : LinearTBA volume (fun x => 1 / (4 * Real.cosh (π * x / 2))) (fun j x => fill (l j x)) T)
    {I : ℕ → ℝ → ℝ → ℝ} (hI : lineHeights.Momentum (holes l T) I)
    {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
    [∀ L, IsProbabilityMeasure (P L)] {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → OnePoint ℂ)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, r L ω (σ i) = OnePoint.map (starRingEnd ℂ) (r L ω i))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / N L - densityTBA volume (holes l T) T|}) atTop (𝓝 0))
    {c : ℕ → ℕ → ℂ → ℂ} (hc : ∀ l, ∀ᵐ p : ℝ × ℝ, (∀ L, c L l (wL p) ≠ 0) ∧ Tendsto (fun L => lg (N L) (c L l (wL p))) atTop (𝓝 0))
    (h315 : LimitAB lineHeights P I id volume (fun L => (N L : ℝ)) fun L ω =>
      fused (fun l w => c L l w * ((w + 2 * l * Complex.I) / 2) ^ N L) (Qline (r L ω)) 1)
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ p, f p ∂(rootM (N L) (r L ω)) -
      ∫ p, f p ∂(target volume 1 (fun j x => T j x - holes l T j x) (fun x v => (((x:ℂ) + v * Complex.I : ℂ) : OnePoint ℂ)))|}) atTop (𝓝 0) := by
  have hs : lineModel.S.s = fun x => 1 / (4 * Real.cosh (π * x / 2)) := funext sLine_one
  have hd := holes_data lineModel (by rw [hs]; exact hl) (by rw [hs]; exact hT)
  have ht : lineHeights.t = 1 := rfl
  refine prob_main (μ := (volume : Measure ℝ)) (M := lineModel) (Γ := lineChars) (mX := (volume : Measure ℝ)) (pr := id) (sec := id)
    lineHeights P (H := holes l T) (I := I) hd.1 hd.2 hI (fun y x => KiL_odd 1 y x) (fun x u => ?_)
    (QuasiMeasurePreserving.id _) (fun x => rfl) (N := fun L => (N L : ℝ)) (tendsto_natCast_atTop_atTop.comp hN)
    (e := fun L l w => c L l w * ((w + 2 * l * Complex.I) / 2) ^ N L) (fun k => ?_)
    (Q := fun L ω => Qline (r L ω)) (Vr := fun L ω => VL (rootM (N L) (r L ω))) (κr := fun L ω => κline (N L) (r L ω)) (fun L ω => ?_)
    h315 (mass := fun L ω => (n L ω : ℝ) / N L) hν (fun φ ω hφ hm => ?_)
  · change ULine x (-u) = ULine x u
    rw [ULine_eq, ULine_eq, neg_sq]
  · have h1 : ∀ᵐ p ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), p.2 ≠ -(2 * (k:ℝ)) :=
      Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume _)
    filter_upwards [hc k, h1] with p hp hp1
    have h2 : (wL p + 2 * k * Complex.I) / 2 ≠ 0 := by
      refine div_ne_zero (fun h3 => hp1 ?_) two_ne_zero
      have h4 := congrArg Complex.im h3
      simp [wL] at h4
      linarith
    have h3 := edge_lim hN h2 hp.1 hp.2
    refine ⟨h3.1, ?_⟩
    have e : lineHeights.U (id p.1) (p.2 + 2 * k * lineHeights.t) = Real.log ‖(wL p + 2 * k * Complex.I) / 2‖ := by
      rw [ht]
      change ULine p.1 (p.2 + 2 * k * 1) = _
      unfold ULine wL
      congr 3
      push_cast; ring
    rw [e]
    exact h3.2
  · filter_upwards [ae_not_root (mX := (volume : Measure ℝ)) fun i => (r L ω i).elim 0 Complex.im] with p hp
    refine Qline_lg (N L) (r L ω) fun i h1 => hp i ?_
    rw [h1]
    simp [wL]
  · let m : ℕ → FiniteMeasure (OnePoint ℂ) := fun k => ⟨rootM (N (φ k)) (r (φ k) (ω k)), inferInstance⟩
    have h1 : ∀ k, (m k : Measure (OnePoint ℂ)).map (OnePoint.map (starRingEnd ℂ)) = m k := fun k => by
      change (rootM (N (φ k)) (r (φ k) (ω k))).map _ = rootM (N (φ k)) (r (φ k) (ω k))
      obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
      rw [rootM_map _ _ conj_cont.measurable, ← rootM_perm (N (φ k)) (r (φ k) (ω k)) σ]
      congr 1
      exact (funext fun i => hσ i).symm
    have h2 : Tendsto (fun k => (m k : Measure (OnePoint ℂ)).real univ) atTop (𝓝 (densityTBA volume (holes l T) T)) :=
      hm.congr fun k => (rootM_univ _ _).symm
    obtain ⟨ψ, m₀, hψ, h3, h4, h5, h6⟩ := comp_line h1 h2
    refine ⟨ψ, VL m₀, hψ, fun x u => VL_even h4 x u, h6, fun h7 => ?_⟩
    have h8 := strings_isotropic hl hT hI h4 h5 h7
    have h9 := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 h3) (BoundedContinuousFunction.mkOfCompact f)
    have h10 : Tendsto (fun k => ∫ p, f p ∂(rootM (N (φ (ψ k))) (r (φ (ψ k)) (ω (ψ k))))) atTop (𝓝 (∫ p, f p ∂(m₀ : Measure (OnePoint ℂ)))) := h9
    rw [h8] at h10
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.1 h10) ε hε
    refine ⟨k, fun h11 => ?_⟩
    have h12 := hk k le_rfl
    rw [Real.dist_eq] at h12
    exact absurd h11 (not_le.2 h12)

#print axioms comp_line
#print axioms roots_isotropic

end XXZ.AnnalsGibbs.TBA.Lim
