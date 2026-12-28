import AnnalsGibbs.ClaudeTBADet
import AnnalsGibbs.ClaudeTBAPlC
import AnnalsGibbs.ClaudeTBAHarm

/-!
Theorem A(i) at irrational angles 0 < α < 1/2, Δ = cos πα, with the function P of the TBA equations in place of the pressure p,
and with (3.15) as the only input about the finite chains.  The limits (3.15) are used for the lengths D_r = u_r + v_r of all
rows; (5.3) is derived from them, without Proposition 3.2 and without a path in the parameters (b,z).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg
open scoped LogQuad

variable {α : ℝ}

/-! ### The cylinder and its cover -/

theorem coe_qmp : QuasiMeasurePreserving (fun s : ℝ => (s : Circ)) (volume : Measure ℝ) (volume : Measure Circ) := by
  have hm : Measurable fun s : ℝ => (s : Circ) := (AddCircle.continuous_mk' (2*π)).measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 => ?_⟩
  rw [Measure.map_apply hm hA]
  have h1 : (fun s : ℝ => (s : Circ)) ⁻¹' A ⊆ ⋃ n : ℤ, (fun s : ℝ => (s : Circ)) ⁻¹' A ∩ Ioc (0 + n • (2*π)) (0 + (n+1) • (2*π)) := by
    rw [← inter_iUnion, iUnion_Ioc_add_zsmul (by positivity) 0, inter_univ]
  refine measure_mono_null h1 (measure_iUnion_null fun n => ?_)
  have h2 := (AddCircle.measurePreserving_mk (2*π) (0 + n • (2*π))).measure_preimage hA.nullMeasurableSet
  rw [h0, Measure.restrict_apply (hm hA)] at h2
  rwa [show (0:ℝ) + (n+1) • (2*π) = 0 + n • (2*π) + 2*π by rw [add_smul, one_smul]; ring]

/-- Almost every (θ,x) on the cylinder gives almost every (x,u) on its cover. -/
theorem ae_cover {P : Circ × ℝ → Prop} (h : ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)), P q) :
    ∀ᵐ p : ℝ × ℝ, P (((p.2 : ℝ) : Circ), p.1) := by
  have h1 := (coe_qmp.prodMap (QuasiMeasurePreserving.id (volume : Measure ℝ))).comp
    (Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).quasiMeasurePreserving
  rw [Measure.volume_eq_prod]
  exact h1.ae h

/-! ### Baxter polynomials -/

theorem Qplane_per {n : ℕ} (r : Fin n → ℂ ⊕ Bool) :
    ∃ ς : ℂ, ς * ς = 1 ∧ ∀ w, Qplane r (w + (2 * π : ℝ) * Complex.I) = ς * Qplane r w := by
  refine ⟨(-1)^n, by rw [← mul_pow]; norm_num, fun w => ?_⟩
  have h : ∀ i, facP (w + (2 * π : ℝ) * Complex.I) (r i) = -1 * facP w (r i) := fun i => by
    rcases r i with w' | b
    · change Complex.sinh _ = -1 * Complex.sinh _
      rw [show (w + (2 * π : ℝ) * Complex.I - w')/2 = (w - w')/2 + π * Complex.I by push_cast; ring, Edge.sinh_pi]
      ring
    · change Complex.exp _ = -1 * Complex.exp _
      cases b
      · rw [Bool.cond_false, show (1:ℂ) * ((w + (2 * π : ℝ) * Complex.I)/2) = 1 * (w/2) + π * Complex.I by push_cast; ring, Complex.exp_add,
          Complex.exp_pi_mul_I]
        ring
      · rw [Bool.cond_true, show (-1:ℂ) * ((w + (2 * π : ℝ) * Complex.I)/2) = -1 * (w/2) - π * Complex.I by push_cast; ring, Complex.exp_sub,
          Complex.exp_pi_mul_I]
        ring
  unfold Qplane
  simp only [h]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The limit of the root measures -/

section Roots
variable {Ω : ℕ → Type*} [∀ L, MeasurableSpace (Ω L)] [∀ L, DiscreteMeasurableSpace (Ω L)] (P : ∀ L, Measure (Ω L))
  [∀ L, IsProbabilityMeasure (P L)]

/-- **(1.6) at irrational angles in probability, from (3.15).**  Let α be irrational, 0 < α ≤ 1/2, let (T,ρ) be the solution of
(4.22) at (b,z), and let I_{D_r} be the functions of (3.16), (4.28): harmonic for |y| < πc_r, zero for y = 0, with normal derivative
π X_{D_r} there.  Let the roots r_L(ω) on the cylinder ℝ + i(ℝ/2πℤ) with its two ends be invariant under conjugation, let their
number divided by N_L = rL converge in probability to ν(b,z) = Σ_j u_j ∫ρ_j, and let the fused eigenvalues (eq:finite) with the
edge factors (eq:edge) satisfy (3.15) for the lengths D_r of all rows.  Then μ_L = N_L⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder
with its two ends, in probability, to the string measure Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j dx). -/
theorem roots_irrational (hL : IsLen α ⊤) (b z : ℝ) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - nuE ⊤ α b z|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α))
    (f : C(OnePoint ℂ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hreg := eq_reg hL b z
  have hpos := eq_pos hL b z
  have C := eqComp hL b z
  refine prob_plane (α := α) (H := hE ⊤ α b z) P hL
    (fun j h1 h2 x y hy => prim_unique (eq_prim hL b z (fun j h1 _ => hI j h1) (fun j h1 _ => hI0 j h1) fun j h1 _ => hId j h1)
      (eq_prim_J hL b z) h1 h2 x hy)
    (N := fun L => ((e.r * L : ℕ) : ℝ)) (tendsto_natCast_atTop_atTop.comp e.tendsto_rL)
    (e := fun L => e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L)
    (k := fun _ => Edge.fac Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) e) (fun L => Edge.edgeP e (π*α) L)
    (fun l => Edge.lim e α l) (fun i => (Edge.fac_ae e _ i).mono fun p hp => ⟨fun _ => hp, edge_fixed e.tendsto_rL _⟩)
    (Q := fun L ω => Qplane (r L ω)) (Vr := fun L ω x u => VC (rootM (e.r * L) (cylP ∘ r L ω)) ((u : ℝ) : Circ) x)
    (κr := fun L ω => κplane (e.r * L) (r L ω)) (fun L ω => (ae_not_rootP (r L ω)).mono fun p hp => Qplane_lg_wL (e.r * L) (r L ω) hp)
    (fun L ω => Qplane_per (r L ω)) h315 (mass := fun L ω => (n L ω : ℝ) / (e.r * L : ℕ)) hν (ι := Empty)
    (aux := fun i _ _ => i.elim) (fun i => i.elim) (fun i => i.elim) (fun φ ω hφ hm _ => ?_)
  let m : ℕ → Measure Cyl := fun k => rootM (e.r * φ k) (cylP ∘ r (φ k) (ω k))
  haveI hfin : ∀ k, IsFiniteMeasure (m k) := fun k => inferInstance
  have h1 : ∀ k, (m k).map reflCyl = m k := fun k => by
    obtain ⟨σ, hσ⟩ := hr (φ k) (ω k)
    exact rootM_refl _ _ hσ
  have h2 : Tendsto (fun k => (m k).real univ) atTop (𝓝 (nuE ⊤ α b z)) := hm.congr fun k => (rootM_univ _ _).symm
  obtain ⟨ψ, m₀, hm₀, hψ, h3, h4, h5, h6⟩ := comp_plane h1 h2
  refine ⟨ψ, fun x u => VC m₀ ((u : ℝ) : Circ) x, hψ, ae_cover h6, fun h7 => ?_⟩
  have hD : ∀ r, 1 ≤ r → DRow α (hE ⊤ α b z) m₀ r := fun r h1 =>
    DRow_of_ED hL hreg h1 le_top (ED_zero hL C hreg (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).1)
      (fun r h1 => ae_of_all _ fun x => (hpos r h1 le_top x).2) (V := fun x s => VP m₀ s x)
      (h7.mono fun p hp => ⟨_, _, _, _, hp⟩) (fun x s j => VP_per m₀ j rfl x) (VC_meas₂ m₀) r h1)
  have h8 := strings_of_rows hL C hD h4 h5.le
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

/-- **Theorem A(i) at irrational angles, from (3.15).**  Let 0 < α ≤ 1/2 be irrational, Δ = cos πα.  Let z ≤ 0 satisfy
P_z(b,z) = ν - 1/2 (`field_irrational`), let ρ_j be the equilibrium densities of (4.22) at (b,z), and let I_{D_j} be the functions of
(3.16), (4.28) (`exists_I`).  Let the rM roots, on the cylinder with its two ends, be invariant under conjugation, let their number
divided by rL converge to ν in probability, and let (3.15) hold for the fused eigenvalues with the edge factors (eq:edge) at
the lengths D_j of all rows.  Then Σ_j u_j ∫ρ_j = ν, and in probability μ_L = (rL)⁻¹ Σ_i δ_{w_i} converges weakly on the cylinder with
its two ends to Σ_j Σ_{k=1}^{u_j} (x ↦ x + iθ_{j,k})_*(ρ_j dx) with the angles θ_{j,k} = -π(1-σ_jA_j) + (2k-1)πα of Definition 1.1;
no mass escapes to the ends. -/
theorem thmA_irrational (h0 : 0 < α) (h : α ≤ 1/2) (hi : Irrational α) {b z ν : ℝ} (hz : z ≤ 0)
    (hd : HasDerivAt (fun z => Pr α b z) (ν - 1/2) z) {I : ℕ → ℝ → ℝ → ℝ}
    (hI : ∀ j, 1 ≤ j → InnerProductSpace.HarmonicOnNhd (fun w : ℂ => I j w.re w.im) {w | |w.im| < π * (row α j).c})
    (hI0 : ∀ j, 1 ≤ j → ∀ x, I j x 0 = 0)
    (hId : ∀ j, 1 ≤ j → ∀ x, HasDerivAt (I j x) (π * XDf α (fun i => (hole α b z i).fn) j x) 0) (e : Ends)
    {n : ∀ L, Ω L → ℕ} (r : ∀ L ω, Fin (n L ω) → ℂ ⊕ Bool)
    (hr : ∀ L ω, ∃ σ : Equiv.Perm (Fin (n L ω)), ∀ i, cylP (r L ω (σ i)) = reflCyl (cylP (r L ω i)))
    (hν : ∀ ε : ℝ, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |(n L ω : ℝ) / (e.r * L : ℕ) - ν|}) atTop (𝓝 0))
    (h315 : LimitABp ⊤ α I P (fun L => ((e.r * L : ℕ) : ℝ)) fun L ω =>
      fused (e.h Complex.sinh Complex.cosh ((π*α : ℝ) * Complex.I) L) (Qplane (r L ω)) (π*α)) :
    HasSum (fun j => ((row α (j+1)).u : ℝ) * ∫ x, rhoE ⊤ α b z (j+1) x) ν ∧
    (∀ i : Bool, ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)) {Sum.inr i} = 0) ∧
    ((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl)).real univ = ν ∧
    ∀ (f : C(OnePoint ℂ, ℝ)) {ε : ℝ}, 0 < ε → Tendsto (fun L => P L {ω | ε ≤ |∫ q, f (zeta q) ∂(rootM (e.r * L) (cylP ∘ r L ω)) -
      ∫ q, f (zeta q) ∂((Plane.target α ⊤ (rhoE ⊤ α b z) (tauE ⊤ α b z)).map fun p => (Sum.inl (p.2, p.1) : Cyl))|}) atTop (𝓝 0) := by
  have hL := inf_of_irrational h0 h hi
  have e1 := nuE_field hL b hz hd
  have hm : Measurable fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl) := measurable_inl.comp measurable_swap
  have C := eqComp hL b z
  refine ⟨?_, fun i => ?_, ?_, fun f ε hε => roots_irrational P hL b z hI hI0 hId e r hr (by rw [e1]; exact hν) h315 f hε⟩
  · have h1 := C.hasSum_nu hL
    rwa [← e1]
  · have hs : MeasurableSet ({Sum.inr i} : Set Cyl) := by
      rw [← image_singleton]; exact measurableSet_inr_image.2 (measurableSet_singleton _)
    rw [Measure.map_apply hm hs]
    have : (fun p : ℝ × Circ => (Sum.inl (p.2, p.1) : Cyl)) ⁻¹' {Sum.inr i} = ∅ := by
      ext p; simp
    rw [this, measure_empty]
  · rw [measureReal_def, Measure.map_apply hm MeasurableSet.univ, preimage_univ, ← measureReal_def, target_real hL C]
    exact e1

end Roots

#print axioms roots_irrational
#print axioms thmA_irrational
end XXZ.AnnalsGibbs.TBA.Ang
end
