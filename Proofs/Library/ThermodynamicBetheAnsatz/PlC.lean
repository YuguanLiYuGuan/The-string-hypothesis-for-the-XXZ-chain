import AnnalsGibbs.ClaudeTBARootsC
import AnnalsGibbs.ClaudeTBAModes

/-!
Section 5.1 for Δ < 1 (09_segments.tex), φ(w) = sinh(w/2): the Baxter polynomial, its potential (5.1) and the
compactness of the root measures.

The rapidity w = x + iθ has x ∈ ℝ, θ ∈ ℝ/2πℤ and the two ends Re w = ±∞.  It is a point of the cylinder with its two ends
in the coordinates (θ, x).  A root is given by a lift w_i ∈ ℂ or is one of the ends, which record the losses of degree; its
factor is sinh((w-w_i)/2) or e^{∓w/2}, and the kernel has the limits ∓Re w/2.  In the coordinate ζ = e^{-x+iθ} of the sphere
the complex conjugation x + iθ ↦ x - iθ of the roots is ζ ↦ ζ̄; it fixes the ends.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Lim
open Seg Axis
open Ang (reflCyl meas_reflCyl UCirc_neg)
open scoped LogQuad

/-! ### The Baxter polynomial -/

/-- The point of the cylinder with its ends given by a lift, in the coordinates (Im, Re), or by an end (true is Re = +∞). -/
def cylP : ℂ ⊕ Bool → Cyl := Sum.elim (fun w' => .inl (((w'.im : ℝ) : Circ), w'.re)) .inr

/-- The factor sinh((w-w_i)/2), or e^{-w/2} for the end Re w_i = +∞ and e^{w/2} for the end Re w_i = -∞. -/
def facP (w : ℂ) : ℂ ⊕ Bool → ℂ :=
  Sum.elim (fun w' => Complex.sinh ((w - w') / 2)) fun b => Complex.exp (cond b (-1) 1 * (w / 2))

/-- The Baxter polynomial for φ(w) = sinh(w/2) with the given roots. -/
def Qplane {n : ℕ} (r : Fin n → ℂ ⊕ Bool) (w : ℂ) : ℂ := ∏ i, facP w (r i)

/-- The constant between N⁻¹ log|Q| and V. -/
def κplane (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) : ℝ :=
  (N:ℝ)⁻¹ * ∑ i, Sum.elim (fun w' : ℂ => |w'.re| / 2 - Real.log 2) (fun _ => 0) (r i)

/-- log|sinh((x+iu)/2)| on the cylinder. -/
theorem log_sinh (x u : ℝ) : Real.log ‖Complex.sinh ((x + u * Complex.I) / 2)‖ = UCirc (u : Circ) x := by
  have h1 : Complex.sinh ((x + u * Complex.I) / 2) * Complex.I = Complex.sin ((((-u : ℝ) : ℂ) + x * Complex.I) / 2) := by
    rw [← Complex.sin_mul_I]
    congr 1
    push_cast
    linear_combination (u / 2 : ℂ) * Complex.I_mul_I
  have h2 := congrArg norm h1
  rw [norm_mul, Complex.norm_I, mul_one] at h2
  rw [h2, ← UCirc_neg, ← AddCircle.coe_neg, UCirc_coe]
  rfl

theorem facP_log {x u : ℝ} {c : ℂ ⊕ Bool} (h : x ≠ Sum.elim Complex.re (fun _ => x + 1) c) :
    facP (x + u * Complex.I) c ≠ 0 ∧ Real.log ‖facP (x + u * Complex.I) c‖ =
      kerCyl (u : Circ) x (cylP c) + Sum.elim (fun w' : ℂ => |w'.re| / 2 - Real.log 2) (fun _ => 0) c := by
  rcases c with w' | b
  · have e : facP (x + u * Complex.I) (.inl w') =
        Complex.sinh ((((x - w'.re : ℝ) : ℂ) + ((u - w'.im : ℝ) : ℂ) * Complex.I) / 2) := by
      change Complex.sinh _ = _
      congr 2
      apply Complex.ext <;> simp
    rw [e]
    constructor
    · have h1 : (x - w'.re) / 2 ≠ 0 := div_ne_zero (sub_ne_zero.2 h) two_ne_zero
      have h2 := Raw.abs_sinh_le ((x - w'.re) / 2) ((u - w'.im) / 2)
      rw [← norm_pos_iff]
      refine (abs_pos.2 (Real.sinh_ne_zero.2 h1)).trans_le (h2.trans_eq ?_)
      congr 2
      push_cast; ring
    · rw [log_sinh, AddCircle.coe_sub]
      exact (sub_add_cancel _ _).symm
  · refine ⟨Complex.exp_ne_zero _, ?_⟩
    change Real.log ‖Complex.exp _‖ = _
    rw [Complex.norm_exp, Real.log_exp]
    cases b
    · change _ = x / 2 + 0
      simp
    · change _ = -x / 2 + 0
      simp [neg_div]

/-- (5.1): away from the lines Re w = Re w_i the potential of μ_L = N⁻¹ Σ_i δ_{w_i} is N⁻¹ log|Q| up to a constant. -/
theorem Qplane_lg (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {x u : ℝ}
    (h : ∀ i, x ≠ Sum.elim Complex.re (fun _ => x + 1) (r i)) :
    Qplane r (x + u * Complex.I) ≠ 0 ∧
      Seg.lg N (Qplane r (x + u * Complex.I)) = VC (rootM N (cylP ∘ r)) (u : Circ) x + κplane N r := by
  have h0 := fun i => facP_log (u := u) (h i)
  refine ⟨Finset.prod_ne_zero_iff.2 fun i _ => (h0 i).1, ?_⟩
  unfold Qplane
  rw [lg_prod _ _ _ fun i _ => (h0 i).1]
  unfold VC κplane
  rw [integral_rootM N _ (meas_kerCyl _ _), ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (h0 i).2

theorem Qplane_lg_wL (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {x u : ℝ}
    (h : ∀ i, x ≠ Sum.elim Complex.re (fun _ => x + 1) (r i)) :
    Qplane r (wL (x, u)) ≠ 0 ∧
      Seg.lg N (Qplane r (wL (x, u))) = VC (rootM N (cylP ∘ r)) (u : Circ) x + κplane N r :=
  Qplane_lg N r h

/-- Almost every point x + iu is off the lines Re w = Re w_i. -/
theorem ae_not_rootP {n : ℕ} (r : Fin n → ℂ ⊕ Bool) :
    ∀ᵐ p : ℝ × ℝ, ∀ i, p.1 ≠ Sum.elim Complex.re (fun _ => p.1 + 1) (r i) := by
  refine ae_all_iff.2 fun i => ?_
  rcases r i with w' | b
  · exact Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume w'.re)
  · exact ae_of_all _ fun p => (lt_add_one p.1).ne

/-! ### Measurability of the potential -/

/-- The kernel is measurable in both variables. -/
theorem kerCyl_meas : Measurable fun s : (Circ × ℝ) × Cyl => kerCyl s.1.1 s.1.2 s.2 := by
  refine (MeasurableEquiv.prodSumDistrib (Circ × ℝ) (Circ × ℝ) Bool).symm.measurable_comp_iff.1 ?_
  refine measurable_fun_sum Ang.kerCyl_sm (measurable_from_prod_countable_left fun b => ?_)
  cases b
  · exact measurable_snd.div_const 2
  · exact measurable_snd.neg.div_const 2

theorem VC_meas (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable fun q : Circ × ℝ => VC μ q.1 q.2 :=
  meas_pot (k := fun q : Circ × ℝ => kerCyl q.1 q.2) kerCyl_meas μ

/-- The potential at x + i(π+s) is measurable in (x,s). -/
theorem VC_meas₂ (μ : Measure Cyl) [IsFiniteMeasure μ] : Measurable fun p : ℝ × ℝ => VC μ ((π + p.2 : ℝ) : Circ) p.1 := by
  have h1 : Measurable fun p : ℝ × ℝ => ((π + p.2 : ℝ) : Circ) :=
    (AddCircle.continuous_mk' (2*π)).measurable.comp (measurable_const.add measurable_snd)
  have h2 := (VC_meas μ).comp (h1.prodMk measurable_fst)
  exact h2

/-! ### Complex conjugation -/

/-- x + iθ ↦ x - iθ in the coordinate ζ = e^{-x+iθ} is ζ ↦ ζ̄. -/
theorem zeta_refl (c : Cyl) : zeta (reflCyl c) = OnePoint.map (starRingEnd ℂ) (zeta c) := by
  rcases c with ⟨θ, x⟩ | b
  · change ((zC (-θ) x : ℂ) : OnePoint ℂ) = ((starRingEnd ℂ (zC θ x) : ℂ) : OnePoint ℂ)
    congr 1
    unfold zC
    rw [map_mul, Complex.conj_ofReal, AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  · cases b
    · rfl
    · change ((0:ℂ) : OnePoint ℂ) = ((starRingEnd ℂ 0 : ℂ) : OnePoint ℂ)
      rw [map_zero]

/-- The real structure V(x+iθ) = V(x-iθ). -/
theorem VC_refl {μ : Measure Cyl} (hμ : μ.map reflCyl = μ) (θ : Circ) (x : ℝ) : VC μ (-θ) x = VC μ θ x := by
  unfold VC
  conv_lhs => rw [← hμ]
  rw [integral_map meas_reflCyl.aemeasurable (meas_kerCyl (-θ) x).aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun c => ?_)
  rcases c with ⟨θ', v⟩ | b
  · change UCirc (-θ - -θ') (x - v) - (|v| / 2 - Real.log 2) = UCirc (θ - θ') (x - v) - (|v| / 2 - Real.log 2)
    rw [show -θ - -θ' = -(θ - θ') by abel, UCirc_neg]
  · cases b <;> rfl

/-- The measure of a family of roots that is closed under complex conjugation, with multiplicities. -/
theorem rootM_refl (N : ℕ) {n : ℕ} (r : Fin n → ℂ ⊕ Bool) {σ : Equiv.Perm (Fin n)}
    (hσ : ∀ i, cylP (r (σ i)) = reflCyl (cylP (r i))) :
    (rootM N (cylP ∘ r)).map reflCyl = rootM N (cylP ∘ r) := by
  rw [rootM_map _ _ meas_reflCyl, ← rootM_perm N (cylP ∘ r) σ]
  congr 1
  exact (funext fun i => hσ i).symm

/-! ### Compactness -/

section Sym
variable {J : Cyl → Cyl} {S : OnePoint ℂ → OnePoint ℂ}

/-- A weak limit of measures on the cylinder, invariant under a symmetry that is continuous on the sphere if they are. -/
theorem sym_limit (hJ : Measurable J) (hS : Continuous S) (hz : ∀ c, zeta (J c) = S (zeta c))
    {m : ℕ → Measure Cyl} [∀ L, IsFiniteMeasure (m L)] {π₀ : FiniteMeasure (OnePoint ℂ)}
    (h : Tendsto (fun L => sph (m L)) atTop (𝓝 π₀)) (hm : ∀ L, (m L).map J = m L) :
    ∃ (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), sph m₀ = π₀ ∧ m₀.map J = m₀ := by
  refine ⟨(π₀ : Measure (OnePoint ℂ)).map zinv, inferInstance, ?_, ?_⟩
  · apply Subtype.ext
    change ((π₀ : Measure (OnePoint ℂ)).map zinv).map zeta = _
    rw [Measure.map_map zeta_meas zinv_meas, show zeta ∘ zinv = id from funext zeta_zinv, Measure.map_id]
    rfl
  · have h1 := inv_lim hS h fun L => by
      change ((m L).map zeta).map S = (m L).map zeta
      rw [Measure.map_map hS.measurable zeta_meas, show S ∘ zeta = zeta ∘ J from (funext hz).symm,
        ← Measure.map_map zeta_meas hJ, hm L]
    have h2 : J ∘ zinv = zinv ∘ S := by
      ext p
      rw [Function.comp_apply, Function.comp_apply, ← zinv_zeta (J (zinv p)), hz, zeta_zinv]
    rw [Measure.map_map hJ zinv_meas, h2, ← Measure.map_map zinv_meas hS.measurable, h1]

/-- A bounded sequence of measures on the cylinder invariant under such a symmetry has a subsequence that converges weakly
on the cylinder with its two ends and whose potentials converge almost everywhere. -/
theorem comp_sym (hJ : Measurable J) (hS : Continuous S) (hz : ∀ c, zeta (J c) = S (zeta c))
    {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] (hc : ∀ k, (m k).map J = m k)
    {ν : ℝ} (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) :
    ∃ (ψ : ℕ → ℕ) (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), StrictMono ψ ∧
      Tendsto (fun k => sph (m (ψ k))) atTop (𝓝 (sph m₀)) ∧ m₀.map J = m₀ ∧ m₀.real univ = ν ∧
      ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
        Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := by
  obtain ⟨C, hC⟩ := hm.bddAbove_range
  have hu : ∀ (ρ : Measure Cyl) [IsFiniteMeasure ρ], (((sph ρ).mass : NNReal) : ℝ) = ρ.real univ := fun ρ _ => by
    rw [measureReal_def, ← sph_univ, ← FiniteMeasure.ennreal_mass]; rfl
  have h1 : ∀ k, (sph (m k)).mass ≤ C.toNNReal := fun k => by
    rw [← NNReal.coe_le_coe, hu]
    exact (hC (mem_range_self k)).trans (Real.le_coe_toNNReal C)
  obtain ⟨φ, π₀, hφ, h2⟩ := seq_compact h1
  obtain ⟨m₀, hm₀, h3, h4⟩ := sym_limit hJ hS hz (m := fun k => m (φ k)) h2 fun k => hc _
  have h2' : Tendsto (fun k => sph (m (φ k))) atTop (𝓝 (sph m₀)) := by rw [h3]; exact h2
  obtain ⟨ψ, hψ, h5⟩ := ae_subseq (lam := fun i : ℕ => boxC i) (g := fun k (q : Circ × ℝ) => VC (m (φ k)) q.1 q.2)
    (g₀ := fun q : Circ × ℝ => VC m₀ q.1 q.2) (fun k => VC_meas _) (VC_meas _) fun i => pot_circ h2' (i:ℝ)
  refine ⟨φ ∘ ψ, m₀, hm₀, hφ.comp hψ, h2'.comp hψ.tendsto_atTop, h4, ?_, ?_⟩
  · have h6 : Tendsto (fun k => (m (φ k)).real univ) atTop (𝓝 (m₀.real univ)) := by
      have h7 := NNReal.tendsto_coe.2 h2'.mass
      rw [hu m₀] at h7
      exact h7.congr fun k => hu _
    exact tendsto_nhds_unique h6 (hm.comp hφ.tendsto_atTop)
  · have h6 : ∀ i : ℕ, ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
        q ∈ (univ ×ˢ Icc (-(i:ℝ)) i : Set (Circ × ℝ)) →
          Tendsto (fun k => VC (m (φ (ψ k))) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) := fun i => by
      have h7 := h5 i
      rw [boxC_eq] at h7
      exact (ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Icc)).1 h7
    filter_upwards [ae_all_iff.2 h6] with q hq
    obtain ⟨i, hi⟩ := exists_nat_ge |q.2|
    exact hq i ⟨mem_univ _, abs_le.1 hi⟩

end Sym

/-- **Compactness for Δ < 1.**  A bounded sequence of measures on the cylinder invariant under x + iθ ↦ x - iθ has a
subsequence that converges weakly on the cylinder with its two ends and whose potentials converge almost everywhere. -/
theorem comp_plane {m : ℕ → Measure Cyl} [∀ k, IsFiniteMeasure (m k)] (hc : ∀ k, (m k).map reflCyl = m k)
    {ν : ℝ} (hm : Tendsto (fun k => (m k).real univ) atTop (𝓝 ν)) :
    ∃ (ψ : ℕ → ℕ) (m₀ : Measure Cyl) (_ : IsFiniteMeasure m₀), StrictMono ψ ∧
      Tendsto (fun k => sph (m (ψ k))) atTop (𝓝 (sph m₀)) ∧ m₀.map reflCyl = m₀ ∧ m₀.real univ = ν ∧
      ∀ᵐ q ∂((volume : Measure Circ).prod (volume : Measure ℝ)),
        Tendsto (fun k => VC (m (ψ k)) q.1 q.2) atTop (𝓝 (VC m₀ q.1 q.2)) :=
  comp_sym meas_reflCyl conj_cont zeta_refl hc hm

#print axioms Qplane_lg
#print axioms ae_not_rootP
#print axioms VC_meas₂
#print axioms VC_refl
#print axioms rootM_refl
#print axioms comp_plane

end XXZ.AnnalsGibbs.TBA.Lim
