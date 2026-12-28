import ANU.Section7
import AnnalsGibbs.ClaudeTBABareE
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Norm convergence in Theorem 7.1. Use the absolute bounds on one
row and the pointwise series to identify the limit as an element of Lp.
The potential itself need not belong to L∞ uniformly in the row index. -/

namespace XXZ.ANU.Section7

open Filter MeasureTheory XXZ.AnnalsGibbs.TBA
open scoped Topology Real ENNReal

variable {X ι : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Representatives of the summands and the sum in the same Banach
space, with summable norms. -/
def AbsoluteLp (μ : Measure X) (p : ℝ≥0∞) [Fact (1 ≤ p)] (f : ι → X → ℝ) (g : X → ℝ) : Prop :=
  ∃ (F : ι → Lp ℝ p μ) (G : Lp ℝ p μ),
    (∀ j, ⇑(F j) =ᵐ[μ] f j) ∧ ⇑G =ᵐ[μ] g ∧
    (Summable fun j => ‖F j‖) ∧ HasSum F G

section Series

variable [Countable ι] {f : ι → X → ℝ} {g : X → ℝ}

private theorem absolute_of_norms {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (h : ∀ i, MemLp (f i) p μ)
    (hn : Summable fun i => ‖(h i).toLp (f i)‖)
    (hx : ∀ x, HasSum (fun i => f i x) (g x)) : AbsoluteLp μ p f g := by
  let F := fun i => (h i).toLp (f i)
  obtain ⟨G, hG⟩ := Summable.of_norm (f := F) hn
  refine ⟨F, G, fun i => (h i).coeFn_toLp, ?_, hn, hG⟩
  have ht : Tendsto (fun s : Finset ι => ∑ i ∈ s, F i) atTop (𝓝 G) := hG
  obtain ⟨s, hs, ha⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae'
  have hF : ∀ᵐ x ∂μ, ∀ i, F i x = f i x :=
    ae_all_iff.2 fun i => (h i).coeFn_toLp
  have hS : ∀ᵐ x ∂μ, ∀ n, (∑ i ∈ s n, F i) x = ∑ i ∈ s n, F i x :=
    ae_all_iff.2 fun n => Lp.coeFn_fun_finsetSum (s n) F
  filter_upwards [ha, hF, hS] with x ha' hF' hS'
  have hp : Tendsto (fun t : Finset ι => ∑ i ∈ t, f i x) atTop (𝓝 (g x)) := hx x
  apply tendsto_nhds_unique ha'
  refine (hp.comp hs).congr fun n => ?_
  change ∑ i ∈ s n, f i x = (∑ i ∈ s n, F i) x
  rw [hS']
  exact Finset.sum_congr rfl fun i _ => (hF' i).symm

private theorem absolute_one (h : ∀ i, Integrable (f i) μ)
    (hn : Summable fun i => ∫ x, |f i x| ∂μ)
    (hx : ∀ x, HasSum (fun i => f i x) (g x)) : AbsoluteLp μ 1 f g := by
  let m := fun i => memLp_one_iff_integrable.mpr (h i)
  refine absolute_of_norms m (hn.congr fun i => ?_) hx
  rw [L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [(m i).coeFn_toLp] with x he
  rw [he, Real.norm_eq_abs]

private theorem absolute_top [Nonempty X] (hm : ∀ i, AEStronglyMeasurable (f i) μ)
    (hb : ∃ M : ι → ℝ, Summable M ∧ ∀ i x, |f i x| ≤ M i)
    (hx : ∀ x, HasSum (fun i => f i x) (g x)) : AbsoluteLp μ ∞ f g := by
  obtain ⟨M, hM, hb⟩ := hb
  have he (i : ι) : eLpNorm (f i) ∞ μ ≤ ENNReal.ofReal (M i) := by
    rw [eLpNorm_exponent_top (hm i)]
    exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x => hb i x)
  have h (i : ι) : MemLp (f i) ∞ μ :=
    (he i).trans_lt ENNReal.ofReal_lt_top
  refine absolute_of_norms h (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ hM) hx
  intro i
  rw [Lp.norm_toLp]
  have h0 := (abs_nonneg _).trans (hb i (Classical.arbitrary X))
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he i)).trans_eq (ENNReal.toReal_ofReal h0)

end Series

section Axis

variable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    {ν : Measure Y} [SFinite ν] [ν.IsAddLeftInvariant] [ν.IsNegInvariant]

/-- The sums for a fixed row on the line or the circle, with the bare
term and the field term moved to the right as in the pointwise identities. -/
theorem axis_norm_convergence (M : Model Y ν) (b : ℝ) {z : ℝ} (hz : z ≤ 0)
    {i : ℕ} (hi : 1 ≤ i) :
    let T := M.T z b
    let ρ := Axis.rho (M.l z b) T
    let ℓ := Axis.ell T ρ
    AbsoluteLp ν 1 (fun j : ℕ => conv ν (Axis.Bk M i (j+1)) (ρ (j+1)))
      (fun x => M.a i x - T i x) ∧
    AbsoluteLp ν ∞ (fun j : ℕ => conv ν (Axis.Bk M i (j+1)) (Axis.Rl ℓ (j+1)))
      (fun x => ℓ i x - (4 * π * b * M.g * M.a i x - z * i)) := by
  intro T ρ ℓ
  have h := (axis_scattering M hz b).1
  have e := h.equilibrium
  refine ⟨absolute_one (fun j => Axis.conv_int (Axis.ker_Bk M i (j+1))
    (h.in_class.1 (j+1) (by omega)).2.1) (e.density_abs i hi) (e.density i hi),
    absolute_top ?_ (e.potential_abs i hi) (e.potential i hi)⟩
  intro j
  have hm : AEStronglyMeasurable (Axis.Rl ℓ (j+1)) ν :=
    continuous_soft.comp_aestronglyMeasurable (h.in_class.2.meas (j+1) (by omega)).neg
  have hp : AEStronglyMeasurable (fun p : Y × Y =>
      Axis.Bk M i (j+1) (p.1 - p.2) * Axis.Rl ℓ (j+1) p.2) (ν.prod ν) :=
    (((Axis.ker_Bk M i (j+1)).cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      hm.comp_snd
  rw [funext (Axis.conv_swap (μ := ν) (Axis.Bk M i (j+1)) (Axis.Rl ℓ (j+1)))]
  exact hp.integral_prod_right'

end Axis

section Plane

open XXZ.AnnalsGibbs.TBA.Plane XXZ.AnnalsGibbs.TBA.Plane.Species

variable {α z : ℝ} {N : ℕ∞}

private theorem kernel_ci (hL : IsLen α N) (i j : Sp N) : CI (B α i j) := by
  have hi := data hL i (idx_mem i.2)
  have hj := data hL j (idx_mem j.2)
  rcases le_total (j.1.wid α) (i.1.wid α) with h | h
  · exact ci_B hi hj h
  · rw [funext (B_symm α i j)]
    exact ci_B hj hi h

private theorem response_bm (hL : IsLen α N) (b z : ℝ) (j : Sp N) :
    BM (RS N α b z j) := by
  obtain ⟨j, hj⟩ := j
  cases j with
  | U j =>
    rw [RS_U hL b z hj.1 hj.2]
    exact bm_RU N α b z j
  | V j =>
    rw [RS_V hL b z hj.1 hj.2]
    exact bm_RV α b z j

/-- Absolute integrability of each of the three integrands, including
at the terminal species. This rules out divergent integrals individually. -/
theorem plane_integrals (hL : IsLen α N) (b : ℝ) (hz : z ≤ 0) (i j : Sp N) (x : ℝ) :
    Integrable (fun y => B α i j (x-y) * rS N α b z j y) ∧
    Integrable (fun y => B α i j (x-y) * RS N α b z j y) ∧
    Integrable (fun y => j.1.a α y * RS N α b z j y) := by
  have hj := data hL j (idx_mem j.2)
  have ha : CI (j.1.a α) := by
    rw [funext (a_eq j.1)]
    exact (den_KK hj.wid_pos hj.wid_lt).ci.smul _
  have hr := (plane_scattering hL hz b).1.in_class.1 j
  have hR := response_bm hL b z j
  exact ⟨LL.int_ci (kernel_ci hL i j) (LL.of_int hr.2) x,
    mul_bdd_int (int_refl (int_B hL i j) x) hR, mul_bdd_int ha.int hR⟩

/-- The series of species contributions converges in L¹ and L∞ to
the classes of the displayed right sides, for finite and infinite tables. -/
theorem plane_norm_convergence (hL : IsLen α N) (b : ℝ) (hz : z ≤ 0) (i : Sp N) :
    AbsoluteLp volume 1 (fun j : Sp N => Plane.conv (B α i j) (rS N α b z j))
      (fun x => i.1.a α x - i.1.sg α * TS α b z i x) ∧
    AbsoluteLp volume ∞ (fun j : Sp N => fun x =>
        j.1.sg α * Plane.conv (B α i j) (RS N α b z j) x)
      (fun x => ellS N α b z i x + z * i.1.len α - ampl α b * i.1.a α x) := by
  have h := (plane_scattering hL hz b).1
  refine ⟨absolute_one (fun j => (conv_L1_le (int_B hL i j) (h.in_class.1 j).2).1)
    (absD hL b z i) (coupledD hL b z i),
    absolute_top ?_ (absL hL b z i) (coupledL hL b hz i)⟩
  intro j
  have hp : AEStronglyMeasurable (fun p : ℝ × ℝ =>
      B α i j (p.1 - p.2) * RS N α b z j p.2) (volume.prod volume) :=
    (((kernel_ci hL i j).cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable).mul
      (response_bm hL b z j).meas.aestronglyMeasurable.comp_snd
  exact hp.integral_prod_right'.const_mul _

end Plane

#print axioms AbsoluteLp
#print axioms axis_norm_convergence
#print axioms plane_integrals
#print axioms plane_norm_convergence

end XXZ.ANU.Section7
