import AnnalsGibbs.ClaudeTBAUniq
import AnnalsGibbs.ClaudeTBAHeights

/-!
Section 5.2: the difference V(·+iu₁) - V(·+iu₂) of the potential of a finite measure m on X × ℝ is
integrable in x, and its transform is π(Λ_k(u₁) - Λ_k(u₂)), if no mass of m lies at the heights u₁, u₂.
This follows from ∂_u 𝓗(x,u) = π a_u(x) and Fubini.
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real

namespace XXZ.AnnalsGibbs.TBA.Axis

variable {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [SFinite μ] [μ.IsAddLeftInvariant] [μ.IsNegInvariant]

namespace Heights
variable {M : Model X μ} {Γ : Chars X μ} (h : Heights M Γ)

/-- Joint continuity of a_u(x) and 𝓗(x,u) for u > 0, and a_u ≥ 0. -/
structure Joint : Prop where
  A_cont : ContinuousOn (fun p : X × ℝ => h.A p.2 p.1) (univ ×ˢ Ioi 0)
  A_nonneg : ∀ {Y : ℝ}, 0 < Y → ∀ x, 0 ≤ h.A Y x
  U_cont : ContinuousOn (fun p : X × ℝ => h.U p.1 p.2) (univ ×ˢ Ioi 0)

theorem mass_A {Y : ℝ} (hY : 0 < Y) : ∫ x, h.A Y x ∂μ = 1 := by
  have h1 := h.A_tr hY 0
  unfold Chars.tr at h1
  simp only [Γ.c_zero, one_mul, Γ.τ_zero, mul_zero, neg_zero, Real.exp_zero, Complex.ofReal_one] at h1
  rw [integral_complex_ofReal] at h1
  exact_mod_cast h1

variable {h}

theorem A_prod (J : h.Joint) {r r' : ℝ} (hr' : 0 < r') :
    Integrable (fun p : X × ℝ => h.A p.2 p.1) (μ.prod (volume.restrict (Ioc r' r))) := by
  have hms : (μ.prod (volume.restrict (Ioc r' r))) = (μ.prod volume).restrict (univ ×ˢ Ioc r' r) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable (fun p : X × ℝ => h.A p.2 p.1)
      (μ.prod (volume.restrict (Ioc r' r))) := by
    rw [hms]
    have hsub : (univ : Set X) ×ˢ Ioc r' r ⊆ univ ×ˢ Ioi 0 :=
      Set.prod_mono Subset.rfl (fun s (hs : s ∈ Ioc r' r) => hr'.trans hs.1)
    exact (J.A_cont.mono hsub).aestronglyMeasurable
      (MeasurableSet.univ.prod measurableSet_Ioc)
  refine (integrable_prod_iff' hmeas).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact (h.A_reg (hr'.trans hs.1)).int
  · have h1 : Integrable (fun _ : ℝ => (1:ℝ)) (volume.restrict (Ioc r' r)) := integrable_const _
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [← h.mass_A (hr'.trans hs.1)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    exact (Real.norm_of_nonneg (J.A_nonneg (hr'.trans hs.1) x)).symm

theorem D_eq (J : h.Joint) {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) (x : X) :
    h.U x r - h.U x r' = ∫ s in Ioc r' r, π * h.A s x := by
  have hc : ContinuousOn (fun s => π * h.A s x) (uIcc r' r) := by
    refine continuousOn_const.mul ?_
    refine J.A_cont.comp (f := fun s : ℝ => ((x, s) : X × ℝ)) (by fun_prop) fun s hs => ?_
    rw [uIcc_of_le hrr] at hs
    exact ⟨mem_univ _, hr'.trans_le hs.1⟩
  rw [← intervalIntegral.integral_of_le hrr]
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => h.U_deriv x ?_)
    hc.intervalIntegrable).symm
  rw [uIcc_of_le hrr] at hs
  exact hr'.trans_le hs.1

theorem D_le (J : h.Joint) {r r' : ℝ} (hr' : 0 < r') (hrr : r' ≤ r) :
    Integrable (fun x => h.U x r - h.U x r') μ ∧ ∀ k, Γ.tr (fun x => h.U x r - h.U x r') k =
      ((π * (Fr (Γ.τ k) r - Fr (Γ.τ k) r') : ℝ) : ℂ) := by
  have hi := (A_prod J (r := r) hr').const_mul π
  have e : (fun x => h.U x r - h.U x r') = fun x => ∫ s in Ioc r' r, π * h.A s x :=
    funext (D_eq J hr' hrr)
  refine ⟨by rw [e]; exact hi.integral_prod_left, fun k => ?_⟩
  have hc : Integrable (Function.uncurry fun (x : X) (s : ℝ) => Γ.c k x * ((π * h.A s x : ℝ) : ℂ))
      (μ.prod (volume.restrict (Ioc r' r))) :=
    hi.ofReal.bdd_mul (c := 1) ((Γ.cont k).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => (Γ.norm k p.1).le)
  have h1 : Γ.tr (fun x => h.U x r - h.U x r') k =
      ∫ x, (∫ s in Ioc r' r, Γ.c k x * ((π * h.A s x : ℝ) : ℂ)) ∂μ := by
    unfold Chars.tr
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Γ.c k x * ((h.U x r - h.U x r' : ℝ) : ℂ) =
      ∫ s in Ioc r' r, Γ.c k x * ((π * h.A s x : ℝ) : ℂ)
    refine Eq.trans ?_ (integral_const_mul (Γ.c k x) (fun s => ((π * h.A s x : ℝ) : ℂ))).symm
    rw [D_eq J hr' hrr]
    congr 1
    exact integral_complex_ofReal.symm
  have h2 : ∫ s in Ioc r' r, ∫ x, Γ.c k x * ((π * h.A s x : ℝ) : ℂ) ∂μ =
      ∫ s in Ioc r' r, ((π * Real.exp (-(Γ.τ k * s)) : ℝ) : ℂ) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have h3 := h.A_tr (hr'.trans hs.1) k
    have h4 := Γ.tr_smul π (h.A s) k
    rw [h3] at h4
    refine h4.trans ?_
    rw [mul_comm s]; push_cast; rfl
  rw [h1, integral_integral_swap hc, h2, integral_complex_ofReal, integral_const_mul, Fr_sub,
    intervalIntegral.integral_of_le hrr]

/-- 𝓗(·,r) - 𝓗(·,r') is integrable with transform π ∫_{r'}^r e^{-τs} ds. -/
theorem D_tr (J : h.Joint) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    Integrable (fun x => h.U x r - h.U x r') μ ∧ ∀ k, Γ.tr (fun x => h.U x r - h.U x r') k =
      ((π * (Fr (Γ.τ k) r - Fr (Γ.τ k) r') : ℝ) : ℂ) := by
  rcases le_total r' r with hrr | hrr
  · exact D_le J hr' hrr
  · obtain ⟨h1, h2⟩ := D_le J hr hrr
    have e : (fun x => h.U x r - h.U x r') = fun x => (-1) * (h.U x r' - h.U x r) := by
      funext x; ring
    refine ⟨by rw [e]; exact h1.const_mul _, fun k => ?_⟩
    rw [e, Γ.tr_smul, h2]
    push_cast; ring

theorem D_abs (J : h.Joint) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    ∫ x, |h.U x r - h.U x r'| ∂μ = π * |r - r'| := by
  have key : ∀ {r r' : ℝ}, 0 < r' → r' ≤ r → ∫ x, |h.U x r - h.U x r'| ∂μ = π * (r - r') := by
    intro r r' hr' hrr
    have h1 := (D_le J hr' hrr).2 0
    unfold Chars.tr at h1
    simp only [Γ.c_zero, one_mul, Γ.τ_zero, Fr_zero] at h1
    rw [integral_complex_ofReal] at h1
    rw [← Complex.ofReal_injective h1]
    refine integral_congr_ae (Eventually.of_forall fun x => abs_of_nonneg ?_)
    rw [D_eq J hr' hrr]
    refine setIntegral_nonneg measurableSet_Ioc fun s hs => ?_
    exact mul_nonneg Real.pi_pos.le (J.A_nonneg (hr'.trans hs.1) x)
  rcases le_total r' r with hrr | hrr
  · rw [key hr' hrr, abs_of_nonneg (sub_nonneg.2 hrr)]
  · rw [abs_sub_comm r r', abs_of_nonneg (sub_nonneg.2 hrr), ← key hr hrr]
    refine integral_congr_ae (Eventually.of_forall fun x => abs_sub_comm _ _)

section Measure
variable (h) (m : Measure (X × ℝ)) [IsFiniteMeasure m]

/-- 𝓗(x-x',u₁-v) - 𝓗(x-x',u₂-v), with 𝓗 even in the height. -/
def Phi (u₁ u₂ : ℝ) (x : X) (p : X × ℝ) : ℝ := h.U (x - p.1) |u₁ - p.2| - h.U (x - p.1) |u₂ - p.2|

/-- The difference of the potentials of m at the heights u₁ and u₂. -/
def W (u₁ u₂ : ℝ) (x : X) : ℝ := ∫ p, h.Phi u₁ u₂ x p ∂m

variable {h m}

theorem Phi_meas (J : h.Joint) {u₁ u₂ : ℝ} (h1 : ∀ᵐ p ∂m, p.2 ≠ u₁) (h2 : ∀ᵐ p ∂m, p.2 ≠ u₂) :
    AEStronglyMeasurable (Function.uncurry (h.Phi u₁ u₂)) (μ.prod m) := by
  set S : Set (X × (X × ℝ)) := {q | q.2.2 ≠ u₁ ∧ q.2.2 ≠ u₂} with hS
  have hSo : IsOpen S := by
    have h3 : Continuous fun q : X × (X × ℝ) => q.2.2 := by fun_prop
    exact (isOpen_ne_fun h3 continuous_const).inter (isOpen_ne_fun h3 continuous_const)
  have hm : ∀ᵐ q ∂(μ.prod m), q ∈ S := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hSo.measurableSet).2 (Eventually.of_forall fun x => ?_)
    filter_upwards [h1, h2] with p hp1 hp2
    exact ⟨hp1, hp2⟩
  have hc : ContinuousOn (Function.uncurry (h.Phi u₁ u₂)) S := by
    refine ContinuousOn.sub ?_ ?_
    · refine J.U_cont.comp (f := fun q : X × (X × ℝ) => (q.1 - q.2.1, |u₁ - q.2.2|))
        (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨mem_univ _, ?_⟩
      exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hq.1))
    · refine J.U_cont.comp (f := fun q : X × (X × ℝ) => (q.1 - q.2.1, |u₂ - q.2.2|))
        (Continuous.continuousOn (by fun_prop)) fun q hq => ⟨mem_univ _, ?_⟩
      exact abs_pos.2 (sub_ne_zero.2 (Ne.symm hq.2))
  have h3 := hc.aestronglyMeasurable (μ := μ.prod m) hSo.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem hm] at h3

theorem Phi_int (J : h.Joint) {u₁ u₂ : ℝ} (h1 : ∀ᵐ p ∂m, p.2 ≠ u₁) (h2 : ∀ᵐ p ∂m, p.2 ≠ u₂) :
    Integrable (Function.uncurry (h.Phi u₁ u₂)) (μ.prod m) := by
  refine (integrable_prod_iff' (Phi_meas J h1 h2)).2 ⟨?_, ?_⟩
  · filter_upwards [h1, h2] with p hp1 hp2
    exact (D_tr J (abs_pos.2 (sub_ne_zero.2 hp1.symm)) (abs_pos.2 (sub_ne_zero.2 hp2.symm))).1.comp_sub_right p.1
  · have hc : Integrable (fun p : X × ℝ => π * |(|u₁ - p.2| - |u₂ - p.2|)|) m := by
      refine (integrable_const (π * |u₁ - u₂|)).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
      have := abs_abs_sub_abs_le_abs_sub (u₁ - p.2) (u₂ - p.2)
      rwa [sub_sub_sub_cancel_right] at this
    refine hc.congr ?_
    filter_upwards [h1, h2] with p hp1 hp2
    rw [← D_abs J (abs_pos.2 (sub_ne_zero.2 hp1.symm)) (abs_pos.2 (sub_ne_zero.2 hp2.symm))]
    exact (integral_sub_right_eq_self (fun x => abs (h.U x |u₁ - p.2| - h.U x |u₂ - p.2|)) p.1).symm

theorem W_int (J : h.Joint) {u₁ u₂ : ℝ} (h1 : ∀ᵐ p ∂m, p.2 ≠ u₁) (h2 : ∀ᵐ p ∂m, p.2 ≠ u₂) :
    Integrable (h.W m u₁ u₂) μ := (Phi_int J h1 h2).integral_prod_left

/-- The transform of the difference of the potentials at two heights. -/
theorem W_tr (J : h.Joint) {u₁ u₂ : ℝ} (h1 : ∀ᵐ p ∂m, p.2 ≠ u₁) (h2 : ∀ᵐ p ∂m, p.2 ≠ u₂) (k : Γ.ι) :
    Γ.tr (h.W m u₁ u₂) k = π * (Γ.Lam m k u₁ - Γ.Lam m k u₂) := by
  have hi := Phi_int J h1 h2
  have hc : Integrable (Function.uncurry fun (x : X) (p : X × ℝ) => Γ.c k x * ((h.Phi u₁ u₂ x p : ℝ) : ℂ))
      (μ.prod m) :=
    hi.ofReal.bdd_mul (c := 1) ((Γ.cont k).comp continuous_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => (Γ.norm k p.1).le)
  have e1 : Γ.tr (h.W m u₁ u₂) k = ∫ x, ∫ p, Γ.c k x * ((h.Phi u₁ u₂ x p : ℝ) : ℂ) ∂m ∂μ := by
    unfold Chars.tr
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change Γ.c k x * ((∫ p, h.Phi u₁ u₂ x p ∂m : ℝ) : ℂ) = ∫ p, Γ.c k x * ((h.Phi u₁ u₂ x p : ℝ) : ℂ) ∂m
    rw [integral_const_mul]
    congr 1
    exact integral_complex_ofReal.symm
  rw [e1, integral_integral_swap hc, Γ.Lam_sub, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [h1, h2] with p hp1 hp2
  have h3 := (D_tr J (abs_pos.2 (sub_ne_zero.2 hp1.symm)) (abs_pos.2 (sub_ne_zero.2 hp2.symm))).2 k
  have h4 : ∫ x, Γ.c k x * ((h.Phi u₁ u₂ x p : ℝ) : ℂ) ∂μ =
      ∫ x, Γ.c k (x + p.1) * ((h.Phi u₁ u₂ (x + p.1) p : ℝ) : ℂ) ∂μ :=
    (integral_add_right_eq_self (fun x => Γ.c k x * ((h.Phi u₁ u₂ x p : ℝ) : ℂ)) p.1).symm
  have h5 : ∀ x, Γ.c k (x + p.1) * ((h.Phi u₁ u₂ (x + p.1) p : ℝ) : ℂ) =
      Γ.c k p.1 * (Γ.c k x * ((h.U x |u₁ - p.2| - h.U x |u₂ - p.2| : ℝ) : ℂ)) := by
    intro x
    unfold Phi
    rw [Γ.add, add_sub_cancel_right]; ring
  rw [h4, integral_congr_ae (Eventually.of_forall h5), integral_const_mul]
  change Γ.c k p.1 * Γ.tr (fun x => h.U x |u₁ - p.2| - h.U x |u₂ - p.2|) k = _
  rw [h3]
  push_cast; ring

/-- All but countably many heights have mass zero. -/
theorem ae_height (m : Measure (X × ℝ)) [IsFiniteMeasure m] :
    ∀ᵐ u : ℝ, ∀ᵐ p ∂m, p.2 ≠ u := by
  have h1 := Measure.countable_meas_level_set_pos (μ := m) (g := fun p : X × ℝ => p.2) measurable_snd
  filter_upwards [h1.ae_notMem volume] with u hu
  have h2 : m {p : X × ℝ | p.2 = u} = 0 := by
    by_contra hne
    exact hu (pos_iff_ne_zero.2 hne)
  rw [ae_iff]
  simpa using h2

end Measure

end Heights
#print axioms Heights.W_tr
#print axioms Heights.ae_height
end XXZ.AnnalsGibbs.TBA.Axis
