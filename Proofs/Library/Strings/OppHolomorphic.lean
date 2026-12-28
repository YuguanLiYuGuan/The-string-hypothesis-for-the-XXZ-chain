import StringsIX.OppMajorant
import StringsIX.OppFiniteLimit
import StringsIX.LocalUniform

/-! Holomorphy on strict easy-plane strips, including the last node. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Opp
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Paper117B.Periodic Step61.Site.Fusion.Spin.MetricForm
open Matrix Finset Product Product.ScalarQuotient Model
open scoped Matrix.Norms.L2Operator
open Gibbs.Centered
open Filter hiding join
open scoped Topology
set_option maxHeartbeats 740000

variable {M n : ℕ} {η u : ℂ}


variable {b z w Δ B K δ : ℝ} {hp : Interior M η}

open AnnalsGibbs.Distinct.ColumnTrace.Charge.Grid
open Step61.Site.Fusion.Spin.MetricForm.Line
open XXZ.StringsIX.Returns Gibbs.Bond

open AnnalsGibbs.Inversion
variable {phaseBit : Bool} {t : ℝ}
open Complex (I)

def parameter (M : ℕ) (phaseBit : Bool) (t : ℝ) (v : ℂ) : ℂ :=
  (v + (phase phaseBit : ℂ) * I - (M+1:ℂ)*anisotropy t)/2

theorem parameter_eq (M : ℕ) (phaseBit : Bool) (t : ℝ) (v : ℂ) :
    parameter M phaseBit t v = point M phaseBit t v.re v.im := by
  unfold parameter point
  rw [Complex.ofReal_add, add_mul (phase phaseBit : ℂ), add_comm ((phase phaseBit : ℂ)*I), ← add_assoc,
    Complex.re_add_im]

def window (m : ℕ) (phaseBit : Bool) (t : ℝ) : Set ℂ :=
  {v | v.re ≠ 0 ∧ PassNorm.Admissible m phaseBit t v.im}

theorem window_open (m : ℕ) (phaseBit : Bool) (t : ℝ) :
    IsOpen (window m phaseBit t) := by
  rw [isOpen_iff_mem_nhds]
  rintro v ⟨hx,ha⟩
  have hy : ∀ᶠ w : ℂ in 𝓝 v, ∀ j : Fin m, ∀ a ∈ Set.Icc (-(1:ℝ)) 1,
      Real.sin (a * w.im + ((j.val+1:ℕ):ℝ)*t) ≠ 0 := by
    apply eventually_all.mpr
    intro j
    refine isCompact_Icc.eventually_forall_of_forall_eventually ?_
    intro a h
    have hc : Continuous (fun p : ℂ × ℝ => Real.sin (p.2 * p.1.im + ((j.val+1:ℕ):ℝ)*t)) := by
      fun_prop
    refine (hc.continuousAt (x:=(v,a))).eventually_ne
      (ha.shifted (j.val+1) (by omega) (by omega) (a*v.im) ?_)
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr h)
  filter_upwards [hy,(Complex.continuous_re.continuousAt (x:=v)).eventually_ne hx] with w hw hw'
  refine ⟨hw',ha.size,ha.positive,?_⟩
  rintro (_|j) hj hm a ha'
  · omega
  have h : |a / w.im| ≤ 1 := by
    rw [abs_div]
    exact div_le_one_of_le₀ ha' (abs_nonneg _)
  have id : a / w.im * w.im = a := by
    by_cases h' : w.im = 0
    · rw [h',abs_zero] at ha'
      simp [abs_nonpos_iff.mp ha']
    exact div_mul_cancel₀ _ h'
  simpa only [id] using hw ⟨j, by omega⟩ _ (abs_le.mp h)

theorem window_scalar {v : ℂ} (hv : v ∈ window M phaseBit t) :
    Spin.scalar M (anisotropy t) (parameter M phaseBit t v) ≠ 0 := by
  rw [parameter_eq]
  have he := Spin.factor_pos M (η:=anisotropy t) (v:=point M phaseBit t v.re v.im)
    (by simp [anisotropy]) (by simp [point,anisotropy,hv.1])
  intro hz
  simp [Spin.factor,hz] at he

theorem window_majorant (hp : Interior (M+1) (anisotropy t)) (b z Δ : ℝ)
    {v : ℂ} (hv : v ∈ window (M+1) phaseBit t) :
    ∃ B : ℝ, ∀ᶠ w in 𝓝 v, ∀ n, ‖finiteMean hp b z Δ n (parameter (M+1) phaseBit t w)‖ ≤ B := by
  let U := window (M+1) phaseBit t
  obtain ⟨R,hR⟩ := local_pair (M:=M) (phaseBit:=phaseBit) (t:=t)
    (show Continuous (fun s : U => (s:ℂ).re) from Complex.continuous_re.comp continuous_subtype_val)
    (show Continuous (fun s : U => (s:ℂ).im) from Complex.continuous_im.comp continuous_subtype_val)
    (fun s => s.property.2) (fun s => s.property.1) ⟨v,hv⟩
  have hr := (eventually_nhds_subtype_iff U ⟨v,hv⟩ (fun w =>
    ∀ n i j, ‖normal (M+1) (anisotropy t) (point (M+1) phaseBit t w.re w.im) n i j‖ ≤ R)).mp hR
  change ∀ᶠ w in 𝓝[U] v, _ at hr
  rw [((window_open _ _ _).nhdsWithin_eq hv)] at hr
  have hc : Continuous (parameter (M+1) phaseBit t) := by unfold parameter; fun_prop
  have hb := (boundOne_continuous (window_scalar hv) R).comp (x:=v) hc.continuousAt
  refine ⟨price hp (boundOne (M+1) (anisotropy t) (parameter (M+1) phaseBit t v) R + 1),?_⟩
  filter_upwards [hr,hb.eventually_lt_const (lt_add_one _)] with w hw hh n
  exact finite_bound hp b z Δ (R:=R) (by rw [parameter_eq];exact hw) hh.le n

theorem window_limit (hp : Interior (M+1) (anisotropy t)) (phaseBit : Bool)
    (hu : uniformBulk b z Δ) :
    TendstoLocallyUniformlyOn (fun n w => finiteMean hp b z Δ n (parameter (M+1) phaseBit t w))
      (fun w => centre hp (parameter (M+1) phaseBit t w) b Δ z) atTop (window (M+1) phaseBit t) ∧
    DifferentiableOn ℂ (fun w => centre hp (parameter (M+1) phaseBit t w) b Δ z)
      (window (M+1) phaseBit t) := by
  apply locally_of_pointwise (window_open _ _ _)
  · intro n v hv
    have hc : Differentiable ℂ (parameter (M+1) phaseBit t) := by unfold parameter; fun_prop
    exact ((finite_analytic hp (window_scalar hv) b z Δ n).differentiableAt.comp v
      (hc v)).differentiableWithinAt
  · exact fun v hv => window_majorant hp b z Δ hv
  · intro v hv
    obtain ⟨_,_,_,hc⟩ := strict_caps b z Δ hv.2 hv.1 hp
    have hg := window_scalar hv
    simp only [parameter_eq] at hg ⊢
    exact finite_tendsto hu hc hg

#print axioms window_open
#print axioms window_majorant
#print axioms window_limit
end XXZ.StringsIX.Resonance.Opp
end
