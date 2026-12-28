import StringsIX.JoinMeasure
import StringsIX.SinResult
import StringsIX.LinResult

/-! Choose coefficients and empirical measures on the entire given basis.
The trigonometric equation here is the original one, before rotation.
All three choices are independent of the sampled line, level and window. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

open scoped ComplexConjugate
variable {m : ℕ → ℕ} {D : Equations m} {q : ∀ n, Coeff n (m n)} {μ : Measures m}
  {K : ℂ → Point → ℝ} {d : ℕ} {τ : Ends.Values m} {B : Ends.Bases m}

def trigEquation (e : SineEnds) (τ : Ends.Values m) : Equations m :=
  fun n i => Q.openEnds n (m n) sin cos (τ n i) (I*e.t) e.plus e.minus

def openEquation (e : RatEnds) (τ : Ends.Values m) : Equations m :=
  fun n i => Q.openEnds n (m n) id (fun _ => 1) (τ n i) I e.plus e.minus

def twistEquation (φ : ℝ) (τ : Ends.Values m) : Equations m :=
  fun n i => Q.periodic n (m n) id (fun _ => 1) (τ n i) I (Q.twist φ)

def TrigData (e : SineEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (μ : Measures m) : Prop :=
  Family 2 (projectedKernel unwind) (trigEquation e τ) q μ ∧
    OpenRoots circular (project unwind) origin infinity (trigEquation e τ) q μ ∧
    Limits (projectedKernel unwind) (differential unwind) μ

def OpenData (e : RatEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (μ : Measures m) : Prop :=
  Family 2 planeKernel (openEquation e τ) q μ ∧
    OpenRoots plane planePoint infinity infinity (openEquation e τ) q μ ∧
    Limits planeKernel planeDifferential μ

def TwistData (φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (μ : Measures m) : Prop :=
  Family 1 planeKernel (twistEquation φ τ) q μ ∧
    (∀ n i, q n i ≠ 0 ∧ q n i ∈ closure (Limit.products (m n) 0)) ∧
    PeriodicRoots (twistEquation φ τ) q μ ∧ Limits planeKernel planeDifferential μ

theorem trig_data {e : SineEnds} (h : e.SineLines B τ) :
    ∃ q μ, TrigData e τ q μ := by
  choose q hq using fun n i => (h n i).2.2
  have ha (n : ℕ) (i : Sector n (m n)) (w : ℂ) :
      AnalyticAt ℂ (((trigEquation e τ) n i).eval (q n i)) w := by
    change AnalyticAt ℂ (fun z => ∑ j : Fin (m n + 1), (sin (z/2)^2)^j.val * q n i j) w
    apply Finset.analyticAt_fun_sum
    intro j _
    fun_prop
  obtain ⟨μ,hμ,hr⟩ := open_measures (D:=trigEquation e τ) (q:=q) hq ha
    (fun n hn i => sine_open_measure hn (hq n i))
  exact ⟨q,μ,hμ,hr,hμ.sine⟩

theorem open_data {e : RatEnds} (h : e.Lines B τ) :
    ∃ q μ, OpenData e τ q μ := by
  choose q hq using fun n i => (h n i).2.2
  have ha (n : ℕ) (i : Sector n (m n)) (w : ℂ) :
      AnalyticAt ℂ (((openEquation e τ) n i).eval (q n i)) w := by
    change AnalyticAt ℂ (fun z => ∑ j : Fin (m n + 1), ((z/2)^2)^j.val * q n i j) w
    apply Finset.analyticAt_fun_sum
    intro j _
    fun_prop
  obtain ⟨μ,hμ,hr⟩ := open_measures (D:=openEquation e τ) (q:=q) hq ha
    (fun n hn i => rational_open_measure hn (hq n i))
  exact ⟨q,μ,hμ,hr,hμ.rational⟩

theorem twist_data {φ : ℝ} (h : Twisted.Linear.Lines φ B τ) :
    ∃ q μ, TwistData φ τ q μ := by
  choose q hq using fun n i => (h n i).2.2
  obtain ⟨μ,hμ,hr⟩ := periodic_measures (D:=twistEquation φ τ) (q:=q)
    (φ:=φ) (τ:=τ) (fun _ _ => rfl) (fun n i => (hq n i).2.2)
  exact ⟨q,μ,hμ,fun n i => ⟨(hq n i).1,(hq n i).2.1⟩,hr,hμ.rational⟩

/-- Sampling in ζ with η = i t. For linear weights t is one. -/
def values (t : ℝ) (D : Equations m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :=
  (Twisted.grid t).sample ((D n i).eval (q n i)) (Twisted.start M t ζ)

open Step61.Site.Fusion.Spin.MetricForm.Line

theorem values_eq (t : ℝ) (D : Equations m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) (j : ℕ) :
    values t D q n i M ζ j =
      (D n i).eval (q n i) (ζ + (2*(j:ℂ)-M-3)*(I*t)) := by
  unfold values Ends.sample
  apply congrArg ((D n i).eval (q n i))
  simp [Twisted.start,Ends.u,Ends.η,Twisted.grid,anisotropy]
  ring

theorem Family.reflect (h : Family d K D q μ) (t : ℝ) (n : ℕ)
    (i : Sector n (m n)) (ζ : ℂ) {M j k : ℕ} (he : j+k = M+3) :
    values t D q n i M (conj ζ) k = conj (values t D q n i M ζ j) := by
  have hc : (j:ℂ) + k = (M:ℂ) + 3 := by exact_mod_cast he
  rw [values_eq,values_eq,← (h.solution n i).2.2]
  apply congrArg ((D n i).eval (q n i))
  simp [Q.conjugate_two, show conj (3:ℂ) = 3 by exact map_ofNat _ _]
  linear_combination 2*I*(t:ℂ)*hc

theorem Family.nonzero (h : Family d K D q μ) (t : ℝ)
    (ρ : Measure ℂ) [NullSingletonClass ρ] :
    ∀ᵐ ζ ∂ρ, ∀ n i M j, values t D q n i M ζ j ≠ 0 :=
  ae_grid ρ t (fun n i => (D n i).eval (q n i)) h.entire (fun n i => (h.solution n i).1)

/-- A single additive constant is used at all samples of a given line.
It cancels in every logarithm of a quotient. -/
theorem Family.sample_potential (h : Family d K D q μ) (t : ℝ)
    (ρ : Measure ℂ) [NullSingletonClass ρ] :
    ∀ᵐ ζ ∂ρ, ∀ n, 0 < n → ∀ i, ∃ C : ℝ, ∀ M j : ℕ,
      (∫ y, K (ζ + (2*(j:ℂ)-M-3)*(I*t)) y ∂μ n i) =
        ((d:ℝ)*n)⁻¹ * Real.log ‖values t D q n i M ζ j‖ + C := by
  filter_upwards [h.nonzero t ρ] with ζ hz n hn i
  obtain ⟨C,hC⟩ := (h.potential n hn i).2.2
  refine ⟨C,fun M j => ?_⟩
  have ha := hz n i M j
  rw [values_eq] at ha ⊢
  exact hC _ ha

theorem Family.sample_difference (h : Family d K D q μ) (t : ℝ)
    (ρ : Measure ℂ) [NullSingletonClass ρ] :
    ∀ᵐ ζ ∂ρ, ∀ n, 0 < n → ∀ i (M j k : ℕ),
      (∫ y, K (ζ + (2*(j:ℂ)-M-3)*(I*t)) y ∂μ n i) -
      (∫ y, K (ζ + (2*(k:ℂ)-M-3)*(I*t)) y ∂μ n i) =
        ((d:ℝ)*n)⁻¹ * Real.log ‖values t D q n i M ζ j / values t D q n i M ζ k‖ := by
  filter_upwards [h.nonzero t ρ,h.sample_potential t ρ] with ζ hn hp n hL i M j k
  obtain ⟨C,hC⟩ := hp n hL i
  rw [hC M j,hC M k,norm_div,Real.log_div (norm_ne_zero_iff.mpr (hn n i M j))
    (norm_ne_zero_iff.mpr (hn n i M k))]
  ring

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.trig_data
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.open_data
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.twist_data
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.values_eq
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.reflect
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.nonzero
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.sample_potential
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.sample_difference
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
