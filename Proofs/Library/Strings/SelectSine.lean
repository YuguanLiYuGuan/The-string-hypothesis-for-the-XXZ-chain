import StringsIX.SelectAlmost
import StringsIX.SelectPotential
import StringsIX.PerBasis

/-! Simultaneous samples on the actual periodic sine basis. All the
line and matrix statements use this basis. Neither a matrix perturbation
theorem nor any limit statement is required for the finite sums. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Matrix Complex Filter WithLp
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ComplexConjugate
set_option maxHeartbeats 1350000

open MeasureTheory Metric
open Step61.Site.Fusion.Spin.MetricForm.Line
open scoped ENNReal
open Twisted

variable {m : ℕ → ℕ} {α φ : ℝ} {B : Ends.Bases m} {τ : Ends.Values m}
  {q : ∀ n, Coeff n (m n)}

def sine (α φ : ℝ) (τ : Ends.Values m) (n : ℕ) (i : Sector n (m n)) :=
  Q.periodic n (m n) sin cos (τ n i) (grid α).η (Q.twist φ)

def SineLines (α φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n)) : Prop :=
  ∀ n i, q n i ≠ 0 ∧ q n i ∈ closure (Limit.products (m n) I) ∧
      (sine α φ τ n i).RealSolution (q n i)

theorem select_sine (h : Trig.Realization α φ B τ) : ∃ q, SineLines α φ τ q := by
  choose c hc using fun n i => (h.1 n i).2.2
  exact ⟨c,hc⟩

theorem sine_entire (α φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (z : ℂ) :
    AnalyticAt ℂ ((sine α φ τ n i).eval (q n i)) z := by
  change AnalyticAt ℂ (fun w => ∑ j : Fin (m n+1),
    sin (w/2)^j.val * cos (w/2)^(m n-j.val) * q n i j) z
  apply Finset.analyticAt_fun_sum
  intro j _
  fun_prop

theorem SineLines.ae_sums (h : SineLines α φ τ q) (hB : Trig.Realization α φ B τ)
    (μ : Measure ℂ) [NullSingletonClass μ] :
    ∀ᵐ ζ ∂μ, Real.sin (ζ.re / 2) ≠ 0 → ∀ n i M,
      let v := Twisted.start M α ζ
      let f := (grid α).sample ((sine α φ τ n i).eval (q n i)) v
      let a := Trig.edge α φ n v
      (∀ j, f j ≠ 0) ∧
      Trig.P α φ n (M+2) (τ n i) v = Inversion.normalized f a (M+2) ∧
      op (Trig.pMatrix n (M+1) (anisotropy α) v φ) (liftVector (B n i)) =
        Inversion.normalized f a (M+2) • liftVector (B n i) := by
  have hz := ae_grid μ α (fun n i => (sine α φ τ n i).eval (q n i))
    (sine_entire α φ τ q) (fun n i => (h n i).2.2.1)
  filter_upwards [hz] with ζ hn hv n i M
  let v := Twisted.start M α ζ
  have hreal : v.re = ζ.re / 2 := by simp [v,Twisted.start,anisotropy]
  have hr : Real.sin v.re ≠ 0 := by rw [hreal]; exact hv
  have he := Trig.spec_eq (K:=M+2) hr (h n i).2.2.2.1 (fun j _ => hn n i M j)
  refine ⟨hn n i M,?_,?_⟩
  · rw [Trig.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [hB.2.2 n i v hr,Trig.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

def sinePotential (α φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (i : ∀ n, Sector n (m n)) (a u : ℕ → ℝ) (n : ℕ) (z : ℂ) :=
  a n * Real.log ‖(sine α φ τ n (i n)).eval (q n (i n)) z‖ + u n

theorem SineLines.potential_reflect (h : SineLines α φ τ q)
    (i : ∀ n, Sector n (m n)) (a u : ℕ → ℝ) (σ : ℕ → ℕ)
    {V : ℂ → ℝ} {p : ℝ≥0∞} (hp : p ≠ 0)
    (hl : ∀ r : ℕ, Tendsto (fun n => eLpNorm
      (sinePotential α φ τ q i a u (σ n) - V) p (volume.restrict (closedBall 0 r))) atTop (𝓝 0)) :
    ∀ᵐ z ∂volume, V (conj z) = V z := by
  apply reflect_limit (v:=fun n => sinePotential α φ τ q i a u (σ n))
  · intro n z
    unfold sinePotential
    rw [(h (σ n) (i (σ n))).2.2.2.2,Complex.norm_conj]
  exact fun r => tendstoInMeasure_of_tendsto_eLpNorm hp (hl r)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.select_sine
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.sine_entire
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineLines.ae_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.SineLines.potential_reflect
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
end
