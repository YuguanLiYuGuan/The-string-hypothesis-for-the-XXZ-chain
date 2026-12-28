import StringsIX.GridIXDiagonal
import StringsIX.GridIXSources
import StringsIX.ProbIXGibbs

/-! The preceding limits concern the measures of the chosen Baxter
polynomials. The same limiting measure controls every interval tested
below. Its identification by the potential remains explicit. -/
noncomputable section
namespace XXZ.StringsIX.GridIX
open Set Filter Metric Complex MeasureTheory
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 320000

open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open TopologicalSpace
open scoped Classical
open ProbIX
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Laplace
open XXZ.AnnalsGibbs XXZ.AnnalsGibbs.Inversion XXZ.AnnalsGibbs.Inversion.Reorder.Fusion
open XXZ.AnnalsGibbs.Q.Generic

variable {m : ℕ → ℕ} {μ : Measures m} {hr : RootMass μ}
  {π : ℂ → Point} {ν : FiniteMeasure (OnePoint ℂ)} {w : Prob.Weights (Lines m)}
  {r : ℕ → ℝ}


def countAt (μ : Measures m) (π : ℂ → Point) (s : Set ℂ) (y : Sample m) : ℝ :=
  (μ y.1 y.2).real (π '' s)

theorem Chart.law (h : Chart π) (hw : Tendsto (rootLaw hr) (Prob.large w) (𝓝 ν))
    (hv : Width r) {a d b : ℝ} {B : ℕ → Sample m → Set ℂ} (he : NoEnd ν π a d b)
    (hm : Moves (Prob.large w) r a d b B) :
    Tendsto (fun p => countAt μ π (B p.1 p.2) p.2)
      (twoLimits (Prob.large w)) (𝓝 (lineMass ν π a d b)) := by
  apply (h.moving hv hw he hm).congr'
  apply eventually_curry_iff.mpr
  refine Eventually.of_forall fun k => ?_
  filter_upwards [(Prob.length w).eventually_gt_atTop 0] with y hy
  rw [rootLaw_eq hr y.1 hy y.2]
  exact chart_count _ _ _ _

/-- Along one deterministic choice of widths, the counts converge in
probability on every interval without endpoint atoms. One can require
the same widths to satisfy additional high probability assertions. -/
def MovingLaw (w : Prob.Weights (Lines m)) (μ : Measures m)
    (π : ℂ → Point) (ν : FiniteMeasure (OnePoint ℂ)) : Prop :=
  ∀ {J K : Type} [Countable J] [Countable K] (r : ℕ → ℝ), Width r →
    ∀ (a d b : J → ℝ) (B : J → ℕ → Sample m → Set ℂ),
    (∀ j, NoEnd ν π (a j) (d j) (b j)) →
    (∀ j, Moves (Prob.large w) r (a j) (d j) (b j) (B j)) →
    ∀ (P : K → ℕ → Sample m → Prop), (∀ u, ∀ᶠ k in atTop, ∀ᶠ y in Prob.large w, P u k y) →
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto (r ∘ k) atTop (𝓝 0) ∧
      (∀ u, ∀ᶠ y in Prob.large w, P u (k y.1) y) ∧
      ∀ j, let Z := fun y : Sample m => countAt μ π (B j (k y.1) y) y
           let t := lineMass ν π (a j) (d j) (b j)
           Tendsto Z (Prob.large w) (𝓝 t) ∧
           ∀ ε : ℝ, 0 < ε → Tendsto
            (fun n => ∑ i, if |Z ⟨n,i⟩ - t| < ε then w.p n i else 0) atTop (𝓝 1)

theorem Chart.gibbs (h : Chart π) (hw : Tendsto (rootLaw hr) (Prob.large w) (𝓝 ν)) :
    MovingLaw w μ π ν := by
  intro J K _ _ r hv a d b B he hm P hp
  let Z := fun j k y => countAt μ π (B j k y) y
  let t := fun j => lineMass ν π (a j) (d j) (b j)
  have hh : ∀ j, Tendsto (Function.uncurry (Z j)) (twoLimits (Prob.large w)) (𝓝 (t j)) :=
    fun j => h.law hw hv (he j) (hm j)
  obtain ⟨k,hk,h₁,h₂⟩ := diagonal_probability hh hp
  refine ⟨k,hk,hv.tendsto.comp hk,h₁,fun j => ⟨h₂ j,?_⟩⟩
  intro ε hε
  have hl := success_probability w (h₂ j) (Metric.ball_mem_nhds (t j) hε)
  simpa only [Metric.mem_ball,Real.dist_eq] using hl

variable {U : Set ℂ} {G : ℕ → Sample m → ℂ → ℂ} {K : ℂ → Point → ℝ}
  {H : ℂ → ℂ → Point → ℝ} {c : ℝ} {J I : Type} [Countable J] [Countable I]

/-- Use with any of the four sector theorems in ProbIXPhysical. The premise
on the potential need only compare the tested subsequential limits. -/
theorem Chart.of_convergence (h : Chart π) (hw : Convergence w hr U G c K H)
    (F : J → Sample m → Set ℂ) (hf : Small (Prob.large w) volume F)
    (v : I → ℂ) (u : I → ℕ → ℂ) (a : I → ℂ) (hu : ∀ i, Tendsto (u i) atTop (𝓝 (a i)))
    (he : ∀ ρ ξ, TestedLimit hr F U G c K H v u a ρ → TestedLimit hr F U G c K H v u a ξ →
      SamePotential K ρ ξ) :
    ∃ ρ, TestedLimit hr F U G c K H v u a ρ ∧ MovingLaw w μ π ρ := by
  obtain ⟨ρ,ht,hd,_⟩ := hw F hf v u a hu he
  exact ⟨ρ,ht,h.gibbs hd⟩

#print axioms XXZ.StringsIX.GridIX.Chart.law
#print axioms XXZ.StringsIX.GridIX.Chart.gibbs
#print axioms XXZ.StringsIX.GridIX.Chart.of_convergence
end XXZ.StringsIX.GridIX
end
