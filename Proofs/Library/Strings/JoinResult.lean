import StringsIX.JoinSums

/-! Proposition 3.2 with one physical basis, one solution and one root
measure on each line. A common set of regular samples suffices for all
finite sums. The analytic estimates hold on the entire open neighbourhood,
including possible zeros of the individual Baxter samples. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

open scoped Matrix.Norms.L2Operator Classical
variable {m : ℕ → ℕ} {q : ∀ n, Coeff n (m n)} {μ : Measures m}
  {τ : Ends.Values m} {B : Ends.Bases m} {D : Equations m} {d : ℕ}
  {K : ℂ → Point → ℝ}

def Regular (t : ℝ) (D : Equations m) (q : ∀ n, Coeff n (m n)) : Set ℂ :=
  {ζ | ∀ n i M j, values t D q n i M ζ j ≠ 0}

theorem Family.regular (h : Family d K D q μ) (t : ℝ) (ρ : Measure ℂ)
    [NullSingletonClass ρ] : ∀ᵐ ζ ∂ρ, ζ ∈ Regular t D q :=
  h.nonzero t ρ

def sumError (t : ℝ) (D : Equations m) (q : ∀ n, Coeff n (m n)) (M : ℕ)
    (w : ℕ → ℂ → ℕ → ℂ) (n : ℕ) (i : Sector n (m n)) (ζ : ℂ) :=
  Inversion.normalized (values t D q n i M ζ) (w n ζ) (M+2) - 1

section Probability
variable {ι : ℕ → Type} [∀ n, Fintype (ι n)] {p : ∀ n, ι n → ℝ}
  {f g : ∀ n, ι n → ℂ → ℂ} {U S : Set ℂ} {γ : ℝ}

/-- The intersection of K with S need not be compact. Bound this event by
the one for the analytic expression on the whole of K. -/
def Estimates (p : ∀ n, ι n → ℝ) (f g : ∀ n, ι n → ℂ → ℂ)
    (U S : Set ℂ) (γ : ℝ) : Prop :=
  Control p f U γ ∧
  (∀ ζ ∈ U ∩ S, ∀ n i, f n i ζ = g n i ζ) ∧
  (∃ C : ℝ, ∀ᶠ n in atTop, ∀ z ∈ U ∩ S,
      ∑ i, p n i * ‖g n i z‖ ≤ C * Real.exp (-γ * n)) ∧
  ∀ T ⊆ U, IsCompact T →
    Tendsto (fun n => bad (p n) (g n) (T ∩ S) (Real.exp (-(γ/2)*n))) atTop (𝓝 0)

theorem estimates (hc : Control p f U γ) (hp : ∀ n i, 0 ≤ p n i)
    (he : ∀ ζ ∈ U ∩ S, ∀ n i, f n i ζ = g n i ζ) : Estimates p f g U S γ := by
  refine ⟨hc,he,?_,?_⟩
  · obtain ⟨C,hC⟩ := hc.2.1
    refine ⟨C,?_⟩
    filter_upwards [hC] with n hn z hz
    simp_rw [← he z hz n]
    exact hn z hz.1
  intro T hT ht
  refine squeeze_zero' (Eventually.of_forall fun n => Finset.sum_nonneg
    fun i _ => hp n i) (Eventually.of_forall fun n => ?_) (hc.2.2 T hT ht)
  unfold bad
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hp n i)
  intro i hi
  obtain ⟨hu,z,hz,hg⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨hu,z,hz.1,by rw [he z ⟨hT hz.1,hz.2⟩ n i]; exact hg⟩

end Probability

theorem sine_open_result (e : SineEnds) (ht : 0 < e.t) (m : ℕ → ℕ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n)) (μ : Measures m),
      e.SineLines B τ ∧ e.AllLevels B (fun n i => SineEnds.rescale n (τ n i)) ∧
      TrigData e τ q μ ∧
      (∀ ρ : Measure ℂ, ∀ [NullSingletonClass ρ],
        ∀ᵐ ζ ∂ρ, ζ ∈ e.domain → ∀ n i M, TrigSums e B τ q n i M ζ) ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) (Real.cosh e.t) 0 false n *ᵥ
          (liftVector (B n i)).ofLp =
        (e.trueEnergy J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      ((∀ n, m n ≤ n) → Gibbs.Bond.Interior m →
      ∀ M : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ e.domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ e.domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ n, ‖e.pMatrix n M (e.start M ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Estimates (e.probabilityH J h β B)
          (fun n i ζ => e.P n (M+2) (SineEnds.rescale n (τ n i)) (e.start M ζ) - 1)
          (sumError e.t (trigEquation e τ) q M (fun n ζ => e.edge n (e.start M ζ)))
          V (Regular e.t (trigEquation e τ) q) γ) := by
  obtain ⟨B,τ,hτ,hB,hp⟩ := e.all_strips m ht
  obtain ⟨q,μ,hc⟩ := trig_data hτ
  refine ⟨B,τ,q,μ,hτ,hB,hc,fun ρ _ => trig_sums ρ hc hB,?_⟩
  intro J h β hJ
  refine ⟨(hp J h β hJ).1,?_⟩
  intro hm hint M K hk hs
  obtain ⟨V,ho,hk',hs',hb,γ,hγ⟩ := (hp J h β hJ).2 hm hint M K hk hs
  refine ⟨V,ho,hk',hs',hb,γ,estimates hγ (fun _ _ => boltzmann_nonneg _ _) ?_⟩
  intro ζ hz n i
  exact congrArg (fun z : ℂ => z - 1) (trig_at hc hB n i M (hs' hz.1)
    (fun j _ => hz.2 n i M j)).2.2.1

theorem rational_open_result (e : RatEnds) (m : ℕ → ℕ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n)) (μ : Measures m),
      e.AllLevels B τ ∧ OpenData e τ q μ ∧
      (∀ ρ : Measure ℂ, ∀ [NullSingletonClass ρ],
        ∀ᵐ ζ ∂ρ, ζ ∈ Twisted.Linear.domain → ∀ n i M, OpenSums e B τ q n i M ζ) ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h (J*e.plus) (J*e.minus) 1 0 false n *ᵥ
          (liftVector (B n i)).ofLp =
        (e.trueEnergy J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      ((∀ n, m n ≤ n) → Gibbs.Bond.Interior m →
      ∀ M : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ Twisted.Linear.domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Twisted.Linear.domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ n, ‖e.pMatrix n M (Twisted.Linear.start M ζ)‖ ≤ C) ∧
        ∃ γ : ℝ, Estimates (e.probabilityH J h β B)
          (fun n i ζ => e.P n (M+2) (τ n i) (Twisted.Linear.start M ζ) - 1)
          (sumError 1 (openEquation e τ) q M (fun n ζ => e.edge n (Twisted.Linear.start M ζ)))
          V (Regular 1 (openEquation e τ) q) γ) := by
  obtain ⟨B,τ,hB,hp⟩ := e.all_strips m
  obtain ⟨q,μ,hc⟩ := open_data hB.1
  refine ⟨B,τ,q,μ,hB,hc,fun ρ _ => open_sums ρ hc hB,?_⟩
  intro J h β hJ
  refine ⟨(hp J h β hJ).1,?_⟩
  intro hm hint M K hk hs
  obtain ⟨V,ho,hk',hs',hb,γ,hγ⟩ := (hp J h β hJ).2 hm hint M K hk hs
  refine ⟨V,ho,hk',hs',hb,γ,estimates hγ (fun _ _ => boltzmann_nonneg _ _) ?_⟩
  intro ζ hz n i
  exact congrArg (fun z : ℂ => z - 1) (open_at hc hB n i M (hs' hz.1)
    (fun j _ => hz.2 n i M j)).2.2.1

theorem rational_periodic_result (φ : ℝ) (m : ℕ → ℕ) :
    ∃ (B : Ends.Bases m) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n)) (μ : Measures m),
      Twisted.Linear.Lines φ B τ ∧ TwistData φ τ q μ ∧
      (∀ n i, ∀ v : ℂ, v.re ≠ 0 → ∀ j,
        op (Twisted.Linear.pMatrix n j v φ) (liftVector (B n i)) =
          Twisted.Linear.P φ n (j+1) (τ n i) v • liftVector (B n i)) ∧
      (∀ ρ : Measure ℂ, ∀ [NullSingletonClass ρ],
        ∀ᵐ ζ ∂ρ, ζ ∈ Twisted.Linear.domain → ∀ n i M, TwistSums φ B τ q n i M ζ) ∧
      ∀ J h β : ℝ, J ≠ 0 →
      (∀ᶠ n in atTop, ∀ i,
        hamiltonian J h 0 0 1 φ true n *ᵥ (liftVector (B n i)).ofLp =
          (Twisted.physicalEnergy 0 φ J h B n i : ℂ) • (liftVector (B n i)).ofLp) ∧
      ((∀ n, m n ≤ n) → Gibbs.Bond.Interior m →
      ∀ M : ℕ, ∀ K : Set ℂ, IsCompact K → K ⊆ Twisted.Linear.domain →
      ∃ V : Set ℂ, IsOpen V ∧ K ⊆ V ∧ V ⊆ Twisted.Linear.domain ∧
        (∃ C : ℝ, ∀ ζ ∈ V, ∀ n θ, ‖Twisted.Linear.pMatrix n (M+1)
          (Twisted.Linear.start M ζ) θ‖ ≤ C) ∧
        ∃ γ : ℝ, Estimates (Twisted.probabilityH 0 φ J h β B)
          (fun n i ζ => Twisted.Linear.P φ n (M+2) (τ n i) (Twisted.Linear.start M ζ) - 1)
          (sumError 1 (twistEquation φ τ) q M (fun n ζ =>
            Twisted.Linear.edge φ n (Twisted.Linear.start M ζ)))
          V (Regular 1 (twistEquation φ τ) q) γ) := by
  obtain ⟨B,τ,hB⟩ := Twisted.Linear.lines φ m
  obtain ⟨q,μ,hc⟩ := twist_data hB
  refine ⟨B,τ,q,μ,hB,hc,fun n i _ hv => Twisted.Linear.p_eigen hv (hB n i).1,
    fun ρ _ => twist_sums ρ hc hB,?_⟩
  intro J h β hJ
  refine ⟨Twisted.Linear.physical_action hB hJ h,?_⟩
  intro hm hint M K hk hs
  obtain ⟨V,ho,hk',hs',hb,γ,hγ⟩ := Twisted.Linear.on_compact_for_basis hB J h β hm hint M hk hs
  refine ⟨V,ho,hk',hs',hb,γ,estimates hγ (fun _ _ => boltzmann_nonneg _ _) ?_⟩
  intro ζ hz n i
  exact congrArg (fun z : ℂ => z - 1) (twist_at hc hB n i M (hs' hz.1)
    (fun j _ => hz.2 n i M j)).2.2.1

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.regular
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.estimates
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.sine_open_result
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.rational_open_result
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.rational_periodic_result
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
