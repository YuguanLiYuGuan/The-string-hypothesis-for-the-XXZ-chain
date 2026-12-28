import StringsIX.SelectDerivativeLimit

/-! Finite families of real Baxter solutions and their actual root measures.
Choose the whole family before sampling. Keep a factorization witness for the
very same measure, including both open-chain lifts and every missing degree. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

abbrev Equations (m : ℕ → ℕ) :=
  ∀ n, Sector n (m n) → Q.Equation (Fin (m n + 1))
abbrev Measures (m : ℕ → ℕ) :=
  ∀ n, Sector n (m n) → Measure Point

variable {m : ℕ → ℕ} {D : Equations m} {q : ∀ n, Coeff n (m n)} {μ : Measures m}
  {K : ℂ → Point → ℝ} {d : ℕ}

/-- The normalized logarithm formula and the atoms refer to a fixed
solution on each line. Length zero never enters a root measure. -/
structure Family (d : ℕ) (K : ℂ → Point → ℝ) (D : Equations m)
    (q : ∀ n, Coeff n (m n)) (μ : Measures m) : Prop where
  solution : ∀ n i, (D n i).RealSolution (q n i)
  entire : ∀ n i w, AnalyticAt ℂ ((D n i).eval (q n i)) w
  potential : ∀ n, 0 < n → ∀ i, PotentialIdentity n (m n) d ((D n i).eval (q n i)) K (μ n i)
  atoms : ∀ n, 0 < n → ∀ i, ∃ (ι : Type) (_inst : Fintype ι) (u : ι → Point),
    μ n i = rootMeasure d n u

def Limits (K : ℂ → Point → ℝ) (H : ℂ → ℂ → Point → ℝ) (μ : Measures m) : Prop :=
  ∀ (L : ℕ → ℕ), (∀ j, 0 < L j) → ∀ (i : ∀ j, Sector (L j) (m (L j))) (c : ℝ),
    Tendsto (fun j => (m (L j):ℝ) / L j) atTop (𝓝 c) →
    ∃ (ν : FiniteMeasure (OnePoint ℂ)) (σ : ℕ → ℕ), StrictMono σ ∧
      (ν : Measure (OnePoint ℂ)).real Set.univ = c ∧
      (∃ hm : ∀ j, IsFiniteMeasure (μ (L (σ j)) (i (σ j))),
        Tendsto (fun j => onSphere (μ (L (σ j)) (i (σ j))) (hm j)) atTop (𝓝 ν)) ∧
      LocalLimits K (fun j => μ (L (σ j)) (i (σ j))) ν ∧
      ∀ v, DerivativeLimit K (H v) v (fun j => μ (L (σ j)) (i (σ j))) ν

theorem Family.limits (h : Family d K D q μ) {H : ℂ → ℂ → Point → ℝ}
    (hk : JointlyMeasurable K)
    (hp : ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p K)
    (hd : ∀ v, DerivativeKernel K (H v) v) (hj : ∀ v, JointlyMeasurable (H v))
    (hh : ∀ v, ∀ p : ℝ≥0∞, ∀ [Fact (1 ≤ p)], p < 2 → ContinuousKernel p (H v)) :
    Limits K H μ := by
  intro L hL i c hc
  have hμ j := h.potential (L j) (hL j) (i j)
  obtain ⟨ν,σ,hσ,hw,hm⟩ := potential_subsequence hμ hc
  refine ⟨ν,σ,hσ,hm,⟨fun j => (hμ (σ j)).1,hw⟩,?_,?_⟩
  · exact limits_of_identity (L:=L ∘ σ) (M:=fun j => m (L (σ j))) (d:=fun _ => d)
      (D:=fun j => D (L (σ j)) (i (σ j))) (q:=fun j => q (L (σ j)) (i (σ j)))
      (fun j => hμ (σ j)) (fun _ => h.solution _ _) (fun _ => h.entire _ _) hw hk hp
  intro v
  apply derivative_limit _ (fun j => (hμ (σ j)).1) hw (hd v) (hj v) (hh v)
  intro j
  obtain ⟨ι,hι,u,hu⟩ := h.atoms _ (hL (σ j)) (i (σ j))
  exact ⟨ι,hι,d,L (σ j),u,hu⟩

theorem Family.sine (h : Family d (projectedKernel unwind) D q μ) :
    Limits (projectedKernel unwind) (differential unwind) μ :=
  h.limits sine_measurable (fun _ _ hp => sine_lp hp) sine_derivative_kernel
    (differential_measurable (by unfold unwind; fun_prop))
    (fun v _ _ hp => sine_differential hp v)

theorem Family.rational (h : Family d planeKernel D q μ) :
    Limits planeKernel planeDifferential μ :=
  h.limits plane_measurable (fun _ _ hp => rational_lp hp) rational_derivative_kernel
    planeDifferential_measurable (fun v _ _ hp => rational_differential hp v)

variable {F : ℂ → ℂ} {π : ℂ → Point} {a b : Point}

/-- Each of the two endpoint groups has size M - k, even when both
endpoints are represented by the single point at infinity. -/
def OpenRoots (F : ℂ → ℂ) (π : ℂ → Point) (a b : Point) (D : Equations m)
    (q : ∀ n, Coeff n (m n)) (μ : Measures m) : Prop :=
  ∀ n, 0 < n → ∀ i,
    let P := ordinary (q n i)
    let k := P.natDegree
    ∃ u : Fin k → ℂ, k ≤ m n ∧
      (∀ z, P.eval z = P.leadingCoeff * ∏ j, (z - F (u j)^2)) ∧
      (∀ w, (D n i).eval (q n i) w = P.leadingCoeff * ∏ j, (F (w-u j) * F (w+u j))) ∧
      μ n i = rootMeasure 2 n (positions (both u) π a b (m n - k) (m n - k))

theorem open_measures (hr : ∀ n i, (D n i).RealSolution (q n i))
    (ha : ∀ n i w, AnalyticAt ℂ ((D n i).eval (q n i)) w)
    (ho : ∀ n, 0 < n → ∀ i,
      OpenMeasure n (m n) (q n i) ((D n i).eval (q n i)) F π a b K) :
    ∃ μ, Family 2 K D q μ ∧ OpenRoots F π a b D q μ := by
  have hex (n : ℕ) (i : Sector n (m n)) : ∃ ρ : Measure Point, 0 < n →
      PotentialIdentity n (m n) 2 ((D n i).eval (q n i)) K ρ ∧
      let P := ordinary (q n i)
      let k := P.natDegree
      ∃ u : Fin k → ℂ, k ≤ m n ∧
        (∀ z, P.eval z = P.leadingCoeff * ∏ j, (z - F (u j)^2)) ∧
        (∀ w, (D n i).eval (q n i) w = P.leadingCoeff * ∏ j, (F (w-u j) * F (w+u j))) ∧
        ρ = rootMeasure 2 n (positions (both u) π a b (m n - k) (m n - k)) := by
    by_cases hn : 0 < n
    · obtain ⟨u,hk,_,hp,hf,hi⟩ := ho n hn i
      exact ⟨_,fun _ => ⟨hi,u,hk,hp,hf,rfl⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose μ hμ using hex
  refine ⟨μ,⟨hr,ha,fun n hn i => (hμ n i hn).1,?_⟩,fun n hn i => (hμ n i hn).2⟩
  intro n hn i
  obtain ⟨u,_,_,_,hu⟩ := (hμ n i hn).2
  exact ⟨_,_,_,hu⟩

def PeriodicRoots (D : Equations m) (q : ∀ n, Coeff n (m n)) (μ : Measures m) : Prop :=
  ∀ n, 0 < n → ∀ i,
    let P := ordinary (q n i)
    let k := P.natDegree
    ∃ u : Fin k → ℂ, k ≤ m n ∧
      (∀ w, (D n i).eval (q n i) w = P.leadingCoeff * ∏ j, ((w-u j)/2)) ∧
      μ n i = rootMeasure 1 n (positions u planePoint infinity infinity 0 (m n - k))

theorem periodic_measures {φ : ℝ} {τ : Ends.Values m}
    (he : ∀ n i, D n i = Q.periodic n (m n) id (fun _ => 1) (τ n i) I (Q.twist φ))
    (hr : ∀ n i, (D n i).RealSolution (q n i)) :
    ∃ μ, Family 1 planeKernel D q μ ∧ PeriodicRoots D q μ := by
  have hex (n : ℕ) (i : Sector n (m n)) : ∃ ρ : Measure Point, 0 < n →
      PotentialIdentity n (m n) 1 ((D n i).eval (q n i)) planeKernel ρ ∧
      let P := ordinary (q n i)
      let k := P.natDegree
      ∃ u : Fin k → ℂ, k ≤ m n ∧
        (∀ w, (D n i).eval (q n i) w = P.leadingCoeff * ∏ j, ((w-u j)/2)) ∧
        ρ = rootMeasure 1 n (positions u planePoint infinity infinity 0 (m n - k)) := by
    by_cases hn : 0 < n
    · have h := hr n i
      rw [he] at h ⊢
      obtain ⟨u,hk,hf,hi⟩ := rational_measure hn h
      exact ⟨_,fun _ => ⟨hi,u,hk,hf,rfl⟩⟩
    exact ⟨0,fun h => (hn h).elim⟩
  choose μ hμ using hex
  refine ⟨μ,⟨hr,?_,fun n hn i => (hμ n i hn).1,?_⟩,fun n hn i => (hμ n i hn).2⟩
  · intro n i w
    rw [he]
    change AnalyticAt ℂ (fun z => ∑ j : Fin (m n + 1),
      (z/2)^j.val * (1:ℂ)^(m n-j.val) * q n i j) w
    apply Finset.analyticAt_fun_sum
    intro j _
    fun_prop
  intro n hn i
  obtain ⟨u,_,_,hu⟩ := (hμ n i hn).2
  exact ⟨_,_,_,hu⟩

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.limits
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.sine
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.Family.rational
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.open_measures
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.periodic_measures
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
