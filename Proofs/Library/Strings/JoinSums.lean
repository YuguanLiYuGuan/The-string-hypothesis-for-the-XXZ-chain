import StringsIX.JoinSpectra

/-! The scalar finite sums use the chosen coefficients, at all regular
samples of a line. The matrix and normalized expression agree on the
same basis that enters the physical Gibbs measure. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
open Complex Matrix Filter WithLp MeasureTheory
open Gibbs Gibbs.Bond Q.Generic Q.Generic.ABA Q.Generic.ABA.Energy
open scoped Topology ENNReal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1650000

open Step61.Site.Fusion.Spin.MetricForm.Line
variable {m : ℕ → ℕ} {q : ∀ n, Coeff n (m n)} {μ : Measures m}
  {τ : Ends.Values m} {B : Ends.Bases m} {φ : ℝ} {ζ : ℂ}

def Expansion {n : ℕ} (M : ℕ) (x : State n) (A : Product.Physical n)
    (p : ℂ) (f h : ℕ → ℂ) : Prop :=
  (∀ j ≤ M+3, f j ≠ 0) ∧ h 0 * h (M+2) ≠ 0 ∧
    p = Inversion.normalized f h (M+2) ∧
    op A x = Inversion.normalized f h (M+2) • x

def TrigSums (e : SineEnds) (B : Ends.Bases m) (τ : Ends.Values m)
    (q : ∀ n, Coeff n (m n)) (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :=
  let v := e.start M ζ
  Expansion M (liftVector (B n i)) (e.pMatrix n M v)
    (e.P n (M+2) (SineEnds.rescale n (τ n i)) v)
    (values e.t (trigEquation e τ) q n i M ζ) (e.edge n v)

def OpenSums (e : RatEnds) (B : Ends.Bases m) (τ : Ends.Values m)
    (q : ∀ n, Coeff n (m n)) (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :=
  let v := Twisted.Linear.start M ζ
  Expansion M (liftVector (B n i)) (e.pMatrix n M v)
    (e.P n (M+2) (τ n i) v)
    (values 1 (openEquation e τ) q n i M ζ) (e.edge n v)

def TwistSums (φ : ℝ) (B : Ends.Bases m) (τ : Ends.Values m)
    (q : ∀ n, Coeff n (m n)) (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :=
  let v := Twisted.Linear.start M ζ
  Expansion M (liftVector (B n i)) (Twisted.Linear.pMatrix n (M+1) v φ)
    (Twisted.Linear.P φ n (M+2) (τ n i) v)
    (values 1 (twistEquation φ τ) q n i M ζ) (Twisted.Linear.edge φ n v)

/-- Rotation acts both on the spectral argument and on the coefficients.
The factor (-1)^j on the coefficient of degree j is included in rescaleQ. -/
theorem trig_values (e : SineEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :
    values e.t (trigEquation e τ) q n i M ζ =
      e.sample ((Q.openEnds n (m n) sinh cosh (SineEnds.rescale n (τ n i))
        e.η e.plus e.minus).eval (SineEnds.rescaleQ (q n i))) (e.start M ζ) := by
  funext j
  rw [values_eq,SineEnds.sample,← e.eval_mul_I]
  apply congrArg ((trigEquation e τ n i).eval (q n i))
  unfold SineEnds.u SineEnds.start SineEnds.η
  linear_combination ζ * I_mul_I

theorem open_values (e : RatEnds) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :
    values 1 (openEquation e τ) q n i M ζ =
      e.sample ((openEquation e τ n i).eval (q n i)) (Twisted.Linear.start M ζ) := by
  funext j
  rw [values_eq,RatEnds.sample]
  apply congrArg ((openEquation e τ n i).eval (q n i))
  simp only [RatEnds.u,Twisted.Linear.start,ofReal_one]
  ring

theorem twist_values (φ : ℝ) (τ : Ends.Values m) (q : ∀ n, Coeff n (m n))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (ζ : ℂ) :
    values 1 (twistEquation φ τ) q n i M ζ =
      (Twisted.grid 1).sample ((twistEquation φ τ n i).eval (q n i))
        (Twisted.Linear.start M ζ) := by
  simp [values,Twisted.start,Twisted.Linear.start,anisotropy]

theorem trig_at {e : SineEnds} (hc : TrigData e τ q μ)
    (hB : e.AllLevels B (fun n i => SineEnds.rescale n (τ n i)))
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (hζ : ζ ∈ e.domain)
    (hn : ∀ j ≤ M+3, values e.t (trigEquation e τ) q n i M ζ j ≠ 0) :
    TrigSums e B τ q n i M ζ := by
  have hv := ((e.in_strip M ζ).mpr hζ).1
  have hq := e.solution_scale (f:=τ n i) (q:=q n i) (L:=n) (hc.1.solution n i)
  unfold TrigSums
  rw [trig_values] at hn ⊢
  have he := e.spec_eq hv hq.2.1 (D:=M+2) hn
  refine ⟨hn,mul_ne_zero (e.edge_ne hv n 0) (e.edge_ne hv n (M+2)),?_,?_⟩
  · rw [SineEnds.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [hB.2.2 n i _ hv M,SineEnds.P,he 0 (M+2) (by omega),
    he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

theorem open_at {e : RatEnds} (hc : OpenData e τ q μ) (hB : e.AllLevels B τ)
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (hζ : ζ ∈ Twisted.Linear.domain)
    (hn : ∀ j ≤ M+3, values 1 (openEquation e τ) q n i M ζ j ≠ 0) :
    OpenSums e B τ q n i M ζ := by
  have hv := Twisted.Linear.start_re M hζ.1
  have hq := hc.1.solution n i
  unfold openEquation at hq
  unfold OpenSums
  rw [open_values] at hn ⊢
  have he := e.spec_eq hv hq.2.1 (D:=M+2) hn
  refine ⟨hn,mul_ne_zero (e.edge_ne hv n 0) (e.edge_ne hv n (M+2)),?_,?_⟩
  · rw [RatEnds.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
    rfl
  rw [hB.2.2 n i _ hv M,RatEnds.P,he 0 (M+2) (by omega),
    he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

theorem twist_at (hc : TwistData φ τ q μ) (hB : Twisted.Linear.Lines φ B τ)
    (n : ℕ) (i : Sector n (m n)) (M : ℕ) (hζ : ζ ∈ Twisted.Linear.domain)
    (hn : ∀ j ≤ M+3, values 1 (twistEquation φ τ) q n i M ζ j ≠ 0) :
    TwistSums φ B τ q n i M ζ := by
  have hv := Twisted.Linear.start_re M hζ.1
  have hq := hc.1.solution n i
  unfold twistEquation at hq
  unfold TwistSums
  rw [twist_values] at hn ⊢
  have he := Twisted.Linear.spec_eq hv hq.2.1 (K:=M+2) hn
  refine ⟨hn,mul_ne_zero (Twisted.Linear.edge_ne φ hv n 0)
    (Twisted.Linear.edge_ne φ hv n (M+2)),?_,?_⟩
  · rw [Twisted.Linear.P,he 0 (M+2) (by omega),he 1 (M+2) (by omega),
      zero_add,Nat.one_add]
    rfl
  rw [Twisted.Linear.p_eigen hv (hB n i).1,Twisted.Linear.P,
    he 0 (M+2) (by omega),he 1 (M+2) (by omega),zero_add,Nat.one_add]
  rfl

variable (ρ : Measure ℂ) [NullSingletonClass ρ]

theorem trig_sums {e : SineEnds} (hc : TrigData e τ q μ)
    (hB : e.AllLevels B (fun n i => SineEnds.rescale n (τ n i))) :
    ∀ᵐ ζ ∂ρ, ζ ∈ e.domain → ∀ n i M, TrigSums e B τ q n i M ζ := by
  filter_upwards [hc.1.nonzero e.t ρ] with ζ hz hr n i M
  exact trig_at hc hB n i M hr (fun j _ => hz n i M j)

theorem open_sums {e : RatEnds} (hc : OpenData e τ q μ) (hB : e.AllLevels B τ) :
    ∀ᵐ ζ ∂ρ, ζ ∈ Twisted.Linear.domain → ∀ n i M, OpenSums e B τ q n i M ζ := by
  filter_upwards [hc.1.nonzero 1 ρ] with ζ hz hr n i M
  exact open_at hc hB n i M hr (fun j _ => hz n i M j)

theorem twist_sums (hc : TwistData φ τ q μ) (hB : Twisted.Linear.Lines φ B τ) :
    ∀ᵐ ζ ∂ρ, ζ ∈ Twisted.Linear.domain → ∀ n i M, TwistSums φ B τ q n i M ζ := by
  filter_upwards [hc.1.nonzero 1 ρ] with ζ hz hr n i M
  exact twist_at hc hB n i M hr (fun j _ => hz n i M j)

#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.trig_values
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.open_values
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.twist_values
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.trig_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.open_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.twist_at
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.trig_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.open_sums
#print axioms XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint.twist_sums
end XXZ.AnnalsGibbs.Inversion.Reorder.Fusion.Selection.Joint
end
