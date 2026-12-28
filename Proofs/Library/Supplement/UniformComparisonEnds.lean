import AFRUExpand
/-! Continuity of the two open-chain weights as the fields vary.
The common expressions are definitionally equal to those in
FuseVIIMatrix, OpEdges and OpRatEdges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.ambiguousOpen false
set_option maxHeartbeats 550000
noncomputable section
open Filter MeasureTheory Set
open scoped Topology Real ENNReal ComplexConjugate Matrix.Norms.L2Operator MatrixOrder ComplexOrder InnerProductSpace
namespace XXZ.AnnalsGibbs.TBA.Bridge.Steps
open Gibbs Gibbs.Bond StringsIX.SlopeIX Inversion Inversion.Reorder
open Inversion.Reorder.Fusion.Selection (Frame Values lifted)
open Inversion.Reorder.Fusion
open Q.Generic (spinBasis)
open Matrix WithLp

open Finset
open Q.Generic.ABA
open Step61.Site.Fusion

variable {T : Type} [TopologicalSpace T] {a g : T → ℝ} {V : T → ℂ}


abbrev Boxes (β : ℝ) (K : Set ℂ) := K × Set.Icc (-β) β × Set.Icc (-β) β

namespace EndWeights
variable (s c : ℂ → ℂ) (η : ℂ) (p q : ℝ) (v : ℂ)

def u (j : ℕ) := v + j * η
def r (j : ℕ) := ∏ k ∈ range j,
  Q.ends s c η p q (u η v k) / Q.ends s c η p q (-u η v k)
def coeff (j : ℕ) := r s c η p q v j * s (2*u η v j) / Q.ends s c η p q (-u η v j)

def weight (i m : ℕ) (k l : Fin (m+1)) :=
  (r s c η p q v i * s (2*u η v i + m*η) *
    (∏ n ∈ range m, Q.boundary s c η q (u η v (i+n)) * Q.boundary s c η p (u η v (i+n+1))) /
    ∏ n ∈ range (m+1), Q.ends s c η p q (-u η v (i+n))) *
  (∏ n ∈ range k.val, Q.boundary s c η p (-u η v (i+(m-n))) / Q.boundary s c η p (u η v (i+n+1))) *
  (∏ n ∈ range l.val, Q.boundary s c η q (-u η v (i+n)) / Q.boundary s c η q (u η v (i+(m-1-n))))

theorem vary (hs : Continuous s) (hc : Continuous c) (ha : Continuous a)
    (hg : Continuous g) (hV : Continuous V)
    (h1 : ∀ t j, Q.ends s c η (a t) (g t) (-u η (V t) j) ≠ 0)
    (h2 : ∀ t j (d : ℝ), Q.boundary s c η d (u η (V t) j) ≠ 0) :
    (∀ j, Continuous fun t => coeff s c η (a t) (g t) (V t) j) ∧
    (∀ i m k l, Continuous fun t => weight s c η (a t) (g t) (V t) i m k l) := by
  have hu (j : ℕ) : Continuous fun t => u η (V t) j := by unfold u; fun_prop
  have hb {d : T → ℝ} {U : T → ℂ} (hd : Continuous d) (hU : Continuous U) :
      Continuous fun t => Q.boundary s c η (d t) (U t) := by unfold Q.boundary; fun_prop
  have hb' {U : T → ℂ} (hU : Continuous U) :
      Continuous fun t => Q.ends s c η (a t) (g t) (U t) :=
    (hb ha hU).mul (hb hg hU)
  have hr (j : ℕ) : Continuous fun t => r s c η (a t) (g t) (V t) j :=
    continuous_finsetProd _ fun n _ => (hb' (hu n)).div (hb' (hu n).neg) (fun t => h1 t n)
  constructor
  · intro j
    exact ((hr j).mul (hs.comp (continuous_const.mul (hu j)))).div
      (hb' (hu j).neg) (fun t => h1 t j)
  intro i m k l
  have ht := continuous_finsetProd (range m) fun n _ =>
    (hb hg (hu (i+n))).mul (hb ha (hu (i+n+1)))
  have hd := continuous_finsetProd (range (m+1)) fun n _ => hb' (hu (i+n)).neg
  have hw : Continuous fun t => s (2*u η (V t) i + m*η) :=
    hs.comp ((continuous_const.mul (hu i)).add continuous_const)
  have hp := (((hr i).mul hw).mul ht).div hd (fun t =>
    prod_ne_zero_iff.mpr fun n _ => h1 t (i+n))
  have hl := continuous_finsetProd (range k.val) fun n _ =>
    (hb ha (hu (i+(m-n))).neg).div (hb ha (hu (i+n+1))) (fun t => h2 t _ _)
  have hr' := continuous_finsetProd (range l.val) fun n _ =>
    (hb hg (hu (i+n)).neg).div (hb hg (hu (i+(m-1-n)))) (fun t => h2 t _ _)
  exact (hp.mul hl).mul hr'

theorem rat (ha : Continuous a) (hg : Continuous g) (hV : Continuous V) (hv : ∀ t, (V t).re ≠ 0) :
    (∀ j, Continuous fun t => (RatEnds.mk (a t) (g t)).coeff (V t) j) ∧
    (∀ i m k l, Continuous fun t => (RatEnds.mk (a t) (g t)).weight (V t) i m k l) := by
  refine vary (Limit.s 0) (Limit.c 0) Complex.I (by rw [Limit.s_zero]; fun_prop)
    (by rw [Limit.c_zero]; fun_prop) ha hg hV ?_ ?_
  · exact fun t j => (RatEnds.mk (a t) (g t)).reflected_ne (hv t) j
  · intro t j d
    exact (RatEnds.mk (a t) (g t)).b_ne d (by simpa [u] using hv t)

theorem plane (α : ℝ) (ha : Continuous a) (hg : Continuous g) (hV : Continuous V)
    (hv : ∀ t, (V t).re ≠ 0) :
    (∀ j, Continuous fun t => (Ends.mk α (a t) (g t)).coeff (V t) j) ∧
    (∀ i m k l, Continuous fun t => (Ends.mk α (a t) (g t)).weight (V t) i m k l) := by
  refine vary Complex.sinh Complex.cosh (Complex.I*α) (by fun_prop) (by fun_prop)
    ha hg hV ?_ ?_
  · exact fun t j => (Ends.mk α (a t) (g t)).reflected_ne (hv t) j
  · intro t j d
    exact (Ends.mk α (a t) (g t)).b_ne d (by simpa [u] using hv t)

theorem sine (α : ℝ) (ha : Continuous a) (hg : Continuous g) (hV : Continuous V)
    (hv : ∀ t, Real.sin (2*(V t).im) ≠ 0) :
    (∀ j, Continuous fun t => (SineEnds.mk α (a t) (g t)).coeff (V t) j) ∧
    (∀ i m k l, Continuous fun t => (SineEnds.mk α (a t) (g t)).weight (V t) i m k l) := by
  refine vary Complex.sinh Complex.cosh α (by fun_prop) (by fun_prop)
    ha hg hV ?_ ?_
  · exact fun t j => (SineEnds.mk α (a t) (g t)).reflected_ne (hv t) j
  · intro t j d
    exact (SineEnds.mk α (a t) (g t)).b_ne d (by simpa [u] using hv t)

#print axioms vary
#print axioms rat
#print axioms plane
#print axioms sine
end EndWeights
end XXZ.AnnalsGibbs.TBA.Bridge.Steps
end
