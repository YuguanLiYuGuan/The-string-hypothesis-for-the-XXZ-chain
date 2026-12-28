import StringsIX.RatDifferentResult

/-! The impurity limit is only given where g_d ≠ 0. Allow arbitrary
values elsewhere. For the calculation at b=0 choose the extension
by the constant trace, without changing any local premise. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 700000
variable {a c b : ℂ} {f g E : ℂ → ℂ}
open Impurity
variable {W : Q.Weights} {t : ℝ} {P : Source W t} {s : Shape} {T : ℝ → ℝ}

theorem Good.eventually {d : ℕ} {y : ℂ} (h : Good W d y) :
    ∀ᶠ z in 𝓝 y, Good W d z := by
  have hp : ContinuousAt (fun z => phi W (-z+d*W.η)) y :=
    (phi_analytic W _).continuousAt.comp (f:=fun z => -z+d*W.η)
      (continuousAt_id.neg.add continuousAt_const)
  have hm : ContinuousAt (fun z => phi W (-z-d*W.η)) y :=
    (phi_analytic W _).continuousAt.comp (f:=fun z => -z-d*W.η)
      (continuousAt_id.neg.sub continuousAt_const)
  exact (hp.eventually_ne h.1).and (hm.eventually_ne h.2)

namespace Source
open scoped Classical
variable (P) (z : ℝ)

def values (u : ℝ) (d : ℕ) (y : ℂ) :=
  if Good W d y then P.Z u d y else (trace z d:ℂ)

theorem values_eq {d : ℕ} {y : ℂ} (h : Good W d y) (u : ℝ) :
    P.values z u d y = P.Z u d y := ite_eq_left h

def extend : Source W t where
  Z := P.values z
  Zb := P.Zb
  analytic := fun d y h => ⟨(P.analytic d y h).1.congr
    (h.eventually.mono fun _ hw => (P.values_eq z hw t).symm),(P.analytic d y h).2⟩
  nontrivial := by
    intro d hd
    obtain ⟨y,hy,hn⟩ := P.nontrivial d hd
    exact ⟨y,hy,by rwa [P.values_eq z hy]⟩
  deriv := fun d y h => (P.deriv d y h).congr_of_eventuallyEq
    (Eventually.of_forall fun u => P.values_eq z h u)

theorem extend_eq {d : ℕ} {y : ℂ} (h : Good W d y) (u : ℝ) :
    (P.extend z).Z u d y = P.Z u d y := P.values_eq z h u

theorem extend_minor {i j : ℤ} (hij : i ≤ j) {y : ℂ} (hi : clean W i y) (hj : clean W j y)
    (u : ℝ) : minor ((P.extend z).Z u) W.η i j y = minor (P.Z u) W.η i j y :=
  P.extend_eq z (good_pair hij hi hj) u

theorem extend_trace (h : ∀ d y, Good W d y → P.Z t d y = (trace z d:ℂ)) :
    ∀ d y, (P.extend z).Z t d y = (trace z d:ℂ) := by
  intro d y
  change P.values z t d y = _
  rw [values]
  split
  · exact h d y ‹_›
  rfl

variable {P}

theorem Identities.extend (h : P.Identities) : (P.extend z).Identities where
  one := by
    intro y hy
    filter_upwards [h.one y hy] with u hu
    rw [P.extend_eq z hy,hu]
  plucker := by
    intro i j k l hij hjk hkl y hi hj hk hl
    filter_upwards [h.plucker i j k l hij hjk hkl y hi hj hk hl] with u hu
    rw [P.extend_minor z (hij.trans hjk) hi hk,P.extend_minor z (hjk.trans hkl) hj hl,
      P.extend_minor z ((hij.trans hjk).trans hkl) hi hl,P.extend_minor z hjk hj hk,
      P.extend_minor z hkl hk hl,P.extend_minor z hij hi hj]
    exact hu

end Source

theorem Shape.Equation.extend (h : s.Equation P T) (z : ℝ) : s.Equation (P.extend z) T := by
  intro x hr
  obtain ⟨L,hd,he⟩ := h x hr
  refine ⟨L,hd,?_⟩
  filter_upwards [he] with u hu
  obtain ⟨a,b,c,d⟩ := s.coordinates ((P.extend z).Z u) W.η x
  obtain ⟨a',b',c',d'⟩ := s.coordinates (P.Z u) W.η x
  rw [←a,←b,←c,←d,
    P.extend_minor z (show (s.v:ℤ) ≤ s.D by exact_mod_cast s.v_lt.le) hr.2.1 hr.2.2.1,
    P.extend_minor z (show (s.D:ℤ) ≤ s.d by exact_mod_cast s.D_lt.le) hr.2.2.1 hr.2.2.2,
    P.extend_minor z (show (0:ℤ) ≤ s.d by omega) hr.1 hr.2.2.2,
    P.extend_minor z (show (0:ℤ) ≤ s.v by omega) hr.1 hr.2.1,
    a',b',c',d']
  exact hu

#print axioms XXZ.AnnalsGibbs.Distinct.Good.eventually
#print axioms XXZ.AnnalsGibbs.Distinct.Source.extend
#print axioms XXZ.AnnalsGibbs.Distinct.Source.extend_trace
#print axioms XXZ.AnnalsGibbs.Distinct.Source.Identities.extend
#print axioms XXZ.AnnalsGibbs.Distinct.Shape.Equation.extend
end XXZ.AnnalsGibbs.Distinct
end
