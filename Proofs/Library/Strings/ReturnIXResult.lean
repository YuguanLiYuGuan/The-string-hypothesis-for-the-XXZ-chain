import StringsIX.ReturnIXIdentify
import StringsIX.ReturnIXDifferential

/-! Finite decomposition of M₁′ in the prescribed sector.
The coefficient of the zero-height returns is m and that of the
height-s returns is one. The remaining sums are kept as actual
derivatives of physical matrix products. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion.Reorder AnnalsGibbs.Inversion.Reorder.Fusion
open Step61.Site.Fusion Step61.Site.Fusion.Spin Step61.Site.Fusion.Spin.Pass
open Complex Filter Matrix
open scoped Topology
set_option maxHeartbeats 470000
variable (c : Model)

def exceptTwo {ι : Type} [Fintype ι] [DecidableEq ι] (a b : ι) :=
  (Finset.univ.erase a).erase b

private theorem take_two {ι : Type} [Fintype ι] [DecidableEq ι] {a b : ι}
    (h : b ≠ a) (f : ι → c.Mat) :
    ∑ i, f i = f a + (f b + ∑ i ∈ exceptTwo a b, f i) := by
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
  rw [exceptTwo,Finset.add_sum_erase _ _ hb,Finset.add_sum_erase _ _ (Finset.mem_univ a)]

def sameEnd (a : Bool) := (c.terminal a,c.terminal a)
def perRest : c.Mat := ∑ i ∈ exceptTwo (c.terminal false) (c.terminal true),
  c.sectorPart (derivM (c.perTerm i))
def openRest : c.Mat := ∑ ij ∈ exceptTwo (c.sameEnd false) (c.sameEnd true),
  c.sectorPart (derivM (c.opTerm ij))

def allReturns (a : Bool) : c.Mat :=
  if c.per then c.directSum a else c.reflectedSum a + c.directSum a
def boundarySlope := if c.per then (0:ℂ) else c.endSlope false + c.endSlope true
def auxiliaryRest := if c.per then c.perRest else c.openRest

theorem periodic_trace (hp : c.per) :
    c.sectorPart (derivM c.traceD) =
      c.m • c.directSum false + c.directSum true + c.perRest := by
  have hd : c.traceD = (fun z => ∑ i, c.perTerm i z) := by funext z; simp [traceD,hp]
  have hn : c.terminal true ≠ c.terminal false := c.terminal_ne false
  rw [hd,c.sector_deriv_sum c.perTerm c.a_perTerm,c.take_two hn,c.perTerm_end hp,
    c.perTerm_end hp,← add_assoc]
  simp [endWeight,perRest]

theorem open_trace (hp : c.per = false) :
    c.sectorPart (derivM c.traceD) =
      c.m • (c.reflectedSum false + c.directSum false) +
      (c.reflectedSum true + c.directSum true) +
      (c.endSlope false + c.endSlope true) • (1:c.Mat) + c.openRest := by
  have hd : c.traceD = (fun z => ∑ ij, c.opTerm ij z) := by funext z; simp [traceD,hp]
  have hn : c.sameEnd true ≠ c.sameEnd false := fun h => c.terminal_ne false (congrArg Prod.fst h)
  rw [hd,c.sector_deriv_sum c.opTerm c.a_opTerm,c.take_two hn]
  have he (a : Bool) : c.sectorPart (derivM (c.opTerm (c.sameEnd a))) =
      c.endSlope a • (1:c.Mat) + c.endWeight a • (c.reflectedSum a + c.directSum a) :=
    c.opTerm_end hp a
  rw [he,he,add_smul]
  simp only [endWeight,Bool.false_eq_true,ite_false,ite_true,one_smul,openRest]
  abel

theorem trace_returns : c.sectorPart (derivM c.traceD) =
    c.m • c.allReturns false + c.allReturns true +
      c.boundarySlope • (1:c.Mat) + c.auxiliaryRest := by
  cases hp : c.per
  · simp only [c.open_trace hp,boundarySlope,allReturns,auxiliaryRest,hp,
      Bool.false_eq_true,ite_false]
  simp only [c.periodic_trace hp,boundarySlope,allReturns,auxiliaryRest,hp,
    ite_true,zero_smul,add_zero]

theorem M_deriv : derivM c.M = c.sectorPart (derivM c.traceD) - derivM c.cutC := by
  ext i j
  have h : (fun z => c.M z i j) =ᶠ[𝓝 (0:ℂ)]
      (fun z => c.traceD z (c.wordAt i) (c.wordAt j) - c.cutC z i j) :=
    c.M_trace.mono fun _ he => congrArg (fun A => A i j) he
  exact h.deriv_eq.trans
    (((c.a_traceD _ _).differentiableAt.hasDerivAt.sub
      (c.a_cutC i j).differentiableAt.hasDerivAt).deriv)

theorem M_returns : derivM c.M =
    c.m • c.allReturns false + c.allReturns true +
      c.boundarySlope • (1:c.Mat) + c.auxiliaryRest - derivM c.cutC := by
  rw [c.M_deriv,c.trace_returns]

theorem cutC_two (hs : c.s = 2) (κ : ℂ) :
    c.cutC κ = ((c.leading κ)⁻¹*c.h (κ,-κ) 1) • (1:c.Mat) := by
  rw [cutC,show c.s-1 = 1 by omega,c.fused_one,smul_smul]

#print axioms XXZ.StringsIX.Resonance.Model.periodic_trace
#print axioms XXZ.StringsIX.Resonance.Model.open_trace
#print axioms XXZ.StringsIX.Resonance.Model.trace_returns
#print axioms XXZ.StringsIX.Resonance.Model.M_deriv
#print axioms XXZ.StringsIX.Resonance.Model.M_returns
#print axioms XXZ.StringsIX.Resonance.Model.cutC_two
end XXZ.StringsIX.Resonance.Model
end
