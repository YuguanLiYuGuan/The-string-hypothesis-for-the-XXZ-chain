import StringsIX.SourceIXHeights
import StringsIX.HighestIXRecover

/-! The two scalar values in the closure are eigenvalues on the same deformed line. -/
noncomputable section
namespace XXZ.StringsIX.Highest.Join
open Complex Finset Step61.Site.Fusion Bethe
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Ends QtmClose Terminal Filter
open scoped Topology
set_option maxHeartbeats 1500000

variable (c : Resonance.Model) {n : ℕ}


open Matrix
open Step61.Site.Fusion.Spin hiding localAction

theorem raw_eq (z : ℝ) (p : Param n) (m : ℕ) (t : ℂ)
    (w : Vec c n) (i : Highest.Space c n) :
    raw c p.1 (t+Exchange.offset c p.1) (along c p.2 t) w i z m =
      twist z m * fusedVector c z p m t w i := by
  have ho (l : List (Sites n)) (u : Sites n → ℂ) (f : Aux (Sites n)) :
      ordered sinh m (c.eta 0) u l f =
      Step61.Site.Fusion.pass m (c.eta 0) u l f := by
    induction l with
    | nil => rfl
    | cons j l ih =>
      rw [Step61.Site.Fusion.pass,←ih]
      rfl
  simp only [raw,Ends.close,thermalStep,ho,fusedVector,row,part,onOne,operation,Finset.sum_apply,
    Matrix.mulVec,dotProduct,blockEntry,passOne]
  rfl

theorem raw_line {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ m t (i : Highest.Space c n),
    raw c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (a.line p) i z m =
      raw c p.1 (t+Exchange.offset c p.1) (along c p.2 t) (a.line p)
        (distinguished c n) z m * a.line p i := by
  filter_upwards [all_heights a] with p h m t i
  rw [raw_eq,raw_eq,mul_assoc,congrFun (h m t) i,Pi.smul_apply,smul_eq_mul]

theorem terminal_line {c : Resonance.Model} {z : ℝ} (a : Branch c z n) :
    ∀ᶠ p in 𝓝 0, ∀ y (i : Highest.Space c n),
    upper c (c.w-y) (sitesAt c y p.2) (a.line p) i z p.1 =
      topValue c a (c.w-y) (sitesAt c y p.2) p.2 p.1 * a.line p i ∧
    innerTrace c (c.w-y) (sitesAt c y p.2) (a.line p) i z p.1 =
      lowValue c a (c.w-y) (sitesAt c y p.2) p.2 p.1 * a.line p i := by
  filter_upwards [raw_line a] with p h y i
  let t := (-y - (c.s:ℂ)*c.eta 0)/2
  have hv : t + Exchange.offset c p.1 = base c (c.w-y) p.1 := by
    unfold t Exchange.offset Ends.base
    ring
  have hu : along c p.2 t = sitesAt c y p.2 := by
    funext j
    simp only [along,t,sitesAt,shifted,shift_eta]
    ring
  have hv' : t+c.eta 0+Exchange.offset c p.1 = base c (c.w-y) p.1+c.eta 0 := by
    rw [←hv];ring
  have hu' : along c p.2 (t+c.eta 0) = fun j => sitesAt c y p.2 j+c.eta 0 := by
    rw [←hu]
    funext j
    unfold along
    ring
  have h₁ := h c.s t i
  have h₂ := h (c.s-2) (t+c.eta 0) i
  rw [hu,hv] at h₁
  rw [hu',hv'] at h₂
  simp only [topValue,lowValue,upper,innerTrace,Prod.mk.eta,h₁,h₂,div_mul_eq_mul_div]
  exact ⟨True.intro,True.intro⟩

#print axioms raw_eq
#print axioms raw_line
#print axioms terminal_line
end XXZ.StringsIX.Highest.Join
end
