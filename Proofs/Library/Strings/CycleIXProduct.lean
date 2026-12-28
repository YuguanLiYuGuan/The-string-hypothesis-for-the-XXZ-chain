import StringsIX.AxisPointwise
import AnnalsGibbs.Fusion

/-! Equation (cycle) in the fixed physical frame. On regular samples
use the finite sum identity of AnnalsGibbs.Fusion. Shift the center,
keeping the frame fixed, and use continuity of the fused eigenvalues
to remove every condition on zeros of Baxter samples. -/
noncomputable section
namespace XXZ.StringsIX.Resonance.Model
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 460000
variable (c : Model)

variable {V : c.Basis} {f : c.Eigenvalues} {a : c.Polys}

theorem cycle_regular (hf : Fixed c.per c.L c.N c.t c.b c.d V f a)
    (i : c.Site) (hr : c.RegularAt (a i) c.w) :
    c.product (f i) =
      (1+c.omega*c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 0) *
      (1+c.omega*c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 c.s) := by
  let u : ℂ → c.QVec := fun _ => a i
  have ht : (Selection.equation c.per c.L c.N c.t c.b c.d (f i)).TQ
      (c.poly (u (c.arc c.t))) := by
    rw [← c.poly_eval c.t (f i)]
    exact (hf i).2.2.1
  have hq : ∀ j ≤ c.s+1, c.sample u (c.atW c.t 0) j ≠ 0 := by
    rw [c.atW0]
    exact c.sample_ne hr
  have hs (j : ℕ) : c.sample u 0 (j+c.s) = c.omega * c.sample u 0 j := by
    have h := c.sample_period u 0 0 j
    rw [add_zero] at h
    exact h
  have ha := hs 0
  have hb := hs 1
  rw [zero_add] at ha
  rw [Nat.one_add] at hb
  have hn : ∀ j ≤ c.s+1, c.sample u 0 j ≠ 0 := by rwa [c.atW0] at hq
  have hp := Inversion.cycle c.hs c.sign (c.h_ne 0) (c.h_ne c.s)
    (hn 0 (by omega)) (hn 1 (by omega)) ha hb
  have ht' := c.spec_sum (a:=u) ht c.x0_off hq
  have h1 : 1+(c.s-1) = c.s := by have := c.hs; omega
  rw [c.product_spec,ht' 0 c.s (by omega),ht' 1 c.s (by omega),
    ht' 1 (c.s-1) (by omega),c.atW0,zero_add,h1,Nat.one_add]
  simpa only [Inversion.normalized,← mul_div_assoc] using hp

def cycleFactor (τ : ℂ → ℂ) (j : ℕ) :=
  1 + c.omega*c.spec c.t τ 0 1 (c.s-1)/c.h 0 j

theorem cont_cycleFactor {τ : ℂ → ℂ} (ht : ∀ u, AnalyticAt ℂ τ u) (j : ℕ) :
    ContinuousAt (fun z => (c.slide z).cycleFactor τ j) 0 := by
  have hx := c.cont_spec ht 1 (c.s-1)
  have ho : ContinuousAt (fun _ : ℂ => c.omega) 0 := continuousAt_const
  have hu : ContinuousAt (fun _ : ℂ => (1:ℂ)) 0 := continuousAt_const
  exact hu.add ((ho.mul hx).div (c.cont_h j) ((c.slide 0).h_ne j))

theorem cycle_punctured (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    ∀ᶠ z in 𝓝[≠] (0:ℂ), (c.slide z).product (f i) =
      (c.slide z).cycleFactor (f i) 0 * (c.slide z).cycleFactor (f i) c.s := by
  filter_upwards [c.punctured_regular hf] with z hz
  exact (c.slide z).cycle_regular hf i (hz i)

theorem cycle (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.product (f i) =
      (1+c.omega*c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 0) *
      (1+c.omega*c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 c.s) := by
  have h := c.cont_cycleFactor (hf.analytic i)
  have he : (c.slide 0).product (f i) =
      (c.slide 0).cycleFactor (f i) 0 * (c.slide 0).cycleFactor (f i) c.s :=
    at_zero (g:=fun z => (c.slide z).product (f i))
      (h:=fun z => (c.slide z).cycleFactor (f i) 0 * (c.slide z).cycleFactor (f i) c.s)
      (c.cont_product (hf.analytic i)) ((h 0).mul (h c.s)) (c.cycle_punctured hf i)
  rw [c.slide_zero] at he
  exact he

/-- The scalar used with the lower term X = C / h₀ is the inverse
of the multiplier m = hₛ / h₀. No cancellation of C is required. -/
theorem cycle_scaled (hf : Fixed c.per c.L c.N c.t c.b c.d V f a) (i : c.Site) :
    c.product (f i) =
      (1+c.omega*(c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 0)) *
      (1+c.m⁻¹*(c.omega*(c.spec c.t (f i) 0 1 (c.s-1)/c.h 0 0))) := by
  rw [c.cycle hf i,c.edge_relation]
  simp only [div_eq_mul_inv,mul_inv]
  ring

theorem cycle_selected (S : c.Choice) (i : c.Site) :
    c.product (S.τ i) =
      (1+c.omega*c.spec c.t (S.τ i) 0 1 (c.s-1)/c.h 0 0) *
      (1+c.omega*c.spec c.t (S.τ i) 0 1 (c.s-1)/c.h 0 c.s) :=
  c.cycle S.joint i

#print axioms XXZ.StringsIX.Resonance.Model.cycle_regular
#print axioms XXZ.StringsIX.Resonance.Model.cont_cycleFactor
#print axioms XXZ.StringsIX.Resonance.Model.cycle_punctured
#print axioms XXZ.StringsIX.Resonance.Model.cycle
#print axioms XXZ.StringsIX.Resonance.Model.cycle_scaled
#print axioms XXZ.StringsIX.Resonance.Model.cycle_selected
end XXZ.StringsIX.Resonance.Model
end
