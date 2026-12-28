import StringsIX.AxisMatrices
import StringsIX.AxisBaxter

/-! On a physical eigenline the matrix recurrence reduces to the scalar
recurrence of the periodic or open chain. Its solution by the finite
sum is used only where the finitely many denominators are nonzero. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
variable (c : Model)

def spec (r : ℝ) (τ : ℂ → ℂ) (v : ℂ) (i n : ℕ) :=
  if c.per then Twisted.spec r c.b c.L τ (c.x v) i n
  else (c.ends r).spec c.L τ (c.x v) i n

def product (τ : ℂ → ℂ) :=
  if c.per then Twisted.P c.t c.b c.L c.s τ (c.w/2)
  else (c.ends c.t).P c.L c.s τ (c.w/2)

theorem spec_value (r : ℝ) (τ : ℂ → ℂ) (v : ℂ) (i n : ℕ) :
    value (c.h (c.atW r v)) (τ ∘ (c.ends r).u (c.x v))
      (c.upper (c.atW r v)) (c.lower (c.atW r v)) i n = c.spec r τ v i n := by
  rw [funext (c.h_at r v),funext (c.upper_at r v),funext (c.lower_at r v)]
  unfold spec
  cases hp : c.per <;> rfl

theorem spec_sum {r : ℝ} {τ : ℂ → ℂ} {a : ℂ → c.QVec} {v : ℂ}
    (ht : (Selection.equation c.per c.L c.N r c.b c.d τ).TQ (c.poly (a (c.arc r))))
    (hv : (c.x v).re ≠ 0) (hq : ∀ j ≤ c.s+1, c.sample a (c.atW r v) j ≠ 0)
    (i n : ℕ) (hn : i+n ≤ c.s+1) :
    c.spec r τ v i n = Inversion.F (c.sample a (c.atW r v)) (c.h (c.atW r v)) i (i+n) := by
  rw [funext (c.h_at r v),funext (c.sample_at a r v)]
  simp only [sample_at] at hq
  unfold spec
  by_cases hp : c.per
  · simp only [Selection.equation,ite_eq_left hp] at ht ⊢
    exact Twisted.spec_eq (α:=r) (φ:=c.b) (K:=c.s) hv ht hq i n hn
  simp only [Selection.equation,ite_eq_right hp] at ht ⊢
  exact (c.ends r).spec_eq (D:=c.s) hv ht hq i n hn

theorem real_action {r : ℝ} {a : ℂ → c.QVec} {v : ℂ} {x : c.Site → ℂ}
    (h : c.Joint r x (a (c.arc r))) (hv : (c.x v).re ≠ 0)
    (hq : ∀ j ≤ c.s+1, c.sample a (c.atW r v) j ≠ 0) (i n : ℕ) (hn : i+n ≤ c.s+1) :
    c.fused (c.atW r v) i n *ᵥ x =
      Inversion.F (c.sample a (c.atW r v)) (c.h (c.atW r v)) i (i+n) • x := by
  obtain ⟨τ,hx,ht⟩ := h
  have hh (j) : c.T (c.atW r v) j *ᵥ x = (τ ∘ (c.ends r).u (c.x v)) j • x := by
    rw [T_at]; exact hx _
  rw [c.action hh,c.spec_value,c.spec_sum ht hv hq i n hn]

theorem product_spec (τ : ℂ → ℂ) :
    c.product τ = c.spec c.t τ 0 0 c.s * c.spec c.t τ 0 1 c.s / (c.h 0 0 * c.h 0 c.s) := by
  rw [← c.atW0,c.h_at,c.h_at]
  unfold product spec
  rw [c.x0]
  by_cases hp : c.per
  · simp only [ite_eq_left hp]; rfl
  simp only [ite_eq_right hp]; rfl

theorem product_sum {τ : ℂ → ℂ} {a : ℂ → c.QVec}
    (ht : (Selection.equation c.per c.L c.N c.t c.b c.d τ).TQ (c.poly (a 0)))
    (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0) (hr : c.RegularAt (a 0) c.w) :
    c.product τ = ((c.row a ha hr).f 0 c.s 0 * (c.row a ha hr).f 1 (c.s+1) 0 /
      (c.h 0 0 * c.h 0 c.s)) := by
  have hq : ∀ j ≤ c.s+1, c.sample a (c.atW c.t 0) j ≠ 0 := by
    rw [c.atW0]
    exact c.sample_ne hr
  rw [← c.arc_zero] at ht
  rw [product_spec,c.spec_sum ht c.x0_off hq 0 c.s (by omega),
      c.spec_sum ht c.x0_off hq 1 c.s (by omega),c.atW0,zero_add,Nat.add_comm 1]
  rfl

theorem regular_near {a : ℂ → c.QVec} (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) :
    ∀ᶠ z in 𝓝 (0:ℂ × ℂ), ∀ j ≤ c.s+1, c.sample a z j ≠ 0 := by
  have hn (j : Fin (c.s+2)) : ∀ᶠ z in 𝓝 (0:ℂ × ℂ), c.sample a z j ≠ 0 :=
    (c.a_sample ha j).continuousAt.eventually_ne (c.sample_ne hr j (by omega))
  filter_upwards [eventually_all.mpr hn] with z hz j hj
  exact hz ⟨j,by omega⟩

#print axioms XXZ.StringsIX.Resonance.Model.real_action
#print axioms XXZ.StringsIX.Resonance.Model.product_sum
#print axioms XXZ.StringsIX.Resonance.Model.regular_near
end Model
end XXZ.StringsIX.Resonance
end

/-! Continue the action of the two fused matrices D and C along the
complex variation of η. The identity theorem is applied entrywise,
using the same interval of real angles for the moving observation point. -/
noncomputable section
namespace XXZ.StringsIX.Resonance
open AnnalsGibbs AnnalsGibbs.Inversion AnnalsGibbs.Inversion.Reorder.Fusion
open AnnalsGibbs.Inversion.Reorder.Fusion.Selection
open AnnalsGibbs.Q.Generic AnnalsGibbs.Q.Generic.ABA AnnalsGibbs.Q.Generic.ABA.Energy
open Filter Matrix Complex
open scoped Topology
set_option maxHeartbeats 650000
namespace Model
variable (c : Model) {a : ℂ → c.QVec} {x : ℂ → c.Site → ℂ}

theorem a_sum (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) (i j : ℕ) (hj : j ≤ c.s+1) :
    AnalyticAt ℂ ((c.row a ha hr).f i j) 0 := by
  change AnalyticAt ℂ (fun z => Inversion.F (c.sample a z) (c.h z) i j) 0
  unfold Inversion.F
  apply ((c.a_sample ha i).mul (c.a_sample ha j)).mul
  apply Finset.analyticAt_fun_sum
  intro k hk
  have hl := (Finset.mem_Ico.mp hk).2
  exact (c.a_h k).div ((c.a_sample ha k).mul (c.a_sample ha (k+1)))
    (mul_ne_zero (c.sample_ne hr k (by omega)) (c.sample_ne hr (k+1) (by omega)))

theorem spectral_action (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) (h : c.Joint c.t (x 0) (a 0))
    (i n : ℕ) (hn : i+n ≤ c.s+1) :
    ∀ᶠ z in 𝓝 (0:ℂ), c.fused (0,z) i n *ᵥ x 0 = (c.row a ha hr).f i (i+n) (0,z) • x 0 := by
  have ht : Tendsto (fun z => c.atW c.t z) (𝓝 (0:ℂ)) (𝓝 0) := by
    rw [← c.atW0]
    exact (show Continuous (fun z => c.atW c.t z) by unfold atW; fun_prop).tendsto _
  have h' : c.Joint c.t (x 0) (a (c.arc c.t)) := by rwa [arc_zero]
  filter_upwards [ht.eventually (c.regular_near ha hr),c.x_ne] with z hz hv
  have he := c.real_action h' hv hz i n hn
  rw [atW,arc_zero] at he
  exact he

theorem moving_action (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) (hx : ∀ j, AnalyticAt ℂ (fun z => x z j) 0)
    (h : ∀ᶠ r in 𝓝 c.t, c.Joint r (x (c.arc r)) (a (c.arc r)))
    (i n : ℕ) (hn : i+n ≤ c.s+1) :
    ∀ᶠ z in 𝓝 (0:ℂ), c.fused (z,-z) i n *ᵥ x z =
      (c.row a ha hr).f i (i+n) (z,-z) • x z := by
  have hm : Tendsto (fun r => -c.arc r) (𝓝 c.t) (𝓝 0) := by
    simpa only [neg_zero] using c.arc_tendsto.neg
  have ht : Tendsto (fun r => c.atW r (-c.arc r)) (𝓝 c.t) (𝓝 0) :=
    c.arc_tendsto.prodMk_nhds hm
  have phys : ∀ᶠ r in 𝓝 c.t, c.fused (c.arc r,-c.arc r) i n *ᵥ x (c.arc r) =
      (c.row a ha hr).f i (i+n) (c.arc r,-c.arc r) • x (c.arc r) := by
    filter_upwards [ht.eventually (c.regular_near ha hr),hm.eventually c.x_ne,h] with r hz hv hj
    exact c.real_action hj hv hz i n hn
  have aa (l m) : AnalyticAt ℂ (fun z : ℂ => c.fused (z,-z) i n l m) 0 :=
    (c.a_fused i n l m).comp_of_eq (f:=fun z : ℂ => (z,-z)) (by fun_prop) (by simp)
  have ab : AnalyticAt ℂ (fun z : ℂ => (c.row a ha hr).f i (i+n) (z,-z)) 0 :=
    (c.a_sum ha hr i (i+n) hn).comp_of_eq (f:=fun z : ℂ => (z,-z))
      (by fun_prop) (by simp)
  simp only [funext_iff]
  apply eventually_all.mpr
  intro l
  apply c.identity
  · simp only [mulVec,dotProduct]
    exact Finset.analyticAt_fun_sum _ fun k _ => (aa l k).mul (hx k)
  · exact ab.mul (hx l)
  exact phys.mono fun _ he => congrFun he l

theorem M_action (ha : ∀ k, AnalyticAt ℂ (fun z => a z k) 0)
    (hr : c.RegularAt (a 0) c.w) (hx : ∀ j, AnalyticAt ℂ (fun z => x z j) 0)
    (h : ∀ᶠ r in 𝓝 c.t, c.Joint r (x (c.arc r)) (a (c.arc r))) :
    ∀ᶠ z in 𝓝 (0:ℂ), c.M z *ᵥ x z = (c.row a ha hr).M z • x z := by
  have hs := c.hs
  have hd := c.moving_action ha hr hx h 0 (c.s+1) (by omega)
  have hc := c.moving_action ha hr hx h 1 (c.s-1) (by omega)
  rw [zero_add] at hd
  rw [show 1+(c.s-1) = c.s by omega] at hc
  filter_upwards [hd,hc] with z hz hw
  rw [M,D,smul_mulVec,sub_mulVec,hz,hw,← sub_smul,smul_smul,Line.M,div_eq_inv_mul]
  rfl

#print axioms XXZ.StringsIX.Resonance.Model.a_sum
#print axioms XXZ.StringsIX.Resonance.Model.spectral_action
#print axioms XXZ.StringsIX.Resonance.Model.moving_action
#print axioms XXZ.StringsIX.Resonance.Model.M_action
end Model
end XXZ.StringsIX.Resonance
end
