import StringsIX.ChildLimit
import StringsIX.XiQuadratic
import Mathlib.Topology.Order.IntermediateValue

/-! Select the small root of the finite quadratic via a connected
parameter set. Witness sequences at two points may live on unrelated
subsequences. Analytic continuation of individual eigenvectors is unnecessary. -/
noncomputable section
namespace XXZ.StringsIX.Segment
open Filter Child
open scoped Topology
variable {s : ℕ → ℝ} {x : ℕ → ℂ} {γ e : ℝ}

def Close (x : ℂ) (δ : ℝ) : Prop :=
  ∃ p q t : ℂ, (p*(1-x)-1)*(q*(1-x)-1) = t*x ∧
    ‖p-1‖ ≤ δ ∧ ‖q-1‖ ≤ δ ∧ ‖t-1‖ ≤ δ

theorem negative_branch (hs : Tendsto s atTop atTop) (hg : 0 < γ)
    (hr : HasRate s x e) (he : e < 0)
    (hc : ∀ᶠ n in atTop, Close (x n) (Real.exp (-γ*s n))) :
    ∀ᶠ n in atTop, ‖x n‖ ≤ 8 * Real.exp (-γ*s n)^2 := by
  have ha : Tendsto (fun n => Real.exp (-γ*s n)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr hg) hs)
  have hb := (small hs hr he).norm
  rw [norm_zero] at hb
  filter_upwards [hc,ha.eventually (gt_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    hb.eventually (gt_mem_nhds (show (0:ℝ)<1/2 by norm_num))] with n hn h1 h2
  obtain ⟨p,q,t,hi,hp,hq,ht⟩ := hn
  refine (dichotomy hi hp hq ht (by linarith)).resolve_right fun hk => ?_
  have hh := norm_sub_norm_le (1:ℂ) (x n)
  rw [norm_one] at hh
  linarith

theorem gap (hs : Tendsto s atTop atTop) (hg : 0 < γ)
    (hr : HasRate s x e) (he : e < 0)
    (hc : ∀ᶠ n in atTop, Close (x n) (Real.exp (-γ*s n))) : e ≤ -2*γ := by
  have hb := negative_branch hs hg hr he hc
  unfold HasRate at hr
  have hh : Tendsto (fun n => Real.log 8 / s n + (-2*γ)) atTop (𝓝 (-2*γ)) := by
    simpa only [zero_add] using (tendsto_const_nhds (x:=Real.log 8) |>.div_atTop hs).add_const (-2*γ)
  refine le_of_tendsto_of_tendsto hr hh ?_
  filter_upwards [hb,hr.eventually (gt_mem_nhds he),
      hs.eventually (eventually_gt_atTop 0)] with n hn hN hpos
  have hx : x n ≠ 0 := fun h => by simp [h] at hN
  have hi := Real.log_le_log (norm_pos_iff.mpr hx) hn
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_exp] at hi
  push_cast at hi
  rw [div_le_iff₀ hpos,add_mul,div_mul_cancel₀ _ hpos.ne']
  linarith

/-- A realization of the deterministic rate at one path point only. -/
def Realized (γ e : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, ∃ x : ℕ → ℂ, Tendsto s atTop atTop ∧ HasRate s x e ∧
    ∀ᶠ n in atTop, Close (x n) (Real.exp (-γ*s n))

theorem path {X : Type*} [TopologicalSpace X] {S : Set X} {e : X → ℝ} {a : X}
    (hs : IsPreconnected S) (h : ContinuousOn e S) (hg : 0 < γ)
    (ha : a ∈ S) (h0 : e a < 0) (hc : ∀ t ∈ S, Realized γ (e t)) :
    ∀ t ∈ S, e t ≤ -2*γ := by
  have neg (t : X) (ht : t ∈ S) (he : e t < 0) : e t ≤ -2*γ := by
    obtain ⟨_,_,hu,hv,hw⟩ := hc t ht
    exact gap hu hg hv he hw
  intro t ht
  by_cases he : e t < 0
  · exact neg t ht he
  obtain ⟨b,hb,hbe⟩ := hs.intermediate_value₂ ha ht h
    (continuousOn_const (c:=-γ)) (by linarith [neg a ha h0]) (by linarith)
  linarith [neg b hb (by linarith)]

#print axioms negative_branch
#print axioms gap
#print axioms path
end XXZ.StringsIX.Segment
end
