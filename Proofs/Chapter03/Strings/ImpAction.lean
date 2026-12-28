import AnnalsGibbs.PVIIIMatrix
import AnnalsGibbs.LimitVIIWeights

/-! Inhomogeneous column with one spin-1/2 at each site. The diagonal
auxiliary trace below initially has weights 1, q, ..., q^M. The
additional scalar exp(-Mz/2) will be inserted in the next step.
All three choices of s come from the same local formula. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open Bethe Step61.Site.Fusion Step61.Site.Fusion.Spin
open Inversion.Reorder.Fusion.Twisted
open Q.Generic.ABA.Limit (s s_ne s_zero s_I s_analytic)
variable {ι : Type} [DecidableEq ι] {u : ℂ}

def localAction (f : ℂ → ℂ) (m : ℕ) (η a : ℂ) (i : ι) (w : Aux ι) : Aux ι := fun l y =>
  if y i then
    f (a+l*η) * w l y +
      if l < m then f ((m-l:ℕ)*η) * w (l+1) (Function.update y i false) else 0
  else
    f (a+(m-l:ℕ)*η) * w l y +
      if 0 < l then f (l*η) * w (l-1) (Function.update y i true) else 0

def ordered (f : ℂ → ℂ) (m : ℕ) (η : ℂ) (v : ι → ℂ) (a : List ι) :=
  fun w : Aux ι => a.foldr (fun i => localAction f m η (v i) i) w

def action (f : ℂ → ℂ) (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (x : ι → Bool) :=
  ∑ k ∈ range (m+1), q^k * ordered f m η v a (slot k w) k x

def factor (f : ℂ → ℂ) (η : ℂ) (v : ι → ℂ) (a : List ι) (k : ℕ) :=
  (a.map fun i => f (v i+k*η)).prod

theorem ordered_scale (hu : u ≠ 0) (m : ℕ) (η : ℂ) (v : ι → ℂ) (a : List ι)
    (w : Aux ι) (b : ℂ) (l : ℕ) (x : ι → Bool) :
    ordered (s u) m η v a (b • w) l x =
      (u⁻¹^a.length*b) * pass m (u*η) (fun i => u*v i) a w l x := by
  induction a generalizing l x with
  | nil => simp [ordered,Step61.Site.Fusion.pass]
  | cons i a ih =>
    have e (k : ℕ) : u*(v i+k*η) = u*v i+k*(u*η) := by ring
    have e' (k : ℕ) : u*(k*η) = k*(u*η) := by ring
    change localAction (s u) m η (v i) i (ordered (s u) m η v a (b • w)) l x = _
    simp only [localAction,ih,Step61.Site.Fusion.pass,gate,List.length_cons,s_ne hu,e,e',pow_succ]
    split_ifs <;> ring

theorem action_scale (hu : u ≠ 0) (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) (b : ℂ) (x : ι → Bool) :
    action (s u) m η q v a (b • w) x =
      (u⁻¹^a.length*b) * passTrace m (u*η) q (fun i => u*v i) a w x := by
  rw [action,passTrace,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  have he : slot k (b • w) = b • slot k w := by
    funext l y
    simp [slot,mul_ite]
  rw [he,ordered_scale hu]
  ring

theorem action_scale_one (hu : u ≠ 0) (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    (w : SpinAmplitudes ι) :
    action (s u) m η q v a w = (u⁻¹^a.length) •
      passTrace m (u*η) q (fun i => u*v i) a w := by
  funext x
  simpa using action_scale hu m η q v a w 1 x

omit [DecidableEq ι] in
theorem factor_scale (hu : u ≠ 0) (η : ℂ) (v : ι → ℂ) (a : List ι) (k : ℕ) :
    factor (s u) η v a k = u⁻¹^a.length * bulk (u*η) (fun i => u*v i) a k := by
  induction a with
  | nil => simp [factor,bulk]
  | cons i a ih =>
    have e : u*(v i+k*η) = u*v i+k*(u*η) := by ring
    simp only [factor,bulk,List.map_cons,List.prod_cons,List.length_cons,pow_succ] at ih ⊢
    rw [ih,s_ne hu,e,S]
    ring

theorem action_cont (m : ℕ) (η q : ℂ) (v : ι → ℂ) (a : List ι)
    {w : ℂ → SpinAmplitudes ι} (hw : ∀ x, Continuous fun t => w t x) (x : ι → Bool) :
    Continuous fun t => action (s t) m η q v a (w t) x := by
  have hs (r : ℂ) : Continuous fun t => s t r :=
    continuous_iff_continuousAt.mpr fun t => (s_analytic t r).continuousAt
  apply continuous_finsetSum
  intro k _
  apply continuous_const.mul
  suffices ∀ l y, Continuous (fun t => ordered (s t) m η v a (slot k (w t)) l y) from this k x
  induction a with
  | nil =>
    intro l y
    by_cases he : l = k <;> simp [ordered,slot,he,hw,continuous_const]
  | cons i a ih =>
    intro l y
    change Continuous (fun t => localAction (s t) m η (v i) i
      (ordered (s t) m η v a (slot k (w t))) l y)
    unfold localAction
    split_ifs <;> first
      | exact ((hs _).mul (ih _ _)).add ((hs _).mul (ih _ _))
      | exact ((hs _).mul (ih _ _)).add continuous_const

omit [DecidableEq ι] in
theorem factor_cont (η : ℂ) (v : ι → ℂ) (a : List ι) (k : ℕ) :
    Continuous fun t => factor (s t) η v a k := by
  induction a with
  | nil => exact continuous_const
  | cons i a ih =>
    exact (continuous_iff_continuousAt.mpr fun t => (s_analytic t (v i+k*η)).continuousAt).mul ih

def FusionLaw (f : ℂ → ℂ) (η : ℂ) : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (m : ℕ) (q : ℂ) (v : ι → ℂ) (a : List ι), a.Nodup →
    ∀ (w : SpinAmplitudes ι) (x : ι → Bool),
    action f (m+1) η q v a (action f 1 η q (fun i => v i+((m+1:ℕ):ℂ)*η) a w) x =
    factor f η v a (m+1) * action f (m+2) η q v a w x +
    q * factor f η v a (m+2) * action f m η q v a w x

theorem fusion_ne (hu : u ≠ 0) (η : ℂ) : FusionLaw (s u) η := by
  intro ι _ m q v a ha w x
  have e : (fun i => u*(v i+((m+1:ℕ):ℂ)*η)) =
      (fun i => u*v i+((m+1:ℕ):ℂ)*(u*η)) := by funext i;ring
  rw [action_scale_one hu 1,action_scale hu,e,combine m (u*η) q _ a ha w x,
    factor_scale hu,factor_scale hu,action_scale_one hu,action_scale_one hu]
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem fusion (u η : ℂ) : FusionLaw (s u) η := by
  intro ι _ m q v a ha w x
  have hc (k : ℕ) (z : ι → ℂ) (y : ι → Bool) :
      Continuous fun t => action (s t) k η q z a w y :=
    action_cont k η q z a (w:=fun _ => w) (fun _ => continuous_const) y
  have hl := action_cont (m+1) η q v a (hc 1 (fun i => v i+((m+1:ℕ):ℂ)*η)) x
  have hr := ((factor_cont η v a (m+1)).mul (hc (m+2) v x)).add
    (((continuous_const (y:=q)).mul (factor_cont η v a (m+2))).mul (hc m v x))
  by_cases hu : u = 0
  · subst u
    refine tendsto_nhds_unique ((hl.tendsto 0).mono_left nhdsWithin_le_nhds)
      (((hr.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (fusion_ne ht η m q v a ha w x).symm
  exact fusion_ne hu η m q v a ha w x

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.ordered_scale
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.action_scale
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.factor_scale
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.action_cont
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.factor_cont
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.fusion_ne
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.fusion
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
