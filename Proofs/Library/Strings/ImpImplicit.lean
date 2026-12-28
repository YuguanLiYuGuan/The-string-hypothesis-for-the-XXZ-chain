import AnnalsGibbs.GenericRoots
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! A simple branch near a rank-one operator C(0) with nonzero
eigenvalue. Using one coordinate of C(b)w to normalize the eigenvector
makes the derivative with respect to w a scalar at the base point.
Its invertibility near zero also gives the dimension of the eigenspace. -/
noncomputable section
namespace XXZ.AnnalsGibbs.Distinct.ColumnTrace
open Complex Finset Filter
open scoped Topology
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 1100000
open scoped ContDiff
namespace LocalLine
variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [Fintype J] {C : E → (J → ℂ) → J → ℂ} {x : J} {v : J → ℂ}

def equation (C : E → (J → ℂ) → J → ℂ) (x : J) (p : E × (J → ℂ)) :=
  C p.1 p.2 - C p.1 p.2 x • p.2

def partialMap (C : E → (J → ℂ) → J → ℂ) (x : J) (p : E × (J → ℂ)) :=
  fderiv ℂ (equation C x) p ∘L ContinuousLinearMap.inr ℂ E (J → ℂ)

def Affine (C : E → (J → ℂ) → J → ℂ) : Prop :=
  ∀ b u h t, C b (u+t • h) = C b u + (t:ℂ) • C b h

theorem analytic (ha : AnalyticAt ℂ (fun p : E × (J → ℂ) => C p.1 p.2) (0,v)) (x : J) :
    AnalyticAt ℂ (equation C x) (0,v) := by
  have h := (analyticAt_pi_iff.mp ha) x
  exact ha.sub (h.smul analyticAt_snd)

theorem jacobian (h : Affine C) {b : E} {u : J → ℂ}
    (hF : AnalyticAt ℂ (equation C x) (b,u)) (q : J → ℂ) :
    partialMap C x (b,u) q =
      C b q - (C b u x • q + C b q x • u) := by
  let p := fun t : ℂ => (b,u+t • q)
  have hd : HasDerivAt (fun t : ℂ => u+t • q) q 0 := by
    simpa using ((hasDerivAt_id' (0:ℂ)).smul_const q).const_add u
  have hp : HasDerivAt p (0,q) 0 := (hasDerivAt_const _ _).prodMk hd
  have hz : p 0 = (b,u) := by simp [p]
  have hd' := hF.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp hz.symm
  have hc : HasDerivAt (fun t : ℂ => C b (u+t • q)) (C b q) 0 := by
    simpa [h b] using ((hasDerivAt_id' (0:ℂ)).smul_const (C b q)).const_add (C b u)
  have he := hc.sub ((hasDerivAt_pi.mp hc x).smul hd)
  apply hd'.unique
  simpa only [zero_smul,add_zero] using! he

theorem invertible (h : Affine C) (ha : AnalyticAt ℂ (equation C x) (0,v))
    (hr : ∀ q, C 0 q = C 0 q x • v) (hn : C 0 v x ≠ 0) :
    (partialMap C x (0,v)).IsInvertible := by
  let D := partialMap C x (0,v)
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro q hq
    change partialMap C x (0,v) q = 0 at hq
    rw [jacobian h ha,add_comm,sub_eq_zero] at hq
    have he : C 0 v x • q = 0 := by
      apply add_left_cancel (a:=C 0 q x • v)
      rw [←hq,add_zero]
      exact hr q
    exact (smul_eq_zero.mp he).resolve_left hn
  have hb : Function.Bijective D.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

structure Simple (C : E → (J → ℂ) → J → ℂ) (x : J) (b : E) (u : J → ℂ) : Prop where
  normalized : u x = 1
  nonzero : C b u x ≠ 0
  eigen : C b u = C b u x • u
  unique : ∀ q, C b q = C b u x • q → q = q x • u

theorem simple (h : Affine C) {b : E} {u : J → ℂ}
    (hF : AnalyticAt ℂ (equation C x) (b,u)) (he : equation C x (b,u) = 0)
    (hn : C b u x ≠ 0) (hi : (partialMap C x (b,u)).IsInvertible) :
    Simple C x b u := by
  have hu : C b u = C b u x • u := sub_eq_zero.mp he
  have hx : u x = 1 := by
    have e := congrFun hu x
    change C b u x = C b u x * u x at e
    exact mul_left_cancel₀ hn (e.symm.trans (mul_one _).symm)
  refine ⟨hx,hn,hu,?_⟩
  intro q hq
  have inj : Function.Injective (partialMap C x (b,u)) := by
    obtain ⟨e,he⟩ := hi
    rw [←he]
    exact e.injective
  apply inj
  rw [map_smul,jacobian h hF,jacobian h hF]
  have hx' : C b q x = C b u x * q x := congrFun hq x
  rw [hx',hq,show C b u - (C b u x • u + C b u x • u) = -(C b u x • u) by
        calc
          _ = (C b u x • u) - (C b u x • u + C b u x • u) := congrArg
            (fun z => z - (C b u x • u + C b u x • u)) hu
          _ = _ := by abel]
  rw [smul_neg,smul_smul,mul_comm (q x)]
  abel

theorem exists_simple [CompleteSpace E] (h : Affine C)
    (ha : AnalyticAt ℂ (fun p : E × (J → ℂ) => C p.1 p.2) (0,v))
    (hr : ∀ q, C 0 q = C 0 q x • v) (hn : C 0 v x ≠ 0) :
    ∃ w : E → J → ℂ, w 0 = v ∧ AnalyticAt ℂ w 0 ∧ ∀ᶠ b in 𝓝 0, Simple C x b (w b) := by
  have hf := analytic ha x
  have hd : ContDiffAt ℂ ω (equation C x) (0,v) := hf.contDiffAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible h hf hr hn
  let w := hd.implicitFunction hw hi
  have hz : w 0 = v := hd.implicitFunction_apply_self hw hi
  have hw' : AnalyticAt ℂ w 0 := (hd.contDiffAt_implicitFunction hw hi).analyticAt
  have ht : Tendsto (fun t => (t,w t)) (𝓝 0) (𝓝 (0,v)) := by
    simpa only [hz,id_eq] using (continuousAt_id.prodMk hw'.continuousAt).tendsto
  have hc : ContinuousAt (partialMap C x) (0,v) :=
    hf.fderiv.continuousAt.clm_comp continuousAt_const
  have hp : ∀ᶠ p in 𝓝 ((0:E),v), C p.1 p.2 x ≠ 0 :=
    ((analyticAt_pi_iff.mp ha) x).continuousAt.eventually_ne hn
  refine ⟨w,hz,hw',?_⟩
  filter_upwards [hd.eventually_apply_implicitFunction hw hi,ht.eventually hf.eventually_analyticAt,
    ht.eventually hp,ht.eventually (hc.tendsto.eventually hi.eventually_nhds)] with t he hf' hn' hi'
  exact simple h hf' (he.trans (sub_eq_zero.mpr (hr v))) hn' hi'
end LocalLine

#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.LocalLine.jacobian
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.LocalLine.invertible
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.LocalLine.simple
#print axioms XXZ.AnnalsGibbs.Distinct.ColumnTrace.LocalLine.exists_simple
end XXZ.AnnalsGibbs.Distinct.ColumnTrace
end
