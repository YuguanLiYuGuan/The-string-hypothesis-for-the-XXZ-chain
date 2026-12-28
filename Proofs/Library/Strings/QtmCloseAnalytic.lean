import StringsIX.QtmCloseLine

/-! For a product with an extra pair the nonzero simple eigenvalue
is needed only at zero displacement. The implicit function argument
uses the absence of a second vector in the generalized eigenspace
of order two. This also handles products that are not rank one. -/
noncomputable section
namespace XXZ.StringsIX.QtmClose
open AnnalsGibbs AnnalsGibbs.Distinct AnnalsGibbs.Distinct.ColumnTrace
open Step61.Site.Fusion Bethe
open Step61.Site.Fusion.Spin hiding localAction
open Complex Filter Finset
open scoped Topology
set_option maxHeartbeats 480000
namespace Expansion
open Function
variable {J : Type} (m : J → ℕ)

variable [DecidableEq J]

theorem gateAt_add (η u : ℂ) (j : J) (g h : Joint m) (b : Bool) (x : Config m) :
    gateAt m η u j (g+h) b x = gateAt m η u j g b x + gateAt m η u j h b x := by
  simp only [gateAt,gate,slice,Pi.add_apply]
  split_ifs <;> ring

theorem product_add (η : ℂ) (u : J → ℂ) (a : List J) (b : Bool) (w v : Vector m) :
    product m η u a (entry m b (w+v)) =
      product m η u a (entry m b w) + product m η u a (entry m b v) := by
  induction a with
  | nil =>
    funext r x
    by_cases he : r = b <;> simp [product,entry,he]
  | cons j a ih =>
    change gateAt m η (u j) j (product m η u a _) =
      gateAt m η (u j) j _ + gateAt m η (u j) j _
    rw [ih]
    funext r x
    exact gateAt_add m η (u j) j _ _ r x

theorem raw_add (η : ℂ) (z : ℝ) (ξ : J → ℂ) (a : List J) (y : ℂ)
    (w v : Vector m) :
    raw m η z ξ a y (w+v) = raw m η z ξ a y w + raw m η z ξ a y v := by
  funext x
  simp only [raw,product_add,Pi.add_apply]
  ring

variable {n : ℕ} (d : Fin n → ℕ)

theorem matrix_affine (η : ℂ) (z : ℝ) (ζ : Variables n) :
    LocalLine.Affine (matrix d η z ζ) := by
  intro b u h t
  simp only [matrix,raw_add,raw_scale]

theorem centers_analytic (η : ℂ) (ζ b : Variables n) (i : Sites n) :
    AnalyticAt ℂ (fun t => centers η ζ t i) b := by
  have hp : AnalyticAt ℂ (fun t : Variables n => t i.1) b :=
    (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin n => ℂ) i.1).analyticAt _
  unfold centers
  refine analyticAt_const.add ?_
  split_ifs
  · exact (analyticAt_const.add (hp.div_const (c:=2))).neg
  exact analyticAt_const.add (hp.div_const (c:=2))

theorem matrix_analytic (η : ℂ) (z : ℝ) (ζ : Variables n) (w : Vector (multiplicity d)) :
    AnalyticAt ℂ (fun p : Variables n × Vector (multiplicity d) =>
      matrix d η z ζ p.1 p.2) (0,w) := by
  apply analyticAt_pi_iff.mpr
  intro x
  exact raw_analytic (multiplicity d) η z (p:=(0,w))
    (ξ:=fun p : Variables n × Vector (multiplicity d) => centers η ζ p.1) (pairs n)
    (y:=fun _ => 0) (w:=Prod.snd)
    (fun i => (centers_analytic η ζ 0 i).comp (f:=Prod.fst)
      (x:=((0:Variables n),w)) analyticAt_fst) analyticAt_const
    (fun u => ((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Config (multiplicity d) => ℂ) u
      ).analyticAt w).comp (x:=((0:Variables n),w)) (f:=Prod.snd) analyticAt_snd) x

open LocalLine
open scoped ContDiff
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I]
variable {C : E → (I → ℂ) → I → ℂ} {x : I} {v : I → ℂ}

/-- Every generalized eigenvector of order at most two belongs
to the line spanned by the normalized eigenvector. -/
def SimpleAtZero (C : E → (I → ℂ) → I → ℂ) (x : I) (v : I → ℂ) :=
  ∀ q, C 0 (C 0 q - C 0 v x • q) = C 0 v x • (C 0 q - C 0 v x • q) → q = q x • v

theorem invertible (h : Affine C) (ha : AnalyticAt ℂ (equation C x) (0,v))
    (he : C 0 v = C 0 v x • v) (hn : C 0 v x ≠ 0)
    (hv : v x = 1) (hs : SimpleAtZero C x v) :
    (partialMap C x (0,v)).IsInvertible := by
  let D := partialMap C x (0,v)
  have hi : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    intro q hq
    change partialMap C x (0,v) q = 0 at hq
    rw [jacobian h ha,sub_eq_zero] at hq
    have hz : C 0 0 = 0 := by
      have ez := h 0 0 0 1
      simp only [zero_add,one_smul] at ez
      exact add_left_cancel (a:=C 0 0) (ez.symm.trans (add_zero _).symm)
    have hh : C 0 q - C 0 v x • q = C 0 q x • v := by
      exact sub_eq_iff_eq_add.mpr (hq.trans (add_comm _ _))
    have he' : C 0 (C 0 q x • v) = C 0 q x • C 0 v := by
      simpa only [zero_add,hz] using h 0 0 v (C 0 q x)
    have eq := hs q (by rw [hh,he',he,smul_comm,Pi.smul_apply,hv,smul_eq_mul,mul_one])
    have ht := congrFun hq x
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv,mul_one] at ht
    have hzero : C 0 v x * q x = 0 := by linear_combination -ht
    rw [eq,(mul_eq_zero.mp hzero).resolve_left hn,zero_smul]
  have hb : Function.Bijective D.toLinearMap :=
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi⟩
  exact ⟨(LinearEquiv.ofBijective D.toLinearMap hb).toContinuousLinearEquiv,rfl⟩

theorem germ [CompleteSpace E] (h : Affine C)
    (ha : AnalyticAt ℂ (fun p : E × (I → ℂ) => C p.1 p.2) (0,v))
    (he : C 0 v = C 0 v x • v) (hn : C 0 v x ≠ 0)
    (hv : v x = 1) (hs : SimpleAtZero C x v) :
    ∃ w : E → I → ℂ, w 0 = v ∧ AnalyticAt ℂ w 0 ∧ ∀ᶠ b in 𝓝 0, Simple C x b (w b) := by
  have hf := LocalLine.analytic ha x
  have hd : ContDiffAt ℂ ω (equation C x) (0,v) := hf.contDiffAt
  have hw : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi := invertible h hf he hn hv hs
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
    ht.eventually hp,ht.eventually (hc.tendsto.eventually hi.eventually_nhds)] with t ht' hf' hn' hi'
  exact LocalLine.simple h hf' (ht'.trans (sub_eq_zero.mpr he)) hn' hi'

end Expansion
#print axioms XXZ.StringsIX.QtmClose.Expansion.matrix_affine
#print axioms XXZ.StringsIX.QtmClose.Expansion.matrix_analytic
#print axioms XXZ.StringsIX.QtmClose.Expansion.invertible
#print axioms XXZ.StringsIX.QtmClose.Expansion.germ
end XXZ.StringsIX.QtmClose
end
