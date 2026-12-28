import XXZ.PhaseFourDetShiftCoordinates
import XXZ.PhaseFourMirror

/-! Step 60 isotropic §3. The limiting map is a product in the
(rational, large) variables. The second differential is that of the
original site map at cosh η=1. The analytic inverse construction uses
the same local inverse as Step60.Free.Sites.implicit_unique in
PhaseThreeFreeAmbient. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step65.Det.Isotropic
open Step37.FcWronskian
variable {n : ℕ}

def pack (n : ℕ) (U P : ℂ[X]) : Index n → ℂ :=
  Sum.elim (fun i => U.coeff i.val) (fun i => P.coeff i.val)

theorem Q_pack {U : ℂ[X]} (hu : U.IsMonicOfDegree n) (P : ℂ[X]) :
    Q n (pack n U P) = U := by
  ext i
  rcases lt_trichotomy i n with h|rfl|h
  · exact input_low n _ _ ⟨i,h⟩
  · rw [Q,input_top,←hu.1,coeff_natDegree,hu.2.leadingCoeff]
  rw [Q,input_high n _ _ i h,coeff_eq_zero_of_natDegree_lt (hu.1.trans_lt h)]

theorem T_pack (U : ℂ[X]) {P : ℂ[X]} (hp : P.degree < n) :
    T n (pack n U P) = P := by
  ext i
  rcases lt_trichotomy i n with h|rfl|h
  · exact input_low n _ _ ⟨i,h⟩
  · rw [T,input_top,(degree_lt_iff_coeff_zero _ _).mp hp _ le_rfl]
  rw [T,input_high n _ _ i h,(degree_lt_iff_coeff_zero _ _).mp hp _ h.le]

theorem center_site (x : Index n → ℂ) :
    site n 1 x = Large.output (Q n x) (T n x) := by
  rw [Shift.site_eq,Shift.large_output]

theorem center_affine (x v : Index n → ℂ) (t : ℂ) :
    site n 1 (x+t • v) = Large.output
      (Q n x + C t*input n 0 (v ∘ Sum.inl)) (T n x + C t*input n 0 (v ∘ Sum.inr)) := by
  rw [center_site,Q,T,show (x+t • v) ∘ Sum.inl = (x ∘ Sum.inl)+t • (v ∘ Sum.inl) by rfl,
    show (x+t • v) ∘ Sum.inr = (x ∘ Sum.inr)+t • (v ∘ Sum.inr) by rfl,
    Mirror.affine_input,Mirror.affine_input]
  rfl

theorem center_diff (x v : Index n → ℂ) :
    site n 1 (x+v) - site n 1 (x-v) = 2*Large.variation (Q n x) (T n x)
      (input n 0 (v ∘ Sum.inl)) (input n 0 (v ∘ Sum.inr)) := by
  rw [←one_smul ℂ v,show x-(1:ℂ) • v = x + (-1:ℂ) • v by simp [sub_eq_add_neg],
    center_affine,center_affine,one_smul]
  simp only [Large.output,Large.variation,map_one,map_neg,one_mul,neg_mul,
    map_add]
  ring

theorem center_injective {x : Index n → ℂ}
    (h : Large.Solution n (Q n x) (T n x)) :
    Function.Injective (fderiv ℂ (mapCoeff n 1) x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have he : mapCoeff n 1 (x+v) = mapCoeff n 1 (x-v) := by
    funext i
    have hh := centered_map 1 x v i
    rw [hv,Pi.zero_apply] at hh
    exact sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_right (by norm_num))
  have hs : site n 1 (x+v) = site n 1 (x-v) := by
    rw [site_reconstruct,he,←site_reconstruct]
  have ha := center_diff x v
  rw [hs,sub_self] at ha
  let u : Index n → ℂ := Sum.elim (v ∘ Sum.inr) (v ∘ Sum.inl)
  obtain ⟨hu,hp⟩ := h.simple (T_degree_lt _ u) (T_degree_lt _ v)
    ((mul_eq_zero.mp ha.symm).resolve_left two_ne_zero)
  funext i
  cases i with
  | inl i =>
    rw [Pi.zero_apply]
    have hx := input_low n 0 (v ∘ Sum.inl) i
    rw [show input n 0 (v ∘ Sum.inl) = 0 from hu,coeff_zero] at hx
    exact hx.symm
  | inr i =>
    rw [Pi.zero_apply]
    have hx := input_low n 0 (v ∘ Sum.inr) i
    rw [show input n 0 (v ∘ Sum.inr) = 0 from hp,coeff_zero] at hx
    exact hx.symm

theorem local_implicit {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] {P : ℂ × E → E} {b : E}
    (ha : AnalyticAt ℂ P (0,b)) (he : P (0,b) = 0)
    (hn : ∀ v : E, HasDerivAt (fun t : ℂ => P (0,b+t • v)) 0 0 → v = 0) :
    ∃ f : ℂ → E, AnalyticAt ℂ f 0 ∧ f 0 = b ∧ ∀ᶠ z in 𝓝 0, P (z,f z) = 0 := by
  let H (p : ℂ × E) := (p.1,P p)
  let d := fderiv ℂ P (0,b)
  let D : (ℂ × E) →L[ℂ] (ℂ × E) := (ContinuousLinearMap.fst ℂ ℂ E).prod d
  have hD : HasStrictFDerivAt H D (0,b) := hasStrictFDerivAt_fst.prodMk ha.hasStrictFDerivAt
  have hinj : Function.Injective D := by
    apply (injective_iff_map_eq_zero D).mpr
    rintro ⟨x,y⟩ hv
    have hx : x = 0 := congrArg Prod.fst hv
    subst x
    have hy : d (0,y) = 0 := congrArg Prod.snd hv
    have hl : HasDerivAt (fun t : ℂ => ((0:ℂ),b+t • y)) (0,y) 0 :=
      (hasDerivAt_const _ _).prodMk (by simpa using!
        (((hasDerivAt_id' (0:ℂ)).smul_const y).const_add b))
    have hb := ha.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      (f:=fun t : ℂ => ((0:ℂ),b+t • y)) 0 hl (by simp)
    change HasDerivAt _ (d (0,y)) _ at hb
    rw [hy] at hb
    exact Prod.ext rfl (hn y hb)
  let i := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hinj,LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv
  have hI : HasStrictFDerivAt H (i : (ℂ × E) →L[ℂ] (ℂ × E)) (0,b) := hD
  let u := hI.toOpenPartialHomeomorph H
  have hs : ((0:ℂ),b) ∈ u.source := hI.mem_toOpenPartialHomeomorph_source
  have hH : AnalyticAt ℂ H (0,b) := analyticAt_fst.prod ha
  have hi : AnalyticAt ℂ (u.symm : ℂ × E → ℂ × E) (H (0,b)) :=
    u.analyticAt_symm' hs hH hI.hasFDerivAt.fderiv
  have hh : H (0,b) = (0,0) := Prod.ext rfl he
  rw [hh] at hi
  let f := fun z : ℂ => (u.symm (z,0)).2
  have hpair : AnalyticAt ℂ (fun z : ℂ => (z,(0:E))) 0 := analyticAt_id.prod analyticAt_const
  have hfirst : AnalyticAt ℂ f 0 := analyticAt_snd.comp (hi.comp (f := fun z : ℂ => (z,0)) hpair)
  have hbase := u.left_inv hs
  change u.symm (H (0,b)) = (0,b) at hbase
  rw [hh] at hbase
  refine ⟨f,hfirst,congrArg Prod.snd hbase,?_⟩
  have ht := u.open_target.mem_nhds (u.map_source hs)
  change u.target ∈ 𝓝 (H (0,b)) at ht
  rw [hh] at ht
  filter_upwards [hpair.continuousAt.preimage_mem_nhds ht] with z hz
  have hp : H (u.symm (z,0)) = (z,0) := u.right_inv hz
  have hp1 : (u.symm (z,0)).1 = z := congrArg Prod.fst hp
  change P (z,(u.symm (z,0)).2) = 0
  exact (congrArg (fun t => P (t,(u.symm (z,0)).2)) hp1.symm).trans (congrArg Prod.snd hp)

end XXZ.Step65.Det.Isotropic
