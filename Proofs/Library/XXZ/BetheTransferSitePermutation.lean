import Mathlib.Analysis.Complex.CauchyIntegral
import XXZ.FcPermuteRow
import XXZ.BetheTransferSiteIdentities

/-! Swapping neighbouring physical inhomogeneities by the Yang--Baxter equation
moves the outer-site inversion identity to any site of a finite open chain. -/
noncomputable section
open Complex Filter
open scoped Topology

namespace XXZ.Bethe

variable {I : Type*} [DecidableEq I]

theorem tracedInhomogeneousRow_adjacent_sites {j k : I} (jk : j≠k)
    {η : ℂ} (hη : sinh η≠0) (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail) (u : ℂ)
    (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η u δ (pre ++ j::k::tail) (localR j k η (δ j-δ k) w) =
      localR j k η (δ j-δ k) (tracedInhomogeneousRow η u δ (pre ++ k::j::tail) w) := by
  apply tracedInhomogeneousRow_intertwiner
  let d := Option.elim' (0:ℂ) δ
  have h := doubleRow_adjacent_site_intertwiner (a:=none) (j:=some j) (k:=some k)
    (by simp) (by simp) (by simpa using jk) hη d (pre.map some) (tail.map some)
    (by simpa using jp) (by simpa using kp) (by simpa using jt) (by simpa using kt) u
  intro z
  simpa only [List.map_append,List.map_cons,d,Option.elim'_some,doubleRowOp,spinR] using! congrFun h z

private theorem localR_smul' (j k : I) (η v c : ℂ) (w : SpinAmplitudes I) :
    localR j k η v (fun x => c*w x) = fun x => c*localR j k η v w x := by
  funext x
  by_cases e : x j=x k <;> simp [localR,swapSpin,e] <;> ring

private theorem localR_surj (j k : I) {η v : ℂ} (hη : sinh η≠0)
    (nz : siteUnitarityFactor η v≠0) : Function.Surjective (localR j k η v) := by
  intro w
  refine ⟨fun x => (siteUnitarityFactor η v)⁻¹*localR j k η (-v) w x,?_⟩
  have g := localR_opposite_shifts j k hη (-v) w
  have κ : siteUnitarityFactor η (-v)=siteUnitarityFactor η v := by
    simp [siteUnitarityFactor,neg_div]
  rw [neg_neg,κ] at g
  rw [localR_smul',g]
  funext x
  simp [nz]

private theorem adjacent_transport {j k : I} (jk : j≠k) {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (pre tail : List I)
    (jp : j ∉ pre) (kp : k ∉ pre) (jt : j ∉ tail) (kt : k ∉ tail)
    (nz : siteUnitarityFactor η (δ j-δ k)≠0) (u c : ℂ)
    (hold : ∀ w, tracedInhomogeneousRow η (-u) δ (pre++k::j::tail)
        (tracedInhomogeneousRow η u δ (pre++k::j::tail) w) = fun x => c*w x)
    (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-u) δ (pre++j::k::tail)
        (tracedInhomogeneousRow η u δ (pre++j::k::tail) w) = fun x => c*w x := by
  obtain ⟨v,rfl⟩ := localR_surj j k hη nz w
  rw [tracedInhomogeneousRow_adjacent_sites jk hη δ pre tail jp kp jt kt,
      tracedInhomogeneousRow_adjacent_sites jk hη δ pre tail jp kp jt kt,hold,localR_smul']

/-- The inversion identity for a site at any position. Conditions on differences
of shifts are needed here only for the invertible adjacent intertwiners. -/
theorem tracedInhomogeneousRow_site_inversion {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (j : I) (pre tail : List I)
    (ds : (pre++j::tail).Nodup)
    (nz : ∀ k ∈ pre, siteUnitarityFactor η (δ k-δ j)≠0)
    (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-δ j) δ (pre++j::tail)
      (tracedInhomogeneousRow η (δ j) δ (pre++j::tail) w) =
        fun x => exteriorSiteScalar η (δ j) δ (pre++tail)*w x := by
  induction pre using List.reverseRecOn generalizing tail w with
  | nil =>
    simpa only [List.nil_append] using
      tracedInhomogeneousRow_outer_inversion j hη δ tail (List.nodup_cons.mp ds).1 w
  | append_singleton pre k ih =>
    have nd : (pre++k::j::tail).Nodup := by simpa using ds
    obtain ⟨pn,kn,dis⟩ := List.nodup_append.mp nd
    obtain ⟨knj,jn⟩ := List.nodup_cons.mp kn
    have kj : k≠j := fun e => knj (by simp [e])
    have kt : k ∉ tail := fun h => knj (List.mem_cons_of_mem _ h)
    have jp : j ∉ pre := fun h => dis j h j (by simp) rfl
    have kp : k ∉ pre := fun h => dis k h k (by simp) rfl
    have jt := (List.nodup_cons.mp jn).1
    have old : (pre++j::k::tail).Nodup :=
      ((List.Perm.swap j k tail).append_left pre).nodup_iff.mp nd
    have nsw : siteUnitarityFactor η (δ k-δ j)≠0 := nz k (by simp)
    have nr : ∀ i ∈ pre, siteUnitarityFactor η (δ i-δ j)≠0 := fun i hi => nz i (by simp [hi])
    simpa only [List.append_assoc,List.singleton_append] using
      adjacent_transport kj hη δ pre tail kp jp kt jt nsw (δ j)
        (exteriorSiteScalar η (δ j) δ (pre++k::tail)) (ih (k::tail) old nr) w

private theorem holomorphic_row (a : I) (η : ℂ) (δ : ℂ → I → ℂ)
    (u : ℂ → ℂ) (w : ℂ → SpinAmplitudes I)
    (hd : ∀ i, Differentiable ℂ (fun t => δ t i)) (hu : Differentiable ℂ u)
    (hw : ∀ x, Differentiable ℂ (fun t => w t x)) (bs : List I) (x : I → Bool) :
    Differentiable ℂ (fun t => inhomogeneousSpinRow a η (δ t) bs (u t) (w t) x) := by
  have one (b : I) (p : ℂ → ℂ) (v : ℂ → SpinAmplitudes I) (hp : Differentiable ℂ p)
      (hv : ∀ y, Differentiable ℂ (fun t => v t y)) (y : I → Bool) :
      Differentiable ℂ (fun t => localR a b η (p t) (v t) y) := by
    by_cases e : y a=y b
    · simp only [localR,ite_eq_left e]
      exact (((hp.add_const η).csinh.div_const _).mul (hv y))
    · simp only [localR,ite_eq_right e,swapSpin]
      exact ((hp.csinh.div_const _).mul (hv y)).add (hv _)
  induction bs generalizing w x with
  | nil => exact hw _
  | cons b bs ih =>
    exact one b _ _ (hu.sub (hd b))
      (fun y => ih _ (fun z => one b _ w (hu.add (hd b)) hw z) y) x

theorem holomorphic_traced_row (η : ℂ) (δ : ℂ → I → ℂ)
    (u : ℂ → ℂ) (w : ℂ → SpinAmplitudes I)
    (hd : ∀ i, Differentiable ℂ (fun t => δ t i)) (hu : Differentiable ℂ u)
    (hw : ∀ x, Differentiable ℂ (fun t => w t x)) (bs : List I) (x : I → Bool) :
    Differentiable ℂ (fun t => tracedInhomogeneousRow η (u t) (δ t) bs (w t) x) := by
  have hh (j : Option I) : Differentiable ℂ (fun t => Option.elim' 0 (δ t) j) := by
    cases j with
    | none => exact differentiable_const _
    | some j => exact hd j
  have hv (r : Bool) (y : Option I → Bool) :
      Differentiable ℂ (fun t => auxKet r (w t) y) := by
    by_cases e : y none=r
    · simp only [auxKet, ite_eq_left e]
      exact hw _
    · simp only [auxKet, ite_eq_right e]
      exact differentiable_const _
  have tr (r : Bool) := holomorphic_row none η (fun t => Option.elim' 0 (δ t)) u
    (fun t => auxKet r (w t)) hh hu (hv r) (bs.map some) (addAux r x)
  exact (tr false).add (tr true)

set_option maxHeartbeats 1200000 in
/-- The same finite-chain operator identity holds at every set of complex
site shifts, including coincident shifts and singular neighbouring intertwiners. -/
theorem tracedInhomogeneousRow_site_inversion_all {η : ℂ} (hη : sinh η≠0)
    (δ : I → ℂ) (j : I) (pre tail : List I) (ds : (pre++j::tail).Nodup)
    (w : SpinAmplitudes I) :
    tracedInhomogeneousRow η (-δ j) δ (pre++j::tail)
      (tracedInhomogeneousRow η (δ j) δ (pre++j::tail) w) =
        fun x => exteriorSiteScalar η (δ j) δ (pre++tail)*w x := by
  funext x
  let d := fun t (k : I) => t*δ k
  let sites := pre++j::tail
  let f := fun t => tracedInhomogeneousRow η (-d t j) (d t) sites
    (tracedInhomogeneousRow η (d t j) (d t) sites w) x
  let g := fun t => exteriorSiteScalar η (d t j) (d t) (pre++tail)*w x
  have hd (k : I) : Differentiable ℂ (fun t => d t k) := differentiable_id.mul_const _
  have an : Differentiable ℂ f :=
    holomorphic_traced_row η d _ (fun t => tracedInhomogeneousRow η (d t j) (d t) sites w)
      hd (hd j).neg (fun y => holomorphic_traced_row η d _ (fun _ => w) hd (hd j)
        (fun z => differentiable_const (w z)) sites y) sites x
  have κ (s : ℂ → ℂ) (hs : Differentiable ℂ s) :
      Differentiable ℂ (fun t => siteUnitarityFactor η (s t)) := by
    unfold siteUnitarityFactor
    exact (differentiable_const 1).sub ((hs.csinh.div_const _).pow 2)
  have dprod (ls : List I) : Differentiable ℂ (fun t => doubleRowFactor η (d t j) (d t) ls) := by
    induction ls with
    | nil => simp [doubleRowFactor]
    | cons b ls ih =>
      exact ((κ _ ((hd j).sub (hd b))).mul (κ _ ((hd j).add (hd b)))).mul ih
  have ag : Differentiable ℂ g := by
    have pos := (((hd j).const_mul 2).add_const η).csinh.div_const (sinh η)
    have neg := (((hd j).const_mul 2).neg.add_const η).csinh.div_const (sinh η)
    exact ((((differentiable_const 1).add neg).mul ((differentiable_const 1).add pos)).mul
      (dprod (pre++tail))).mul_const (w x)
  have good (ls : List I) :
      ∀ᶠ t in 𝓝 (0:ℂ), ∀ k ∈ ls, siteUnitarityFactor η (d t k-d t j)≠0 := by
    induction ls with
    | nil => simp
    | cons k ls ih =>
      have hcont := (κ _ ((hd k).sub (hd j))).continuous.continuousAt (x:=0)
      have hn : siteUnitarityFactor η (d 0 k-d 0 j)≠0 := by simp [d,siteUnitarityFactor]
      filter_upwards [hcont.eventually_ne hn,ih] with t hk hs k' he
      rcases List.mem_cons.mp he with rfl|hr
      · exact hk
      · exact hs _ hr
  have near : f =ᶠ[𝓝 (0:ℂ)] g := (good pre).mono fun t ht =>
    congrFun (tracedInhomogeneousRow_site_inversion hη (d t) j pre tail ds ht w) x
  have same := (Complex.analyticOnNhd_univ_iff_differentiable.mpr an).eq_of_eventuallyEq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr ag) near
  simpa [f,g,d,sites] using congrFun same 1

end XXZ.Bethe
