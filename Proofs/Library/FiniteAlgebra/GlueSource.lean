import XXZ.PhaseThreeGlueLimits
import XXZ.PhaseThreeWeak
import Mathlib.RingTheory.Spectrum.Prime.Chevalley
import Mathlib.RingTheory.Nullstellensatz
section
-- PhaseThreeGlueSource

/-! A common source avoiding one further polynomial. This is the
construction of Nearby.source with that polynomial included in the
family used by Dimension.choose_many. -/
noncomputable section
open Polynomial Complex Filter
open scoped Topology
namespace XXZ.Step61.Nearby.Glue
open Step37 FcWronskian Step60.Fusion Orbit Auxiliary PhaseThreeCount
variable {m d n : ℕ} {η : ℕ → ℂ} {y : Limit.Point n}
local notation "ev" => MvPolynomial.eval

theorem source_avoid (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (F : ℕ → Limit.Eqns n)
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧ Source m d η F y := by
  have hm' : 0 < m := by omega
  obtain ⟨hz,hD⟩ := lambda_lead hm' d
  obtain ⟨a,ha,ha'⟩ := Limit.general_admissible_all n hm _ hz hD F
  choose q hq hq' using fun i => Limit.good_generic hm' (fun _ => cosh (η i))
    (fun _ _ => outside (hη i)) F
  choose b hb hb' using Dimension.good_low
  obtain ⟨w,hw,hg⟩ := Dimension.choose_many hm' hd (p:=fun i => p * (a * q i))
    (fun i => mul_ne_zero hp (mul_ne_zero ha (hq i))) b hb
  simp only [map_mul,mul_ne_zero_iff] at hw
  refine ⟨w,(hw 0).1,fun i => hq' i w (hw i).2.2,ha' w (hw 0).2.1,?_⟩
  intro k R f hR hdeg hf hf' ht
  exact hb' k f hf hf' (hg k R f hR hdeg hf hf' ht)

theorem common_source_avoid (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧ Source m d η (system n m d) y ∧
      (Local m d η y → Labels m η (system n m d) y ∧ Rows n m (Limit.counts (system n m d) y)) := by
  obtain ⟨w,hw,hs⟩ := source_avoid hm hd hη (system n m d) hp
  refine ⟨w,hw,hs,fun h => ?_⟩
  have hl := labels hm hd hη he hs h
  exact ⟨hl,rows (by omega) hη hs hl⟩

theorem rows_avoid (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (local_solutions : ∀ w : Limit.Point n, Source m d η (system n m d) w → Local m d η w)
    {p : Limit.Polys n} (hp : p ≠ 0) :
    ∃ y : Limit.Point n, ev y p ≠ 0 ∧ Source m d η (system n m d) y ∧
      Rows n m (Limit.counts (system n m d) y) := by
  obtain ⟨w,hw,hs,h⟩ := common_source_avoid hm hd hη he hp
  exact ⟨w,hw,hs,(h (local_solutions w hs)).2⟩

/-- Restrict the family indexed by naturals to the active range. -/
abbrev Active (p : Prop) (A : Type) := Subtype (fun _ : A => p)

def uncut {p : Prop} (hp : p) (A : Type) : Active p A ≃ A where
  toFun x := x.val
  invFun x := ⟨x,hp⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev cutType {p : Prop} {A : Type} (h : p → Finite A) : Fintype (Active p A) := by
  classical
  by_cases hp : p
  · let _ := h hp
    exact Fintype.ofFinite _
  let : IsEmpty (Active p A) := ⟨fun x => hp x.property⟩
  exact Fintype.ofFinite _

abbrev Sol (m d k : ℕ) (y : Limit.Point n) :=
  Active (k ≤ n/m) (Limit.Solutions (system n m d k) y)

abbrev Br (m r : ℕ) (y : Limit.Point n) (u : ℂ) := Active (r ≤ n/m) (At m r y u)

def indexEquiv (m d r : ℕ) (y : Limit.Point n) :
    (Σ k : Fin (n/m+1), Σ x : Sol m d k.val y,
      localFibre k.val r (Limit.segment n k.val r x.val.val)) ≃ Label m d r y where
  toFun x := ⟨x.1,x.2.1.val,x.2.2⟩
  invFun x := ⟨x.1,⟨x.2.1,Nat.le_of_lt_succ x.1.isLt⟩,x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- One finite system with a single common target and a single nearby
parameter. Even the auxiliary fibres retain the actual equations. -/
structure Sample (n m d : ℕ) (η : ℕ → ℂ) where
  y : Limit.Point n
  i : ℕ
  pos : 0 < m
  off : 0 < (η i).re
  hs : Source m d η (system n m d) y
  hb : Limit.Branches m (fun _ => cosh (η i)) (system n m d) y

namespace Sample
variable (S : Sample n m d η)

def branchEq (r : ℕ) (hr : r ≤ n/m) :
    Fin ((2*n).choose (n-r*m)) ≃ At m r S.y (η S.i) :=
  ((site_restriction (outside S.off) ((Nat.le_div_iff_mul_le S.pos).mp hr)).2
    _ ((S.hs.1 S.i).1 r hr)).1.some

def fibres : Fibres n m where
  solution k := Sol m d k S.y
  branch r := Br m r S.y (η S.i)
  aux r k x := localFibre k r (Limit.segment n k r x.val.val)
  solFin k := cutType fun hk => ((S.hs.1 S.i).2 k hk).1
  branchFin r := cutType fun hr => Finite.of_equiv _ (S.branchEq r hr)
  auxFin r k x := localFintype ((((S.hs.1 S.i).2 k x.property).2 x.val).2 r)
  index r hr := ((indexEquiv m d r S.y).trans (S.hb r hr).some).trans (uncut hr _).symm
  degree r hr := by
    let : Fintype (Br m r S.y (η S.i)) := cutType fun h => Finite.of_equiv _ (S.branchEq r h)
    exact (Fintype.card_congr ((uncut hr _).trans (S.branchEq r hr).symm)).trans
      (Fintype.card_fin _)
  localDegree r _ k hk x := by
    let h := (((S.hs.1 S.i).2 k hk).2 x.val).2 r
    let _ := localFintype h
    exact local_card h

theorem count (k : ℕ) (hk : k ≤ n/m) :
    S.fibres.count k = Limit.counts (system n m d) S.y k := by
  rw [Fibres.count,← Nat.card_eq_fintype_card]
  exact Nat.card_congr (uncut hk _)

theorem solutions_empty (k : ℕ) (hk : n/m < k) : IsEmpty (S.fibres.solution k) :=
  ⟨fun x => hk.not_ge x.property⟩

theorem branches_empty (r : ℕ) (hr : n/m < r) : IsEmpty (S.fibres.branch r) :=
  ⟨fun x => hr.not_ge x.property⟩

theorem level (b : S.fibres.branch 0) :
    S.fibres.level b = ((S.hb 0 (Nat.zero_le _)).some.symm b.val).1.val := rfl

end Sample

theorem samples (hm : 0 < m) (hη : ∀ i, 0 < (η i).re)
    (hs : Source m d η (system n m d) y) (hl : Labels m η (system n m d) y) :
    ∀ᶠ i in atTop, ∃ S : Sample n m d η, S.y = y ∧ S.i = i := by
  filter_upwards [branches hm hη hs hl] with i hi
  exact ⟨⟨y,i,hm,hη i,hs,hi⟩,rfl,rfl⟩

theorem sample_avoid (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (local_solutions : ∀ w : Limit.Point n, Source m d η (system n m d) w → Local m d η w)
    {p : Limit.Polys n} (hp : p ≠ 0) (j : ℕ) :
    ∃ S : Sample n m d η, ev S.y p ≠ 0 ∧ j ≤ S.i := by
  obtain ⟨w,hw,hs,hl⟩ := common_source_avoid hm hd hη he hp
  obtain ⟨i,hi,hj⟩ := ((samples (by omega) hη hs (hl (local_solutions w hs)).1).and
    (eventually_ge_atTop j)).exists
  obtain ⟨S,hy,heq⟩ := hi
  exact ⟨S,hy.symm ▸ hw,heq.symm ▸ hj⟩

end XXZ.Step61.Nearby.Glue
end
end
section
-- PhaseThreeGlueNormal

/-! The CLT for the actual nearby fibres chosen from the uniform
sequence of parameters, with one avoidable polynomial at each n. -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology
namespace XXZ.Step61.Nearby.Glue
open Step60.Fusion PhaseThreeCount
variable {m d : ℕ} {η : ℕ → ℂ}

theorem normal_samples (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (local_solutions : ∀ n, ∀ w : Limit.Point n,
      Source m d η (system n m d) w → Local m d η w)
    (p : ∀ n, Limit.Polys n) (hp : ∀ n, p n ≠ 0) :
    ∃ S : ∀ n, Sample n m d η,
      (∀ n, MvPolynomial.eval (S n).y (p n) ≠ 0) ∧
      Tendsto (fun n => η (S n).i) atTop (𝓝 (angle d m)) ∧
      Tendsto (fun n => (S n).fibres.centeredLaw) atTop
        (𝓝 (⟨gaussianReal 0 (Fibres.variance m),inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  choose S hs hi using fun n => sample_avoid hm hd hη he (local_solutions n) (hp n) n
  exact ⟨S,hs,he.comp (tendsto_atTop_mono hi tendsto_id),
    Fibres.level_normal (by omega) (fun n => (S n).fibres)⟩

end XXZ.Step61.Nearby.Glue
end
end
section
-- PhaseThreeGlueChevalley
/-! Passing from the count on a dense set of simultaneous sources to
a principal open set. The coordinate projection argument is adapted
from this project's XXZ/Projection.lean, with several target coordinates.
On the source side auxiliary variables express distinctness by equations. -/
noncomputable section
open PrimeSpectrum Topology
namespace XXZ.Step61.Nearby.Glue
open MvPolynomial
namespace Projection

variable {σ τ : Type}
local notation "A" => MvPolynomial σ ℂ

def pt (x : σ → ℂ) : PrimeSpectrum (A) := pointToPoint x

theorem basic {C : BasicConstructibleSetData (A)} {y : σ → ℂ} :
    pt y ∈ C.toSet ↔ (∀ i, eval y (C.g i) = 0) ∧ eval y C.f ≠ 0 := by
  simp only [BasicConstructibleSetData.toSet, Set.mem_sdiff, PrimeSpectrum.mem_zeroLocus,
    Set.range_subset_iff, Set.singleton_subset_iff]
  change (∀ i, C.g i ∈ MvPolynomial.vanishingIdeal ℂ {y}) ∧ C.f ∉ MvPolynomial.vanishingIdeal ℂ {y} ↔ _
  simp only [mem_vanishingIdeal_singleton_iff,aeval_eq_eval]

/-- A constructible subset of affine space meeting every nonempty
principal open at a closed point contains a principal open. -/
theorem principal {S : Set (PrimeSpectrum (A))} (hc : IsConstructible S)
    (hd : ∀ b : A, b ≠ 0 → ∃ y : σ → ℂ, eval y b ≠ 0 ∧ pt y ∈ S) :
    ∃ p : A, p ≠ 0 ∧ ∀ y : σ → ℂ, eval y p ≠ 0 → pt y ∈ S := by
  classical
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr hc
  have eqv (y : σ → ℂ) : pt y ∈ S ↔ ∃ c ∈ T, pt y ∈ c.toSet := by
    rw [← hT, ConstructibleSetData.toSet]
    simp
  by_cases h : ∃ c ∈ T, (∀ i, c.g i = 0) ∧ c.f ≠ 0
  · obtain ⟨c,hc,hg,hf⟩ := h
    exact ⟨c.f,hf,fun y hy => (eqv y).mpr ⟨c,hc,basic.mpr ⟨by simp [hg],hy⟩⟩⟩
  have avoid (c : ↥T) : ∃ b : A, b ≠ 0 ∧ ∀ y, eval y b ≠ 0 → pt y ∉ c.val.toSet := by
    by_cases hg : ∃ i, c.val.g i ≠ 0
    · obtain ⟨i,hi⟩ := hg
      exact ⟨_,hi,fun _ he hs => he ((basic.mp hs).1 i)⟩
    push Not at hg
    exact ⟨1,one_ne_zero,fun _ _ hs => h ⟨_,c.property,hg,
      fun he => (basic.mp hs).2 (by rw [he,map_zero])⟩⟩
  choose b hb ha using avoid
  obtain ⟨y,hy,hs⟩ := hd (∏ c, b c) (Finset.prod_ne_zero_iff.mpr fun c _ => hb c)
  rw [map_prod,Finset.prod_ne_zero_iff] at hy
  obtain ⟨c,hc,he⟩ := (eqv y).mp hs
  exact (ha ⟨c,hc⟩ y (hy _ (Finset.mem_univ _)) he).elim

def target (σ τ : Type) : MvPolynomial σ ℂ →+* MvPolynomial (σ ⊕ τ) ℂ :=
  (rename (Sum.inl : σ → σ ⊕ τ)).toRingHom

theorem finitePresentation (σ τ : Type) [Fintype σ] [Fintype τ] :
    (target σ τ).FinitePresentation := by
  apply RingHom.FinitePresentation.of_comp_finiteType (algebraMap ℂ (MvPolynomial σ ℂ))
  · have he : (target σ τ).comp (algebraMap ℂ (MvPolynomial σ ℂ)) =
        algebraMap ℂ (MvPolynomial (σ ⊕ τ) ℂ) := by
      apply RingHom.ext
      intro c
      exact (rename (Sum.inl : σ → σ ⊕ τ) : MvPolynomial σ ℂ →ₐ[ℂ] _).commutes c
    rw [he]
    exact RingHom.finitePresentation_algebraMap.mpr inferInstance
  exact RingHom.FiniteType.of_finitePresentation
    (RingHom.finitePresentation_algebraMap.mpr inferInstance)

def rangeSet (P : Finset (MvPolynomial (σ ⊕ τ) ℂ)) : Set (PrimeSpectrum (A)) :=
  comap (target σ τ) '' PrimeSpectrum.zeroLocus (P : Set (MvPolynomial (σ ⊕ τ) ℂ))

theorem constructible [Fintype σ] [Fintype τ] (P : Finset (MvPolynomial (σ ⊕ τ) ℂ)) :
    IsConstructible (rangeSet P) := by
  have hZ : IsConstructible (PrimeSpectrum.zeroLocus (P : Set (MvPolynomial (σ ⊕ τ) ℂ))) := by
    rw [← isConstructible_compl]
    exact (isRetrocompact_zeroLocus_compl P.finite_toSet).isConstructible
      (isClosed_zeroLocus _).isOpen_compl
  exact isConstructible_comap_image (finitePresentation σ τ) hZ

theorem projects [Fintype σ] [Fintype τ] (P : Finset (MvPolynomial (σ ⊕ τ) ℂ))
    (y : σ → ℂ) : pt y ∈ rangeSet P ↔
    ∃ x : σ ⊕ τ → ℂ, (∀ i, x (.inl i)=y i) ∧ ∀ p ∈ P, eval x p = 0 := by
  constructor
  · rintro ⟨Q,hQ,hc⟩
    obtain ⟨J,hJ,hle⟩ := Ideal.exists_le_maximal Q.asIdeal Q.isPrime.ne_top
    obtain ⟨x,hx⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.mp hJ
    refine ⟨x,?_,?_⟩
    · intro i
      have hz : X i - C (y i) ∈ (pt y).asIdeal :=
        (mem_vanishingIdeal_singleton_iff y _).mpr (by simp)
      rw [←hc] at hz
      have hm : (target σ τ) (X i-C (y i)) ∈ J := hle hz
      rw [hx,mem_vanishingIdeal_singleton_iff] at hm
      change eval x (rename Sum.inl (X i - C (y i))) = 0 at hm
      simpa [eval_rename,sub_eq_zero] using hm
    intro p hp
    exact (mem_vanishingIdeal_singleton_iff x p).mp (by rw [← hx]; exact hle (hQ hp))
  · rintro ⟨x,hx,hP⟩
    refine ⟨pt x,fun p hp => (mem_vanishingIdeal_singleton_iff x p).mpr (hP p hp),?_⟩
    apply PrimeSpectrum.ext
    ext p
    change rename Sum.inl p ∈ MvPolynomial.vanishingIdeal ℂ {x} ↔ p ∈ MvPolynomial.vanishingIdeal ℂ {y}
    rw [mem_vanishingIdeal_singleton_iff,mem_vanishingIdeal_singleton_iff,
      aeval_eq_eval,aeval_eq_eval,eval_rename,show x ∘ Sum.inl = y from funext hx]

end Projection
end XXZ.Step61.Nearby.Glue
end
end
section
-- PhaseThreeGlueCard

/-! To express that there are at least N distinct preimages as the
projection of a polynomial zero set, give each pair of distinct indices
a linear functional that takes value one on the difference. This works
also for N = 0 or a target with no coordinates. -/
noncomputable section
open MvPolynomial Finset Topology
open scoped Classical
namespace XXZ.Step61.Nearby.Glue.Projection

variable {σ : Type} [Fintype σ] {N : ℕ}

abbrev Extra (σ : Type) (N : ℕ) := (Fin N × σ) ⊕ ((Fin N × Fin N) × σ)
abbrev Variables (σ : Type) (N : ℕ) := σ ⊕ Extra σ N

def column (i : Fin N) (s : σ) : Variables σ N := .inr (.inl (i,s))
def dual (i j : Fin N) (s : σ) : Variables σ N := .inr (.inr ((i,j),s))

def compare (i j : Fin N) : MvPolynomial (Variables σ N) ℂ :=
  if i=j then 0 else
    (∑ s : σ, X (dual i j s) * (X (column i s)-X (column j s))) - 1

def system (f : σ → MvPolynomial σ ℂ) (N : ℕ) :
    Finset (MvPolynomial (Variables σ N) ℂ) :=
  (univ.image fun t : Fin N × σ => rename (column t.1) (f t.2) - X (.inl t.2)) ∪
    (univ.image fun t : Fin N × Fin N => compare t.1 t.2)

theorem satisfies (f : σ → MvPolynomial σ ℂ) (x : Variables σ N → ℂ) :
    (∀ p ∈ system f N, eval x p = 0) ↔
    (∀ i : Fin N, ∀ s, eval (x ∘ column i) (f s) = x (.inl s)) ∧
    ∀ i j : Fin N, i ≠ j →
      ∑ s : σ, x (dual i j s) * (x (column i s) - x (column j s)) = 1 := by
  constructor
  · intro h
    constructor
    · intro i s
      have hh := h _ (mem_union_left _ (mem_image.mpr ⟨(i,s),mem_univ _,rfl⟩))
      simpa only [map_sub,eval_X,eval_rename,sub_eq_zero] using hh
    · intro i j hne
      have hh := h _ (mem_union_right _ (mem_image.mpr ⟨(i,j),mem_univ _,rfl⟩))
      simpa only [compare,ite_eq_right hne,map_sub,map_sum,map_one,map_mul,eval_X,sub_eq_zero]
        using hh
  rintro ⟨h,h'⟩ p hp
  rcases mem_union.mp hp with hp|hp
  · obtain ⟨⟨i,s⟩,_,rfl⟩ := mem_image.mp hp
    simp only [map_sub,eval_X,eval_rename,h,sub_self]
  obtain ⟨⟨i,j⟩,_,rfl⟩ := mem_image.mp hp
  by_cases he : i=j
  · simp [compare,he]
  simp only [compare,ite_eq_right he,map_sub,map_sum,map_one,map_mul,eval_X,h' i j he,sub_self]

private theorem functional (v w : σ → ℂ) :
    ∃ c : σ → ℂ, v ≠ w → ∑ s, c s * (v s - w s) = 1 := by
  by_cases h : v = w
  · exact ⟨0,fun hh => (hh h).elim⟩
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  refine ⟨fun j => if i=j then (v i - w i)⁻¹ else 0,fun _ => ?_⟩
  simp only [ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,inv_mul_cancel₀ (sub_ne_zero.mpr hi)]

def atLeast (f : σ → MvPolynomial σ ℂ) (N : ℕ) :=
  rangeSet (system f N)

theorem witnesses (f : σ → MvPolynomial σ ℂ) (y : σ → ℂ) :
    pt y ∈ atLeast f N ↔ Nonempty (Fin N ↪ RegularMap.Input f y) := by
  rw [atLeast,projects]
  constructor
  · rintro ⟨x,hx,hP⟩
    obtain ⟨h,h'⟩ := (satisfies f x).mp hP
    let w : Fin N → RegularMap.Input f y := fun i =>
      ⟨x ∘ column i,fun s => (h i s).trans (hx s)⟩
    refine ⟨⟨w,?_⟩⟩
    intro i j hij
    by_contra hne
    have he (s : σ) : x (column i s) = x (column j s) :=
      congrFun (congrArg Subtype.val hij) s
    have hh := h' i j hne
    simp only [he,sub_self,mul_zero,sum_const_zero] at hh
    exact zero_ne_one hh
  rintro ⟨w⟩
  choose c hc using fun i j => functional (w i).val (w j).val
  let x : Variables σ N → ℂ := Sum.elim y
    (Sum.elim (fun t => (w t.1).val t.2) (fun t => c t.1.1 t.1.2 t.2))
  refine ⟨x,fun _ => rfl,(satisfies f x).mpr ⟨fun i => (w i).property,?_⟩⟩
  intro i j hne
  exact hc i j fun he => hne (w.injective (Subtype.ext he))

def exactSet (f : σ → MvPolynomial σ ℂ) (N : ℕ) := atLeast f N \ atLeast f (N+1)

theorem constructible_exact (f : σ → MvPolynomial σ ℂ) (N : ℕ) :
    IsConstructible (exactSet f N) :=
  (constructible (system f N)).sdiff (constructible (system f (N+1)))

theorem exact_iff (f : σ → MvPolynomial σ ℂ) (N : ℕ) (y : σ → ℂ)
    (h : Finite (RegularMap.Input f y)) :
    pt y ∈ exactSet f N ↔ Nat.card (RegularMap.Input f y) = N := by
  let _ := h
  let _ := Fintype.ofFinite (RegularMap.Input f y)
  rw [exactSet,Set.mem_sdiff,witnesses,witnesses,Function.Embedding.nonempty_iff_card_le,
    Function.Embedding.nonempty_iff_card_le,Fintype.card_fin,Fintype.card_fin,
    Nat.card_eq_fintype_card]
  omega

end XXZ.Step61.Nearby.Glue.Projection
end
end
section
-- PhaseThreeGlueGeneral
/-! The same triangular numbers occur on a nonempty principal open,
rather than just on the simultaneously selected sources. The local
branch argument is used only on those sources. -/

noncomputable section
open Filter Finset Complex
open scoped Topology
namespace XXZ.Step61.Nearby.Glue
open Step60.Fusion Orbit PhaseThreeCount
variable {n m d : ℕ} {η : ℕ → ℂ}
local notation "ev" => MvPolynomial.eval

theorem count_one (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (local_solutions : ∀ w : Limit.Point n, Source m d η (system n m d) w → Local m d η w)
    {t : ℕ → ℕ} (ht : Rows n m t) (k : ℕ) (hk : k ≤ n/m) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y : Limit.Point n, ev y p ≠ 0 →
      Projection.pt y ∈ Projection.exactSet (system n m d k) (t k) := by
  apply Projection.principal (Projection.constructible_exact _ _)
  intro b hb
  obtain ⟨w,hw,hs,hr⟩ := rows_avoid hm hd hη he local_solutions hb
  refine ⟨w,hw,(Projection.exact_iff _ _ _ (((hs.1 0).2 k hk).1)).mpr ?_⟩
  exact hr.unique ht k hk

theorem general_count (hm : 2 ≤ m) (hd : d.Coprime m)
    (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (local_solutions : ∀ w : Limit.Point n, Source m d η (system n m d) w → Local m d η w) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y : Limit.Point n, ev y p ≠ 0 →
      Rows n m (Limit.counts (system n m d) y) ∧
      (∀ k ≤ n/m, Limit.RegularAt (system n m d k) k y) ∧
      ∀ k ≤ n/m, ∀ x : Limit.Solutions (system n m d k) y,
        Limit.Admissible (orbitLambda m d) k m x.val := by
  have hp : 0 < m := by omega
  obtain ⟨w,_,_,ht⟩ := rows_avoid hm hd hη he local_solutions (p:=1) one_ne_zero
  let t := Limit.counts (system n m d) w
  obtain ⟨p,hp',hc⟩ := Limit.all_principal
    (fun i : Fin (n/m+1) => fun y : Limit.Point n =>
      Projection.pt y ∈ Projection.exactSet (system n m d i.val) (t i.val))
    (fun i => count_one hm hd hη he local_solutions ht i.val (Nat.le_of_lt_succ i.isLt))
  obtain ⟨q,hq,hg⟩ := Limit.good_generic hp (fun _ => cosh (η 0))
    (fun _ _ => outside (hη 0)) (system n m d)
  obtain ⟨hz,hD⟩ := lambda_lead hp d
  obtain ⟨a,ha,ha'⟩ := Limit.general_admissible_all n hm _ hz hD (system n m d)
  refine ⟨p*(q*a),mul_ne_zero hp' (mul_ne_zero hq ha),?_⟩
  intro y hy
  simp only [map_mul,mul_ne_zero_iff] at hy
  have hy' := (hg y hy.2.1).2
  refine ⟨?_,hy',ha' y hy.2.2⟩
  intro r hr
  rw [← ht r hr]
  apply sum_congr rfl
  intro k hk
  have hkn := (mem_Icc.mp hk).2
  have heq := (Projection.exact_iff (system n m d k) (t k) y (hy' k hkn).1).mp
    (hc y hy.1 ⟨k,Nat.lt_succ_of_le hkn⟩)
  exact congrArg (_ * ·) heq

end XXZ.Step61.Nearby.Glue
end
end
