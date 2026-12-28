import XXZ.PhaseThreeChartBase
import XXZ.PhaseThreeUnitCount
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The half-filled fibre over a punctured neighbourhood. The parameter
is placed among the target coordinates so that Chevalley's theorem
applies to the count in a single fixed polynomial map. -/
noncomputable section
open Filter Finset MvPolynomial Topology PrimeSpectrum
open scoped Topology
namespace XXZ.Step61.Nearby.Glue.Projection
variable {σ : Type} {a : ℂ}

/-- Membership in a constructible subset along an analytic curve is
eventually constant in a punctured neighbourhood of the base point. -/
theorem along_curve {S : Set (PrimeSpectrum (MvPolynomial σ ℂ))}
    (hc : IsConstructible S) (g : ℂ → σ → ℂ)
    (hg : ∀ j, AnalyticAt ℂ (fun z => g z j) a)
    {η : ℕ → ℂ} (he : Tendsto η atTop (𝓝[≠] a))
    (hs : ∀ i, pt (g (η i)) ∈ S) :
    ∀ᶠ z in 𝓝[≠] a, pt (g z) ∈ S := by
  classical
  have atom (p : MvPolynomial σ ℂ) :
      ∀ᶠ z in 𝓝[≠] a, ∀ᶠ i in atTop,
        eval (g z) p = 0 ↔ eval (g (η i)) p = 0 := by
    have hp : AnalyticAt ℂ (fun z => eval (g z) p) a := by
      simpa only [aeval_eq_eval] using! AnalyticAt.aeval_mvPolynomial (f:=g) hg p
    rcases hp.eventually_eq_zero_or_eventually_ne_zero with h|h
    · have hh := h.filter_mono (nhdsWithin_le_nhds (s:=({a} : Set ℂ)ᶜ))
      filter_upwards [hh] with z hz
      filter_upwards [he.eventually hh] with i hi
      exact iff_of_true hz hi
    filter_upwards [h] with z hz
    filter_upwards [he.eventually h] with i hi
    exact iff_of_false hz hi
  have clause (c : BasicConstructibleSetData (MvPolynomial σ ℂ)) :
      ∀ᶠ z in 𝓝[≠] a, ∀ᶠ i in atTop,
        pt (g z) ∈ c.toSet ↔ pt (g (η i)) ∈ c.toSet := by
    filter_upwards [atom c.f,eventually_all.mpr (fun j => atom (c.g j))] with z hf hg
    filter_upwards [hf,eventually_all.mpr hg] with i hf' hg'
    rw [basic,basic]
    exact and_congr (forall_congr' hg') (not_congr hf')
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr hc
  have eqv (z : ℂ) : pt (g z) ∈ S ↔ ∃ c ∈ T, pt (g z) ∈ c.toSet := by
    rw [← hT,ConstructibleSetData.toSet]
    simp
  filter_upwards [eventually_all.mpr (fun c : ↥T => clause c.val)] with z hz
  obtain ⟨i,hi⟩ := (eventually_all.mpr hz).exists
  obtain ⟨c,hc',hc''⟩ := (eqv (η i)).mp (hs i)
  exact (eqv z).mpr ⟨c,hc',(hi ⟨c,hc'⟩).mpr hc''⟩

theorem exact_equiv [Fintype σ] (f : σ → MvPolynomial σ ℂ) (N : ℕ) (y : σ → ℂ) :
    pt y ∈ exactSet f N ↔ Nonempty (RegularMap.Input f y ≃ Fin N) := by
  classical
  constructor
  · intro h
    have hfin : Finite (RegularMap.Input f y) := by
      by_contra hn
      let _ := not_finite_iff_infinite.mp hn
      have hi := (witnesses (N:=N+1) f y).not.mp h.2
      have e := Infinite.natEmbedding (RegularMap.Input f y)
      exact hi ⟨⟨fun i => e i.val,fun _ _ hh => Fin.ext (e.injective hh)⟩⟩
    let _ := Fintype.ofFinite (RegularMap.Input f y)
    have hN := (exact_iff f N y hfin).mp h
    rw [Nat.card_eq_fintype_card] at hN
    exact ⟨Fintype.equivFinOfCardEq hN⟩
  rintro ⟨e⟩
  exact (exact_iff f N y (Finite.of_equiv _ e.symm)).mpr
    ((Nat.card_congr e).trans (Nat.card_fin _))

end XXZ.Step61.Nearby.Glue.Projection

namespace XXZ.Step61.Chart
open Auxiliary Nearby Step60.Fusion
open Nearby.Glue.Projection
variable {n m d : ℕ} {η : ℕ → ℂ} {y : Limit.Point n}

namespace Parametric

/-- Only finitely many coefficients of the two kernels appear. -/
abbrev Parameters (n : ℕ) := Bool × Var n 0 × Fin (n+n+1) × Fin (n+n+1)
abbrev Variables (n : ℕ) := Parameters n ⊕ Var n 0

def kernel (n : ℕ) (z : ℂ) (i : Parameters n) : ℂ :=
  let j := i.2.2.1.val
  let k := i.2.2.2.val
  let F := if i.1 then prodK (Complex.cosh z) else diffK (Complex.cosh z)
  (F k (j-k)).coeff (eqIndex i.2.1)

def point (z : ℂ) (x : Values n 0) : Variables n → ℂ := Sum.elim (kernel n z) x

theorem analytic (a : ℂ) (x : Values n 0) (i : Variables n) :
    AnalyticAt ℂ (fun z => point z x i) a := by
  rcases i with i|i
  · obtain ⟨hp,hd⟩ := Family.products (Complex.analyticAt_cosh (x:=a))
      i.2.2.2.val (i.2.2.1.val-i.2.2.2.val)
    by_cases h : i.1 = true
    · simp only [point,Sum.elim_inl,kernel,h,ite_true]
      exact hp.coeff _
    simp only [point,Sum.elim_inl,kernel,ite_eq_right h]
    exact hd.coeff _
  exact analyticAt_const

def cut (n i : ℕ) : Fin (n+n+1) := ⟨min i (n+n),Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The first block fixes the chosen coefficients. The second evaluates
the site equation using those coefficients. -/
def wide (n : ℕ) : Variables n → MvPolynomial (Variables n) ℂ :=
  Sum.elim (fun p => X (.inl p)) fun s =>
    ∑ j ∈ Icc (eqIndex s) (n+n), ∑ k ∈ range (j+1),
      (rename Sum.inr (A n n) *
        (X (.inl (true,s,cut n j,cut n k)) * rename Sum.inr (P n n k) *
          rename Sum.inr (P n n (j-k))) +
      X (.inl (false,s,cut n j,cut n k)) * rename Sum.inr (S n n 0 k) *
        rename Sum.inr (P n n (j-k)))

private theorem second_eq (n i : ℕ) (u : ℂ) : S n n u i = S n n 0 i := by
  by_cases hi : i = n <;> simp [S,hi]

theorem wide_eval (z : ℂ) (x : Values n 0) (s : Var n 0) :
    eval (point z x) (wide n (.inr s)) = original n z x s := by
  have h : point z x ∘ Sum.inr = x := rfl
  simp only [wide,Sum.elim_inr,original,atSite,Auxiliary.site,Auxiliary.output,
    Nat.sub_zero,Nat.add_zero,subTop,map_sum]
  refine sum_congr rfl fun j hj => sum_congr rfl fun k hk => ?_
  have hj' := (mem_Icc.mp hj).2
  have hk' := (Nat.le_of_lt_succ (mem_range.mp hk)).trans hj'
  simp only [subTerm,map_add,map_mul,eval_C,eval_X,eval_rename,h,second_eq]
  simp only [point,Sum.elim_inl,kernel,cut,min_eq_left hj',min_eq_left hk',
    ite_true,Bool.false_eq_true,ite_false]

def fibre (z : ℂ) (x : Values n 0) :
    {w : Values n 0 // original n z w = x} ≃ RegularMap.Input (wide n) (point z x) where
  toFun w := ⟨point z w.val,by
    rintro (i|s)
    · exact eval_X _
    exact (wide_eval z w.val s).trans (congrFun w.property s)⟩
  invFun w := ⟨w.val ∘ Sum.inr,by
    have e : point z (w.val ∘ Sum.inr) = w.val := by
      funext i
      rcases i with i|i
      · have hi := w.property (.inl i)
        simpa only [wide,point,Sum.elim_inl,eval_X] using hi.symm
      rfl
    funext s
    rw [←wide_eval,e]
    exact w.property (.inr s)⟩
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    funext i
    rcases i with i|i
    · have hi := w.property (.inl i)
      simpa only [wide,point,Sum.elim_inl,eval_X] using hi.symm
    rfl

theorem exact (z : ℂ) (x : Values n 0) (N : ℕ) :
    pt (point z x) ∈ exactSet (wide n) N ↔
      Nonempty (({w : Values n 0 // original n z w = x}) ≃ Fin N) := by
  rw [exact_equiv]
  exact ⟨fun ⟨e⟩ => ⟨(fibre z x).trans e⟩,fun ⟨e⟩ => ⟨(fibre z x).symm.trans e⟩⟩

end Parametric

theorem original_count (hη : ∀ i, 0 < (η i).re) (he : Tendsto η atTop (𝓝 (angle d m)))
    (hs : Source m d η (Glue.system n m d) y) :
    ∀ᶠ z in 𝓝[≠] angle d m, Nonempty
      (({x : Values n 0 // original n z x = Limit.segment n n 0 y}) ≃ Fin ((2*n).choose n)) := by
  have ht : Tendsto η atTop (𝓝[≠] angle d m) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨he,Eventually.of_forall fun i hi => ?_⟩
    have h := hη i
    rw [show η i = angle d m from hi,angle_re] at h
    exact h.false
  simp_rw [← Parametric.exact]
  apply along_curve (constructible_exact _ _) (fun z => Parametric.point z (Limit.segment n n 0 y))
    (Parametric.analytic _ _) ht
  intro i
  rw [Parametric.exact]
  let good (a : ℕ) := eval (Limit.segment n n a y) (badSite (Complex.cosh (η i)) n a) ≠ 0
  have h : good (0*m) := (hs.1 i).1 0 (Nat.zero_le _)
  rw [Nat.zero_mul] at h
  obtain ⟨e⟩ := ((site_restriction (outside (hη i)) (Nat.zero_le n)).2 _ h).1
  refine ⟨Equiv.trans ?_ e.symm⟩
  exact Equiv.subtypeEquivRight (fun _ => funext_iff)

namespace Parametric

/-- Varying the target y while holding z fixed gives an ordinary
polynomial in the site coordinates. -/
def specialize (n : ℕ) (z : ℂ) (p : MvPolynomial (Variables n) ℂ) : Limit.Polys n :=
  bind₁ (Sum.elim (fun j => C (kernel n z j)) (fun i => X (baseIndex n i))) p

def curve (y : Limit.Point n) (z : ℂ) := point z (Limit.segment n n 0 y)

theorem eval_specialize (p : MvPolynomial (Variables n) ℂ)
    (y : Limit.Point n) (z : ℂ) :
    eval y (specialize n z p) = eval (curve y z) p := by
  let f : Variables n → Limit.Polys n :=
    Sum.elim (fun j => C (kernel n z j)) (fun i => X (baseIndex n i))
  have hf : (fun i => eval y (f i)) = curve y z := by
    funext i
    rcases i with j|j
    · simp only [f,Sum.elim_inl,eval_C,curve,point]
    simp only [f,Sum.elim_inr,eval_X,curve,point,Limit.segment,
      dite_eq_left (show eqIndex j < 2*n from (baseIndex n j).isLt)]
    rfl
  change eval y (bind₁ f p) = _
  simpa only [aeval_eq_eval,hf] using aeval_bind₁ y f p

def vanishes (p : MvPolynomial (Variables n) ℂ) :=
  ∀ y : Limit.Point n, ∀ z, eval (curve y z) p = 0

/-- If an atom does not vanish identically, one fixed parameter value
gives a nonzero polynomial in y. Away from that polynomial, the atom
can have only isolated zeros as a function of z. -/
theorem atom (a : ℂ) (p : MvPolynomial (Variables n) ℂ) :
    ∃ b : Limit.Polys n, b ≠ 0 ∧ ∀ y, eval y b ≠ 0 →
      ∀ᶠ z in 𝓝[≠] a, eval (curve y z) p = 0 ↔ vanishes p := by
  by_cases h : vanishes p
  · exact ⟨1,one_ne_zero,fun y _ => Eventually.of_forall fun z => iff_of_true (h y z) h⟩
  obtain ⟨x,hx⟩ := not_forall.mp h
  obtain ⟨u,hu⟩ := not_forall.mp hx
  refine ⟨specialize n u p,fun he => hu ?_,fun y hy => ?_⟩
  · rw [←eval_specialize,he,map_zero]
  rw [eval_specialize] at hy
  have ha : AnalyticOnNhd ℂ (fun z => eval (curve y z) p) Set.univ := by
    intro z _
    simpa only [aeval_eq_eval] using!
      AnalyticAt.aeval_mvPolynomial (f:=curve y) (analytic z (Limit.segment n n 0 y)) p
  have hz : ∀ᶠ z in 𝓝[≠] a, eval (curve y z) p ≠ 0 := by
    by_contra hh
    have hh' : ∃ᶠ z in 𝓝[≠] a, eval (curve y z) p = 0 := hh
    have e := ha.eq_of_frequently_eq (g:=fun _ => (0:ℂ)) analyticOnNhd_const hh'
    exact hy (congrFun e u)
  exact hz.mono fun _ he => iff_of_false he h

def status (c : BasicConstructibleSetData (MvPolynomial (Variables n) ℂ)) :=
  (∀ j, vanishes (c.g j)) ∧ ¬ vanishes c.f

theorem clause (a : ℂ) (c : BasicConstructibleSetData (MvPolynomial (Variables n) ℂ)) :
    ∃ b : Limit.Polys n, b ≠ 0 ∧ ∀ y, eval y b ≠ 0 →
      ∀ᶠ z in 𝓝[≠] a, pt (curve y z) ∈ c.toSet ↔ status c := by
  obtain ⟨b,hb,hf⟩ := atom a c.f
  obtain ⟨q,hq,hg⟩ := Limit.all_principal
    (fun j y => ∀ᶠ z in 𝓝[≠] a, eval (curve y z) (c.g j) = 0 ↔ vanishes (c.g j))
    (fun j => atom a (c.g j))
  refine ⟨b*q,mul_ne_zero hb hq,fun y hy => ?_⟩
  rw [map_mul,mul_ne_zero_iff] at hy
  filter_upwards [hf y hy.1,eventually_all.mpr (hg y hy.2)] with z hf' hg'
  rw [basic,status]
  exact and_congr (forall_congr' hg') (not_congr hf')

theorem stable (a : ℂ)
    {S : Set (PrimeSpectrum (MvPolynomial (Variables n) ℂ))} (hc : IsConstructible S) :
    ∃ (b : Limit.Polys n) (Q : Prop), b ≠ 0 ∧ ∀ y, eval y b ≠ 0 →
      ∀ᶠ z in 𝓝[≠] a, pt (curve y z) ∈ S ↔ Q := by
  classical
  obtain ⟨T,hT⟩ := exists_constructibleSetData_iff.mpr hc
  obtain ⟨b,hb,h⟩ := Limit.all_principal
    (fun c : ↥T => fun y =>
      ∀ᶠ z in 𝓝[≠] a, pt (curve y z) ∈ c.val.toSet ↔ status c.val)
    (fun c => clause a c.val)
  refine ⟨b,∃ c ∈ T, status c,hb,fun y hy => ?_⟩
  filter_upwards [eventually_all.mpr (h y hy)] with z hz
  have he : pt (curve y z) ∈ S ↔ ∃ c ∈ T, pt (curve y z) ∈ c.toSet := by
    rw [← hT,ConstructibleSetData.toSet]
    simp
  rw [he]
  exact exists_congr fun c => and_congr_right fun hc' => hz ⟨c,hc'⟩

end Parametric

theorem original_count_generic (n : ℕ) (hm : 2 ≤ m) (hd : d.Coprime m) :
    ∃ p : Limit.Polys n, p ≠ 0 ∧ ∀ y, eval y p ≠ 0 →
      ∀ᶠ z in 𝓝[≠] angle d m, Nonempty
        (({x : Values n 0 // original n z x = Limit.segment n n 0 y}) ≃ Fin ((2*n).choose n)) := by
  obtain ⟨p,Q,hp,h⟩ := Parametric.stable (angle d m)
    (constructible_exact (Parametric.wide n) ((2*n).choose n))
  obtain ⟨w,hw,hs⟩ := Glue.source_avoid hm hd (UnitCount.path_pos d m)
    (Glue.system n m d) hp
  have hn := original_count (UnitCount.path_pos d m) (UnitCount.path_limit d m) hs
  obtain ⟨z,hz,hz'⟩ := ((h w hw).and hn).exists
  have hQ : Q := hz.mp ((Parametric.exact _ _ _).mpr hz')
  refine ⟨p,hp,fun y hy => ?_⟩
  filter_upwards [h y hy] with z hz
  exact (Parametric.exact _ _ _).mp (hz.mpr hQ)

end XXZ.Step61.Chart
