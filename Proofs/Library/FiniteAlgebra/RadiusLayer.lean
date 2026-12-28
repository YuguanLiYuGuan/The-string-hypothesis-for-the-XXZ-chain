import XXZ.PhaseThreeRadiusFactors
import Mathlib.Analysis.Polynomial.CauchyBound

noncomputable section

section
/-! Common radial exponents, as in FusionPhysicalMarkedContinuation.reindex
and StepElevenPair.of_pairs. The finite comparison used here needs only
a matching up to a factor four in norm. Permutations can depend on the
parameter. The infinite subsequence is chosen after reindexing. -/
open Polynomial Filter Finset
open scoped Topology
namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor FusionPhysicalFrozenShift
variable {n : ℕ} {p t : ℕ → Line n}

def radial (n : ℕ) (P Q : ℂ[X]) : Prop :=
  ∃ x y : Fin (2*n) → ℂ, P.roots = univ.val.map x ∧ Q.roots = univ.val.map y ∧
    ∀ j, ‖x j‖ ≤ 4*‖y j‖ ∧ ‖y j‖ ≤ 4*‖x j‖

theorem reindex_roots {m : ℕ} {u v : Fin m → ℂ} (eq : univ.val.map u = univ.val.map v) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, v (e i) = u i := by
  classical
  have card (z : ℂ) : Fintype.card {i // u i = z} = Fintype.card {i // v i = z} := by
    have h := congrArg (Multiset.count z) eq
    simp only [Multiset.count_map] at h
    simpa only [Fintype.card_subtype,Finset.card,Finset.filter_val,eq_comm (a:=z)] using h
  let equiv (z : ℂ) : {i // u i = z} ≃ {i // v i = z} := Fintype.equivOfCardEq (card z)
  exact ⟨Equiv.ofFiberEquiv equiv,Equiv.ofFiberEquiv_map equiv⟩

def actualRoot (s : Sheet p) (i : ℕ) (j : Fin (2*n)) :=
  (p i).q ^ (s.f j) * s.germ.roots i j

theorem actual_roots (s : Sheet p) :
    ∀ᶠ i in atTop, (Fused.familyA p i).roots = univ.val.map (actualRoot s i) := by
  filter_upwards [s.germ.representation] with i he
  have eq : Fused.familyA p i = factors (actualRoot s i) := by
    apply Polynomial.funext
    intro z
    simp only [factors,eval_prod,eval_sub,eval_C,eval_X,he z,actualRoot]
  rw [eq,factors,Finset.prod_eq_multiset_prod]
  simpa only [Multiset.map_map,Function.comp_def] using
    roots_multiset_prod_X_sub_C (univ.val.map (actualRoot s i))

private theorem match_roots (s : Sheet p) (u : Sheet t)
    (rad : ∃ᶠ i in atTop, radial n (Fused.familyA p i) (Fused.familyA t i)) :
    ∃ e : Equiv.Perm (Fin (2*n)), ∃ᶠ i in atTop, ∀ j,
      ‖actualRoot s i j‖ ≤ 4*‖actualRoot u i (e j)‖ ∧
      ‖actualRoot u i (e j)‖ ≤ 4*‖actualRoot s i j‖ := by
  apply frequently_exists.mp
  apply (rad.and_eventually ((actual_roots s).and (actual_roots u))).mono
  rintro i ⟨⟨x,y,hx,hy,hxy⟩,h₁,h₂⟩
  obtain ⟨e,he⟩ := reindex_roots (h₁.symm.trans hx)
  obtain ⟨f,hf⟩ := reindex_roots (hy.symm.trans h₂)
  refine ⟨e.trans f,fun j => ?_⟩
  simpa only [Equiv.trans_apply,hf,he] using hxy (e j)

private theorem lower {a b : ℤ} {v w q : ℕ → ℂ} {V W : ℂ}
    (hq : Tendsto q atTop (𝓝 0)) (nq : ∀ i, q i ≠ 0)
    (hv : Tendsto v atTop (𝓝 V)) (hw : Tendsto w atTop (𝓝 W)) (nv : V ≠ 0)
    (le : ∃ᶠ i in atTop, ‖q i ^ a * v i‖ ≤ 4*‖q i ^ b * w i‖) : b ≤ a := by
  by_contra! bad
  have e := ((FusionPhysicalFrozenRows.positive_pow hq (sub_pos.mpr bad)).mul hw).norm.const_mul
    (4:ℝ)
  simp only [zero_mul,norm_zero,mul_zero] at e
  obtain ⟨i,hi,lt⟩ := (le.and_eventually
    (e.eventually_lt hv.norm (norm_pos_iff.mpr nv))).exists
  change 4 * ‖q i ^ (b-a) * w i‖ < ‖v i‖ at lt
  have cmp := mul_lt_mul_of_pos_left lt (norm_pos_iff.mpr (zpow_ne_zero a (nq i)))
  rw [←mul_assoc,mul_comm _ (4:ℝ),mul_assoc,←norm_mul,←mul_assoc,←zpow_add₀ (nq i),
    show a+(b-a)=b by omega,←norm_mul] at cmp
  exact hi.not_gt cmp

theorem common_layers (s : Sheet p) (u : Sheet t) (same : ∀ i, (p i).q = (t i).q)
    (rad : ∃ᶠ i in atTop, radial n (Fused.familyA p i) (Fused.familyA t i)) :
    ∃ e : Equiv.Perm (Fin (2*n)), ∀ j, s.f j = u.f (e j) := by
  obtain ⟨e,he⟩ := match_roots s u rad
  refine ⟨e,fun j => le_antisymm ?_ ?_⟩
  · apply lower s.small (fun i => (p i).q_ne) (u.germ.leading (e j))
      (s.germ.leading j) (u.nz (e j))
    exact he.mono fun i hi => by simpa only [actualRoot,same] using (hi j).2
  · apply lower s.small (fun i => (p i).q_ne) (s.germ.leading j)
      (u.germ.leading (e j)) (s.nz j)
    exact he.mono fun i hi => by simpa only [actualRoot,same] using (hi j).1

theorem common_shape (s : Sheet p) (u : Sheet t) (same : ∀ i, (p i).q = (t i).q)
    (rad : ∃ᶠ i in atTop, radial n (Fused.familyA p i) (Fused.familyA t i)) :
    s.shape = u.shape := by
  obtain ⟨e,he⟩ := common_layers s u same rad
  have cnt (k : ℤ) : FusionPhysicalFrozenGrid.rowSize s.f k =
      FusionPhysicalFrozenGrid.rowSize u.f k :=
    Fintype.sum_equiv e _ _ fun i => by rw [he]
  funext j
  have hs := ShapeData.sizes s.data j.val
  have ht := ShapeData.sizes u.data j.val
  rw [cnt,cnt,ht] at hs
  exact (Nat.add_left_cancel hs).symm

end XXZ.Arithmetic.Exterior
end

section
/-! Unit modulus and the initial radial layers. Adapted from the old
FusionPhysicalFrozenModuli 7–100 and StepElevenPair.of_pairs. The inputs
here are the actual 4.36 sheet equations and physical reciprocity. -/
open Polynomial Filter Finset Complex
open scoped Topology
namespace XXZ.FusionPhysicalFrozenModuli
open FusionPhysicalFrozenDescent (columns)
open FusionPhysicalFrozenColumnRoots (marks poly)
open FusionPhysicalFrozenHoleCounts (level)
open FusionPhysicalFrozenGrid (gridSize rowSize)
open FusionPhysicalAnnulus (U)
open FusionPhysicalFrozenRows (Germ layer factor)
variable {I T:Type*} [Fintype I] {f:I→ℤ} {b:I→ℂ}

/-- At a layer containing a marked root, the grid size is nonzero. A root
of U is -1, and every root of the other factor has a positive power equal
to one. -/
private theorem grid_root {j:ℕ} {i:I} (at_level:f i=(j:ℤ)-1) {z:ℂ}
    (rt:(U j*(1-X^(gridSize f j)):ℂ[X]).IsRoot z):‖z‖=1:=by
  classical
  have lower:1≤rowSize f ((j:ℤ)-1):=by
    simpa [rowSize,at_level] using Finset.single_le_sum (s:=univ) (f:=fun k:I=>if f k=(j:ℤ)-1 then 1 else 0)
      (fun _ _=>Nat.zero_le _) (mem_univ i)
  have live:0<gridSize f j:=by unfold gridSize;omega
  simp only [IsRoot.def,eval_mul,eval_sub,eval_one,eval_pow,eval_X,mul_eq_zero] at rt
  rcases rt with ep|power
  · unfold U at ep
    split at ep
    · simp only [eval_add,eval_X,eval_one] at ep
      rw [show z= -1 by linear_combination ep];norm_num
    · simp at ep
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) live.ne').mp
    rw [←norm_pow,(sub_eq_zero.mp power).symm,norm_one]

/-- No upper bound on the exponents or on the leading coefficients is part
of the input; the largest occupied non-unit level would have to recur two
levels above itself. -/
theorem nonnegative
    (rows:∀(j:ℕ),0<j → (∃i,(j:ℤ)-1≤f i) →
      level f b ((j:ℤ)-1)=level f b ((j:ℤ)+1)*poly (columns f b j) ∧
      poly (columns f b j)∣U j*(1-X^(gridSize f j))) (i:I) (above:0≤f i) :
    ‖b i‖=1:=by
  classical
  by_contra bad
  let bads:=univ.filter (fun k:I=>0≤f k ∧ ‖b k‖≠1)
  obtain ⟨a,ha,largest⟩:=bads.exists_max_image f ⟨i,mem_filter.mpr ⟨mem_univ _,above,bad⟩⟩
  obtain ⟨_,na,off⟩:=mem_filter.mp ha
  let j:ℕ:=(f a).toNat+1
  have at_level:f a=(j:ℤ)-1:=by dsimp [j];omega
  obtain ⟨split,grid⟩:=rows j (Nat.succ_pos _) ⟨a,at_level.ge⟩
  have ma:b a∈marks f b ((j:ℤ)-1):=Multiset.mem_map.mpr
    ⟨a,Finset.mem_val.mpr (mem_filter.mpr ⟨mem_univ _,at_level⟩),rfl⟩
  have low:(level f b ((j:ℤ)-1)).IsRoot (b a):=by
    rw [FusionPhysicalFrozenColumnRoots.of_marks]
    apply isRoot_of_mem_roots
    rwa [FusionPhysicalFrozenColumnRoots.roots]
  rw [split,IsRoot.def,eval_mul,mul_eq_zero] at low
  rcases low with top|col
  · rw [FusionPhysicalFrozenColumnRoots.of_marks] at top
    have mem: b a∈marks f b ((j:ℤ)+1):=by
      rw [←FusionPhysicalFrozenColumnRoots.roots (marks f b ((j:ℤ)+1))]
      exact (mem_roots (FusionPhysicalFrozenColumnRoots.monic _).ne_zero).mpr top
    obtain ⟨k,up,eq⟩:=FusionPhysicalFrozenColumnRoots.member mem
    have hk:k∈bads:=mem_filter.mpr ⟨mem_univ _,by omega,eq ▸ off⟩
    have contra:=largest k hk
    omega
  · exact off (grid_root at_level ((show (poly (columns f b j)).IsRoot (b a) from col).dvd grid))

/-- Exact reciprocity of the finite polynomial gives a partner in the
opposite layer. The moving evaluation point can be the inverse of a
specific root, and the limit is valid there even for a repeated root. -/
theorem inverse_partner {l:Filter T} [NeBot l] {q:T→ℂ} {A:T→ℂ[X]} {L:ℕ}
    (g:Germ l q A f b) (nq:∀ᶠ t in l,q t≠0) (lim:Tendsto q l (𝓝 0))
    (nz:∀i,b i≠0) (recip:∀ᶠ t in l,∀z:ℂ,z≠0 → (A t).eval z=z^L*(A t).eval z⁻¹) (i:I) :
    ∃k,f k= -f i ∧ b k=(b i)⁻¹:=by
  classical
  have cv:=FusionPhysicalFrozenRows.eval g nq lim (-(f i)) ((g.leading i).inv₀ (nz i))
  have zero:∀ᶠ t in l,
      (A t).eval ((q t)^(-f i)*(g.roots t i)⁻¹)/(q t)^(FusionPhysicalFrozenRows.order f (-f i))=0:=by
    filter_upwards [nq,recip,g.representation,(g.leading i).eventually_ne (nz i)] with t qt rec rep live
    let z:=(q t)^(f i)*g.roots t i
    have ne:z≠0:=mul_ne_zero (zpow_ne_zero _ qt) live
    have root:(A t).eval z=0:=by
      rw [rep]
      exact prod_eq_zero (mem_univ i) (sub_self z)
    have invroot:(A t).eval z⁻¹=0:=by rw [rec _ (inv_ne_zero ne),inv_inv,root,mul_zero]
    have inv:z⁻¹=(q t)^(-f i)*(g.roots t i)⁻¹:=by simp [z,zpow_neg,mul_comm]
    rw [←inv,invroot,zero_div]
  have e:layer f b (-f i) (b i)⁻¹=0:=tendsto_nhds_unique cv (tendsto_const_nhds.congr' (zero.mono (fun _ h=>h.symm)))
  obtain ⟨k,_,vanish⟩:=prod_eq_zero_iff.mp e
  rcases lt_trichotomy (f k) (-(f i)) with below|same|above
  · exact False.elim ((neg_ne_zero.mpr (nz k)) (by simpa [FusionPhysicalFrozenRows.factor,below] using vanish))
  · refine ⟨k,same,?_⟩
    exact (sub_eq_zero.mp (by simpa [FusionPhysicalFrozenRows.factor,same] using vanish)).symm
  · exact False.elim ((inv_ne_zero (nz i)) (by simpa [FusionPhysicalFrozenRows.factor,not_lt.mpr above.le,above] using vanish))

end XXZ.FusionPhysicalFrozenModuli

namespace XXZ.Arithmetic.Exterior
open Step61.Fixed.Comparison Step61.Fixed.Anchor
open FusionPhysicalFrozenModuli
variable {n : ℕ} {p : ℕ → Line n}

theorem leading_unit (s : Sheet p) (i : Fin (2*n)) : ‖s.b i‖ = 1 := by
  have pos (j : Fin (2*n)) (hj : 0 ≤ s.f j) : ‖s.b j‖ = 1 := by
    apply nonnegative (f:=s.f) _ j hj
    intro k hk active
    have row := FusionPhysicalFrozenAllColumns.physical s.data hk active
    exact ⟨row.factor,row.grid⟩
  rcases le_or_gt 0 (s.f i) with h|neg
  · exact pos i h
  obtain ⟨k,hk,eq⟩ := inverse_partner (L:=2*n) s.germ
    (Eventually.of_forall (fun i => (p i).q_ne)) s.small s.nz
    (Eventually.of_forall fun i _ h => Fused.baxter_reciprocal (p i) h) i
  have norm := pos k (by omega)
  rw [eq,norm_inv,inv_eq_one] at norm
  exact norm

def Seed (q : ℂ) (A : ℂ[X]) (f : Fin (2*n) → ℤ) :=
  ∃ z : Fin (2*n) → ℂ, A.roots = univ.val.map (fun j => q^(f j)*z j) ∧
    ∀ j, 1/2 ≤ ‖z j‖ ∧ ‖z j‖ ≤ 2

theorem actual_seed (s : Sheet p) :
    ∀ᶠ i in atTop, Seed (p i).q (Fused.familyA p i) s.f := by
  have bd : ∀ᶠ i in atTop, ∀ j, 1/2 ≤ ‖s.germ.roots i j‖ ∧ ‖s.germ.roots i j‖ ≤ 2 := by
    apply eventually_all.mpr
    intro j
    have h := (s.germ.leading j).norm
    rw [leading_unit] at h
    exact h.eventually (Icc_mem_nhds (by norm_num) (by norm_num))
  filter_upwards [bd,actual_roots s] with i hi he
  exact ⟨s.germ.roots i,he,hi⟩

theorem Seed.radial_of_same {q : ℂ} {A B : ℂ[X]} {f : Fin (2*n) → ℤ}
    (a : Seed q A f) (b : Seed q B f) : radial n A B := by
  obtain ⟨x,hx,px⟩ := a
  obtain ⟨y,hy,py⟩ := b
  refine ⟨_,_,hx,hy,fun i => ?_⟩
  simp only [norm_mul]
  constructor
  · rw [mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(px i).2,(py i).1]) (norm_nonneg _)
  · rw [mul_left_comm (4:ℝ)]
    exact mul_le_mul_of_nonneg_left (by linarith [(py i).2,(px i).1]) (norm_nonneg _)

end XXZ.Arithmetic.Exterior
end

section
/-! Compactness and descent for tuples of polynomial roots, from
SpectrumDiskHomotopy, PolynomialRegionCount.descend and
StepElevenRadialBound.clopen_wideNineEleven. -/
open Polynomial Set Metric Topology
open scoped NNReal
namespace XXZ.Arithmetic.Exterior

theorem enumerate_roots {d : ℕ} {A : ℂ[X]} (h : A.natDegree = d) :
    ∃ v : Fin d → ℂ, Finset.univ.val.map v = A.roots := by
  suffices ∀ (m : Multiset ℂ) (k : ℕ), m.card = k →
      ∃ v : Fin k → ℂ, Finset.univ.val.map v = m from
    this _ d ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans h)
  intro m k hk
  subst k
  induction m using Quotient.inductionOn with
  | _ l =>
    change ∃ v : Fin l.length → ℂ, Finset.univ.val.map v = (l : Multiset ℂ)
    exact ⟨l.get, by rw [Fin.univ_val_map, List.ofFn_get]⟩

theorem roots_tuple {d : ℕ} (v : Fin d → ℂ) :
    (∏ i, (X-C (v i))).roots = Finset.univ.val.map v := by
  simpa only [Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using
    roots_multiset_prod_X_sub_C (Finset.univ.val.map v)

/-- A symmetric observation on all roots descends continuously to the
parameter. No continuous choice or ordering of the roots is needed. -/
theorem descend {Y Z : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [TopologicalSpace Z] {d : ℕ} (A : Y → ℂ[X]) (mon : ∀ x, (A x).Monic)
    (deg : ∀ x, (A x).natDegree = d) (ca : ∀ i, Continuous fun x => (A x).coeff i)
    (g : Y → Z) (obs : ContinuousOn (fun p : Y × (Fin d → ℂ) => g p.1)
      {p : Y × (Fin d → ℂ) | A p.1 = ∏ i : Fin d, (X - C (p.2 i))}) : Continuous g := by
  classical
  let M (x : Y) : ℝ≥0 := ∑ i ∈ Finset.range d, ‖(A x).coeff i‖₊
  have cm : Continuous M := continuous_finsetSum _ fun i _ => (ca i).nnNorm
  obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image cm.continuousOn
  have bound (x : Y) (z : ℂ) (hz : (A x).IsRoot z) :
      z ∈ closedBall (0:ℂ) ((R+1:ℝ≥0):ℝ) := by
    have le : (Finset.range d).sup (fun k => ‖(A x).coeff k‖₊) ≤ R :=
      Finset.sup_le fun k hk => (Finset.single_le_sum (fun a _ => (show 0 ≤ ‖(A x).coeff a‖₊ from bot_le))
        hk).trans (hR ⟨x,mem_univ _,rfl⟩)
    have hc : (A x).cauchyBound ≤ R+1 := by
      simp only [cauchyBound,(mon x).leadingCoeff,deg,nnNorm_one,div_one]
      gcongr
    exact mem_closedBall_zero_iff.mpr
      ((hz.norm_lt_cauchyBound (mon x).ne_zero).le.trans (by exact_mod_cast hc))
  have probes (z : ℂ) : Continuous fun x => (A x).eval z := by
    have ev (x : Y) : (A x).eval z = ∑ i ∈ Finset.range (d+1), (A x).coeff i*z^i :=
      eval_eq_sum_range' ((deg x).trans_lt (Nat.lt_succ_self _)) z
    simp_rw [ev]
    exact continuous_finsetSum _ fun i _ => (ca i).mul continuous_const
  let T := {p : Y × (Fin d → ℂ) | A p.1 = ∏ i : Fin d, (X - C (p.2 i))}
  have root (p : T) (i : Fin d) : (A p.1.1).IsRoot (p.1.2 i) := by
    rw [p.2,IsRoot.def,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  have closed : IsClosed T := by
    have eq : T = ⋂ z : ℂ, {p : Y × (Fin d → ℂ) | (A p.1).eval z = ∏ i, (z - p.2 i)} := by
      ext p
      simp only [T,mem_ofPred_eq,mem_iInter]
      exact ⟨fun h z => by rw [h];simp [eval_prod],
        fun h => Polynomial.funext (by simpa [eval_prod] using h)⟩
    rw [eq]
    exact isClosed_iInter fun z => isClosed_eq ((probes z).comp continuous_fst)
      (continuous_finsetProd _ fun i _ =>
        continuous_const.sub ((continuous_apply i).comp continuous_snd))
  have compactT : IsCompact T := by
    apply (isCompact_univ.prod (isCompact_univ_pi fun _ : Fin d =>
      isCompact_closedBall (0:ℂ) ((R+1:ℝ≥0):ℝ))).of_isClosed_subset closed
    exact fun p hp => ⟨mem_univ _, fun i _ => bound _ _ (root ⟨p,hp⟩ i)⟩
  let _ : CompactSpace T := isCompact_iff_compactSpace.mp compactT
  let π (p : T) : Y := p.1.1
  have onto : Function.Surjective π := by
    intro a
    obtain ⟨v,hv⟩ := enumerate_roots (deg a)
    have hp := (IsAlgClosed.splits _).eq_prod_roots_of_monic (mon a)
    rw [←hv] at hp
    exact ⟨⟨(a,v),by simpa only [T,mem_ofPred_eq,Multiset.map_map,Function.comp_def,
      Finset.prod_eq_multiset_prod] using hp⟩,rfl⟩
  have quotient : IsQuotientMap π := IsQuotientMap.of_surjective_continuous onto
    (continuous_fst.comp continuous_subtype_val)
  exact quotient.continuous_iff.mpr obs.domRestrict

end XXZ.Arithmetic.Exterior
end

section
/-! StepElevenRadialBound.strict_wideNineEleven and
clopen_wideNineEleven. Only the strict shell estimate at a single
solution is required. No permutation of roots along a path is fixed. -/
open Polynomial Set Metric Topology
namespace XXZ.Arithmetic.Exterior
variable {n : ℕ} {a q : ℂ} {A Q : ℂ[X]} {f : Fin (2*n) → ℤ}

def RadialEstimate (n : ℕ) : Prop :=
  ∀ {q : ℂ} {A B : ℂ[X]}, Equations (2*n) q A B → q ≠ 0 → ‖q‖ ≤ 1/4294967296 →
    ∀ {v : Fin (2*n) → ℂ} {f : Fin (2*n) → ℤ}, A.roots = Finset.univ.val.map v →
      (∀ i, 1/2 ≤ ‖v i/q^(f i)‖ ∧ ‖v i/q^(f i)‖ ≤ 2) →
      ∀ i, 1/2 < ‖v i/q^(f i)‖ ∧ ‖v i/q^(f i)‖ < 2

private theorem seed_iff (nq : q ≠ 0) : Seed q A f ↔
    ∃ v : Fin (2*n) → ℂ, A.roots = Finset.univ.val.map v ∧
      ∀ i, 1/2 ≤ ‖v i/q^(f i)‖ ∧ ‖v i/q^(f i)‖ ≤ 2 := by
  constructor
  · rintro ⟨w,hw,h⟩
    exact ⟨_,hw,fun i => by simpa [zpow_ne_zero _ nq] using h i⟩
  · rintro ⟨v,hv,h⟩
    refine ⟨fun i => v i / q^(f i),?_,h⟩
    simpa only [mul_div_cancel₀ _ (zpow_ne_zero _ nq)] using hv

theorem tuple_perm {d : ℕ} (v : Fin d → ℂ) (e : Equiv.Perm (Fin d)) :
    Finset.univ.val.map (fun i => v (e i)) = Finset.univ.val.map v := by
  rw [show (fun i => v (e i)) = v ∘ e from rfl,←Multiset.map_map]
  simp

theorem RadialEstimate.clopen (h : RadialEstimate n)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    (f : Fin (2*n) → ℤ) (q : Y → ℂ) (A B : Y → ℂ[X])
    (eqs : ∀ x, Equations (2*n) (q x) (A x) (B x)) (cq : Continuous q)
    (nq : ∀ x, q x ≠ 0) (tiny : ∀ x, ‖q x‖ ≤ 1/4294967296)
    (coeff : ∀ i, Continuous (fun x => (A x).coeff i)) :
    IsClopen {x : Y | Seed (q x) (A x) f} := by
  classical
  let G : Set Y := {x | Seed (q x) (A x) f}
  apply (continuous_boolIndicator_iff_isClopen G).mp
  apply descend A (fun y => (eqs y).monic) (fun y => (eqs y).exact_degree) coeff
  let T : Set (Y × (Fin (2*n) → ℂ)) := {p | A p.1 = ∏ i, (X-C (p.2 i))}
  let b (e : Equiv.Perm (Fin (2*n))) (i : Fin (2*n)) (p : T) :=
    ‖p.val.2 (e i)/(q p.val.1)^(f i)‖
  have cont (e : Equiv.Perm (Fin (2*n))) (i : Fin (2*n)) : Continuous (b e i) := by
    apply Continuous.norm
    apply Continuous.div
    · exact (continuous_apply (e i)).comp (continuous_snd.comp continuous_subtype_val)
    · apply continuous_iff_continuousAt.mpr
      exact fun p => (cq.comp (continuous_fst.comp continuous_subtype_val)).continuousAt.zpow₀ _
        (Or.inl (nq p.val.1))
    · exact fun p => zpow_ne_zero _ (nq p.val.1)
  have list_roots (p : T) : (A p.val.1).roots = Finset.univ.val.map p.val.2 := by
    rw [p.property,roots_tuple]
  have good (p : T) : p.val.1 ∈ G ↔ ∃ e : Equiv.Perm (Fin (2*n)),
      ∀ i, 1/2 ≤ b e i p ∧ b e i p ≤ 2 := by
    change Seed _ _ _ ↔ _
    rw [seed_iff (nq _)]
    constructor
    · rintro ⟨v,rs,reg⟩
      obtain ⟨e,he⟩ := reindex_roots (rs.symm.trans (list_roots p))
      exact ⟨e,fun i => by simpa only [b,he] using reg i⟩
    · rintro ⟨e,hg⟩
      exact ⟨fun i => p.val.2 (e i),(list_roots p).trans (tuple_perm _ e).symm,hg⟩
  have inner (p : T) : p.val.1 ∈ G ↔ ∃ e : Equiv.Perm (Fin (2*n)),
      ∀ i, 1/2 < b e i p ∧ b e i p < 2 := by
    constructor
    · intro mem
      obtain ⟨v,rs,reg⟩ := (seed_iff (nq p.val.1) (f:=f) (A:=A p.val.1)).mp mem
      obtain ⟨e,he⟩ := reindex_roots (rs.symm.trans (list_roots p))
      have st := h (eqs _) (nq _) (tiny _) rs reg
      exact ⟨e,fun i => by simpa only [b,he] using st i⟩
    · rintro ⟨e,hs⟩
      exact (good p).mpr ⟨e,fun i => ⟨(hs i).1.le,(hs i).2.le⟩⟩
  change ContinuousOn (Prod.fst ⁻¹' G).boolIndicator T
  rw [continuousOn_boolIndicator_iff_isClopen]
  let U : Set T := {p | p.val.1 ∈ G}
  change IsClopen U
  constructor
  · rw [show U = ⋃ e, ⋂ i, {p : T | 1/2 ≤ b e i p ∧ b e i p ≤ 2} by
      ext p;simpa only [U,mem_iUnion,mem_iInter,mem_ofPred_eq] using good p]
    exact isClosed_iUnion_of_finite fun e => isClosed_iInter fun i =>
      isClosed_Icc.preimage (cont e i)
  · rw [show U = ⋃ e, ⋂ i, {p : T | 1/2 < b e i p ∧ b e i p < 2} by
      ext p;simpa only [U,mem_iUnion,mem_iInter,mem_ofPred_eq] using inner p]
    exact isOpen_iUnion fun e => isOpen_iInter_of_finite fun i =>
      isOpen_Ioo.preimage (cont e i)

theorem Across.seed (family : Across n a A Q) (strict : RadialEstimate n)
    (seed : Seed (Complex.exp (-a)) A f) : Seed (Complex.exp (-a)) Q f := by
  obtain ⟨Y,_,_,_,_,e,A,B,x,y,ce,ca,tiny,eqs,ex,ey,ax,ay⟩ := family
  have all := strict.clopen f (fun x => Complex.exp (-e x)) A B eqs
    (Complex.continuous_exp.comp ce.neg) (fun _ => Complex.exp_ne_zero _) tiny ca
  have full := all.eq_univ ⟨x,by simpa only [mem_ofPred_eq,ex,ax] using seed⟩
  have mem := full.ge (mem_univ y)
  simpa only [mem_ofPred_eq,ey,ay] using mem

end XXZ.Arithmetic.Exterior
end

