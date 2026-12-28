import XXZ.PhaseThreeRadiusResult
import Mathlib.Topology.Connected.CardComponents

/-! Exterior D.6 and continuation24 R1.5, the number of incident sheets.
    Use the characteristic polynomial of a separating linear combination,
    keeping every root with multiplicity. Equality for all weights makes
    the list of joint values independent of the separating combination.
    This uses the same coefficient comparison as BetheCommonPolynomial
    and the compact descent argument of PhaseThreeRadiusLayer. -/

noncomputable section
open Polynomial Matrix Set Filter
open scoped Classical Topology
namespace XXZ.Arithmetic.Axis
open Step33 Step37 Step61.Fixed.Comparison Exterior

variable {n : ℕ} {Y : Set ℂ}
abbrev D (n : ℕ) := Fintype.card (Word n)

def weight (t : ℂ) (p : graph n Y) : ℂ := ∑ i, t^i.val * p.val.2 i

def pencil (n : ℕ) (y t : ℂ) : Sq n ℂ := ∑ i, t^i.val • samples n y i

def Complete (y : Y) (v : Fin (D n) → graph n Y) : Prop :=
  (∀ i, proj (v i) = y) ∧ ∀ t : ℂ,
    (pencil n y.val t).charpoly = ∏ i, (X - C (weight t (v i)))

private theorem eval_char (A : Sq n ℂ) (e : ℂ) :
    A.charpoly.eval e = (e • (1 : Sq n ℂ) - A).det := by
  rw [Matrix.eval_charpoly]
  congr 1
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul, mul_ite]

private def linear (p : graph n Y) : ℂ[X] := ∑ i, monomial i.val (p.val.2 i)

private theorem linear_eval (p : graph n Y) (t : ℂ) : (linear p).eval t = weight t p := by
  simp [linear,weight,eval_finsetSum,mul_comm]

private theorem linear_inj {p q : graph n Y} (h : proj p = proj q)
    (eq : linear p = linear q) : p = q := by
  apply Subtype.ext
  refine Prod.ext h ?_
  funext i
  have c := congrArg (fun P : ℂ[X] => P.coeff i.val) eq
  simpa [linear,finsetSum_coeff,coeff_monomial,Finsupp.single_apply,Fin.val_inj] using c

private def pencilDet (n : ℕ) (y e : ℂ) : ℂ[X] :=
  (Matrix.of fun i j => C ((e • (1 : Sq n ℂ)) i j) -
    ∑ k, monomial k.val (samples n y k i j)).det

private theorem pencilDet_eval (n : ℕ) (y e t : ℂ) :
    (pencilDet n y e).eval t = (pencil n y t).charpoly.eval e := by
  rw [eval_char]
  unfold pencilDet
  change evalRingHom t _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply,eval_finsetSum,pencil,Matrix.sum_apply,mul_comm]

private theorem member_of_root (y : Y) (sm : ‖Complex.exp (-y.val)‖ < 1)
    (t z : ℂ) (hz : z ∈ (pencil n y.val t).charpoly.roots) :
    ∃ p : graph n Y, proj p = y ∧ weight t p = z := by
  obtain ⟨c,v,nv,he,hw⟩ := Bethe.joint_for_combination (samples n y.val)
    (fun i j => commutes (value_mem _ sm _) (value_mem _ sm _)) t z
    ((Bethe.spectral_root_iff _ _).mp hz)
  exact ⟨⟨(y,c),(sample_iff sm c).mpr ⟨v,nv,he⟩⟩,rfl,hw⟩

theorem complete_exists (n : ℕ) (y : Y) (sm : ‖Complex.exp (-y.val)‖ < 1) :
    ∃ v : Fin (D n) → graph n Y, Complete y v := by
  let S := (proj (n:=n)) ⁻¹' ({y} : Set Y)
  let _ : Finite S := (finite_fiber y).to_subtype
  have atEach (t : ℂ) : ∃ v : Fin (D n) → S,
      (pencil n y.val t).charpoly = ∏ i, (X - C (weight t (v i).val)) := by
    let A := pencil n y.val t
    obtain ⟨w,hw⟩ := enumerate_roots (show A.charpoly.natDegree = D n from A.charpoly_natDegree_eq_dim)
    have mem (i) : w i ∈ A.charpoly.roots := by
      rw [←hw];exact Multiset.mem_map.mpr ⟨i,Finset.mem_val.mpr (Finset.mem_univ i),rfl⟩
    choose p hp he using fun i => member_of_root y sm t (w i) (mem i)
    refine ⟨fun i => ⟨p i,hp i⟩,?_⟩
    have h := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
    rw [←hw] at h
    simpa only [he,Multiset.map_map,Function.comp_def,Finset.prod_eq_multiset_prod] using h
  choose v hv using atEach
  obtain ⟨w,hw⟩ := Finite.exists_infinite_fiber v
  have inf : (v ⁻¹' {w}).Infinite := Set.infinite_coe_iff.mp hw
  refine ⟨fun i => (w i).val,fun i => (w i).property,?_⟩
  intro t
  apply Polynomial.funext
  intro e
  have poly : pencilDet n y.val e = ∏ i, (C e - linear (w i).val) := by
    apply eq_of_infinite_eval_eq
    apply inf.mono
    intro s hs
    change v s = w at hs
    rw [←hs]
    simp only [mem_ofPred_eq,pencilDet_eval,hv,eval_prod,eval_sub,eval_X,eval_C,linear_eval]
  rw [←pencilDet_eval,poly]
  simp only [eval_prod,eval_sub,eval_C,linear_eval,eval_X]

variable {y : Y} {u v : Fin (D n) → graph n Y}

theorem Complete.cover (h : Complete y v) (p : graph n Y) (hp : proj p = y)
    (sm : ‖Complex.exp (-y.val)‖ < 1) : ∃ i, v i = p := by
  let S (t : ℂ) := (pencil n y.val t).charpoly
  have hit (t : ℂ) : ∃ i, weight t (v i) = weight t p := by
    have ss : weight t p ∈ (S t).roots := by
      rw [Bethe.spectral_root_iff]
      have a : PhysicalLine n y.val (recover n p.val.2) := hp ▸ p.property
      exact (spectrum_iff sm _).mp a t
    unfold S at ss
    rw [h.2 t,roots_tuple] at ss
    obtain ⟨i,_,eq⟩ := Multiset.mem_map.mp ss
    exact ⟨i,eq⟩
  choose a ha using hit
  obtain ⟨i,hi⟩ := Finite.exists_infinite_fiber a
  refine ⟨i,linear_inj ((h.1 i).trans hp.symm) ?_⟩
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_coe_iff.mp hi).mono
  intro s hs
  change a s = i at hs
  simpa only [mem_ofPred_eq,linear_eval,←hs] using ha s

theorem Complete.reindex (h : Complete y v) (g : Complete y u) :
    ∃ e : Equiv.Perm (Fin (D n)), ∀ i, v (e i) = u i := by
  have all (t : ℂ) : ∃ e : Equiv.Perm (Fin (D n)), ∀ i, weight t (v (e i)) = weight t (u i) := by
    have eq := congrArg Polynomial.roots ((g.2 t).symm.trans (h.2 t))
    rw [roots_tuple,roots_tuple] at eq
    exact reindex_roots eq
  choose a ha using all
  obtain ⟨e,hi⟩ := Finite.exists_infinite_fiber a
  refine ⟨e,fun i => linear_inj ((h.1 _).trans (g.1 _).symm) ?_⟩
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_coe_iff.mp hi).mono
  intro s hs
  change a s = e at hs
  simpa only [mem_ofPred_eq,linear_eval,←hs] using ha s i

private def full (n : ℕ) (Y : Set ℂ) : Set (Y × (Fin (D n) → graph n Y)) :=
  {p | Complete p.1 p.2}

private theorem full_closed (n : ℕ) (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) :
    IsClosed (full n Y) := by
  let U := Y × (Fin (D n) → graph n Y)
  have eq : full n Y = (⋂ i, {p : U | proj (p.2 i) = p.1}) ∩
      ⋂ t : ℂ, ⋂ e : ℂ, {p : U |
        (e • (1 : Sq n ℂ) - pencil n p.1.val t).det = ∏ i, (e - weight t (p.2 i))} := by
    ext p
    simp only [full,Complete,mem_ofPred_eq,mem_inter_iff,mem_iInter]
    exact and_congr Iff.rfl (forall_congr' fun t => ⟨
      fun h e => by
        change (e • (1 : Sq n ℂ) - pencil n p.1.val t).det = _
        rw [←eval_char,h]; simp [eval_prod],
      fun h => Polynomial.funext fun e => by
        rw [eval_char];simp [eval_prod];exact h e⟩)
  have ci (i : Fin (D n)) : Continuous (fun p : U => (p.2 i).val) :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)
  rw [eq]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_eq
    (continuous_fst.comp (ci i)) continuous_fst) ?_
  refine isClosed_iInter fun t => isClosed_iInter fun e => isClosed_eq ?_ ?_
  · have c : Continuous (fun p : U => pencil n p.1.val t) :=
      continuous_finsetSum _ fun i _ =>
        ((continuous_samples n sm i).comp continuous_fst).const_smul (t^i.val)
    exact (continuous_const.sub c).matrix_det
  · exact continuous_finsetProd _ fun i _ => continuous_const.sub
      (continuous_finsetSum _ fun j _ => continuous_const.mul
        ((continuous_apply j).comp (continuous_snd.comp (ci i))))

/-- A clopen collection of joint values has constant total multiplicity.
    There is no choice of an ordering continuous in the parameter. -/
theorem count_constant (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1)
    (h : Complete y v) {z : Y} (g : Complete z u)
    (c : graph n Y → ℕ) (cc : Continuous c) :
    ∑ i, c (v i) = ∑ i, c (u i) := by
  let _ : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  let _ : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp hp
  let _ : CompactSpace (graph n Y) := isCompact_iff_compactSpace.mp (graph_compact n hc sm)
  let _ : CompactSpace (full n Y) := isCompact_iff_compactSpace.mp (full_closed n sm).isCompact
  let π (p : full n Y) : Y := p.val.1
  choose w hw using fun a : Y => complete_exists n a (sm _ a.property)
  have sur : Function.Surjective π := fun a => ⟨⟨(a,w a),hw a⟩,rfl⟩
  have quot : Topology.IsQuotientMap π := Topology.IsQuotientMap.of_surjective_continuous
    sur (continuous_fst.comp continuous_subtype_val)
  let cnt (a : Y) := ∑ i, c (w a i)
  have eq (a : Y) (l : Fin (D n) → graph n Y) (hl : Complete a l) :
      cnt a = ∑ i, c (l i) := by
    obtain ⟨e,he⟩ := (hw a).reindex hl
    exact Fintype.sum_equiv e.symm _ _ (fun i => congrArg c (by rw [←he,e.apply_symm_apply]))
  have co : Continuous cnt := by
    apply quot.continuous_iff.mpr
    have con : Continuous (fun p : full n Y => ∑ i, c (p.val.2 i)) :=
      continuous_finsetSum _ fun i _ => cc.comp ((continuous_apply i).comp
        (continuous_snd.comp continuous_subtype_val))
    exact con.congr fun p => (eq _ _ p.property).symm
  rw [←eq _ _ h,←eq _ _ g]
  exact co.isConst_of_preconnectedSpace _ _

theorem component_open (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) (p : graph n Y) :
    IsClopen (connectedComponent p) := by
  let _ : CompactSpace (graph n Y) := isCompact_iff_compactSpace.mp (graph_compact n hc sm)
  let _ : ConnectedSpace Y := isConnected_iff_connectedSpace.mp ⟨⟨_,(proj p).property⟩,hp⟩
  have cp : Continuous (proj (n:=n) (Y:=Y)) := continuous_fst.comp continuous_subtype_val
  let _ : Finite (ConnectedComponents (graph n Y)) :=
    (projection_open n sm).finite_connectedComponents_of_finite_preimage_singleton_of_connectedSpace
      cp.isClosedMap (finite_fiber (proj p))
  rw [←connectedComponents_preimage_singleton]
  exact (isClopen_discrete _).preimage ConnectedComponents.continuous_coe

theorem visits (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1)
    (h : Complete y v) {z : Y} (g : Complete z u) (p : graph n Y) :
    (Finset.univ.filter fun i => v i ∈ connectedComponent p).card =
      (Finset.univ.filter fun i => u i ∈ connectedComponent p).card := by
  let c (w : graph n Y) : ℕ := if w ∈ connectedComponent p then 1 else 0
  have cc : Continuous c := by
    exact (component_open hc hp sm p).continuous_indicator (continuous_const (y:=1))
  simpa only [c,←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using
    count_constant hc hp sm h g c cc

/-- A component meets the real reference fibre at just one character. -/
def Single (p : graph n Y) : Prop :=
  ∀ q, proj q = proj p → q ∈ connectedComponent p → q = p

theorem Complete.injective {a : ℝ} (ha : 0 < a) (hy : y.val = a) (h : Complete y v) :
    Function.Injective v := by
  have sm : ‖Complex.exp (-y.val)‖ < 1 := by rw [hy];exact norm_exp_small ha
  obtain ⟨A,hi,hl⟩ := anchor n ha
  have hl' (i) : PhysicalLine n y.val (A i) := by rw [hy];exact hl i
  choose l eq using fun i => h.cover (atChar y.property (hl' i)) rfl sm
  have hinj : Function.Injective l := by
    intro i j e
    have b := congrArg (fun p : graph n Y => recover n p.val.2)
      ((eq i).symm.trans ((congrArg v e).trans (eq j)))
    exact hi ((encoded (hl' i)).symm.trans (b.trans (encoded (hl' j))))
  have hb := (Fintype.bijective_iff_injective_and_card l).mpr
    ⟨hinj,by rw [Fintype.card_fin]⟩
  intro i j he
  obtain ⟨s,rfl⟩ := hb.2 i
  obtain ⟨t,rfl⟩ := hb.2 j
  have b := congrArg (fun p : graph n Y => recover n p.val.2)
    ((eq s).symm.trans (he.trans (eq t)))
  exact congrArg l (hi ((encoded (hl' s)).symm.trans (b.trans (encoded (hl' t)))))

theorem Single.one {p : graph n Y} (h : Single p) {a : ℝ}
    (ha : 0 < a) (he : (proj p).val = a) (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) (g : Complete y v) :
    ∃! i, v i ∈ connectedComponent p := by
  obtain ⟨w,hw⟩ := complete_exists n (proj p) (sm _ (proj p).property)
  have count := visits hc hp sm g hw p
  obtain ⟨i,hi⟩ := hw.cover p rfl (sm _ (proj p).property)
  have u : ∃! j, w j ∈ connectedComponent p := by
    refine ⟨i,by change w i ∈ connectedComponent p; rw [hi];exact mem_connectedComponent,?_⟩
    exact fun j hj => hw.injective ha he ((h _ (hw.1 j) hj).trans hi.symm)
  simpa only [Finset.card_eq_one_iff_existsUnique,Finset.mem_filter,Finset.mem_univ,true_and]
    using count.trans (show (Finset.univ.filter fun j => w j ∈ connectedComponent p).card = 1 by
      simpa only [Finset.card_eq_one_iff_existsUnique,Finset.mem_filter,Finset.mem_univ,true_and]
        using u)

/-- A component with a single anchor character contains one simple
    value in every fibre, for a suitable combination at that fibre. -/
theorem Single.simple {p : graph n Y} (h : Single p) {a : ℝ}
    (ha : 0 < a) (he : (proj p).val = a) (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖Complex.exp (-z)‖ < 1) (y : Y) :
    ∃ q : graph n Y, proj q = y ∧ q ∈ connectedComponent p ∧
      (∀ r, proj r = y → r ∈ connectedComponent p → r = q) ∧
      ∃ t : ℂ, (pencil n y.val t).charpoly.rootMultiplicity (weight t q) = 1 ∧
        ∀ r, proj r = y → weight t r = weight t q → r = q := by
  obtain ⟨v,hv⟩ := complete_exists n y (sm _ y.property)
  obtain ⟨i,hi,only⟩ := h.one ha he hc hp sm hv
  refine ⟨v i,hv.1 i,hi,?_,?_⟩
  · intro r hr cr
    obtain ⟨j,rfl⟩ := hv.cover r hr (sm _ y.property)
    exact congrArg v (only j cr)
  · let S (k : Fin (2*n+1)) := Finset.univ.image fun j => (v j).val.2 k
    obtain ⟨t,sep⟩ := Bethe.exists_separating_linear_combination S (v i).val.2
    have match_iff (j) : weight t (v j) = weight t (v i) ↔ j = i := by
      refine ⟨fun e => ?_,fun e => e ▸ rfl⟩
      have heq := sep (v j).val.2 (fun k => Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩) e
      have same : v j = v i := Subtype.ext (Prod.ext ((hv.1 j).trans (hv.1 i).symm) heq)
      exact only j (by change v j ∈ connectedComponent p;rw [same];exact hi)
    refine ⟨t,?_,?_⟩
    swap
    ·
      intro r hr er
      obtain ⟨j,rfl⟩ := hv.cover r hr (sm _ y.property)
      exact congrArg v ((match_iff j).mp er)
    rw [←Polynomial.count_roots,hv.2,roots_tuple]
    rw [Multiset.count_map]
    change (Finset.univ.filter (fun j => weight t (v i) = weight t (v j))).card = 1
    refine Finset.card_eq_one.mpr ⟨i,?_⟩
    ext j
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    rw [eq_comm,match_iff]

end XXZ.Arithmetic.Axis
end
