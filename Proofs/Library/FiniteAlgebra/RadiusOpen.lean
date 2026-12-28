import XXZ.PhaseThreeRadiusLift
import Mathlib.Topology.Algebra.Polynomial

/-! Step 28 real §6. Use the finite-fiber argument of the old
FusionPhysicalSeedTransport.hits. The openness proof uses the existing
BetheJointStability result, with no restrictions on multiplicities. -/
noncomputable section
open Matrix Complex Polynomial Filter Set Metric
open scoped Matrix.Norms.Operator Topology Classical
namespace XXZ.Arithmetic.Exterior
open Step33 Step61.Fixed.Comparison
variable {n : ℕ} {Y : Set ℂ}

theorem continuous_samples (n : ℕ) (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1)
    (i : Fin (2*n+1)) : Continuous (fun x : Y => samples n x.val i) := by
  have he : Continuous (fun x : Y => exp (-x.val)) := by fun_prop
  have c (p : ℤ[X]) : Continuous (fun x : Y => numericC (exp (-x.val)) p) :=
    (p.continuous_eval₂ (Int.castRingHom ℂ)).comp he
  have cn (k : ℕ) : Continuous (fun x : Y => normalizedBaxter n (exp (-x.val)) k) := by
    apply continuous_matrix
    intro s t
    exact ((c (denominator n k)).inv₀ (fun x =>
      denominator_ne_complex _ _ (exp_ne_zero _) (sm _ x.property))).mul (c (cleared n k s t))
  have eq : (fun x : Y => samples n x.val i) =
      fun x : Y => ∑ j : Fin (2*n+1), (i.val:ℂ)^j.val •
        normalizedBaxter n (exp (-x.val)) (min j.val (2*n-j.val)) :=
    funext fun x => value_sum n (sm _ x.property) _
  rw [eq]
  exact continuous_finsetSum _ fun j _ => (cn (min j.val (2*n-j.val))).const_smul ((i.val:ℂ)^j.val)

theorem graph_closed (n : ℕ) (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) : IsClosed (graph n Y) := by
  apply IsSeqClosed.isClosed
  intro b p hb ht
  refine (spectrum_iff (sm _ p.1.property) p.2).mpr fun t => ?_
  have hc : Continuous (fun x : Y × Coords n => ∑ i : Fin (2*n+1), t^i.val • samples n x.1.val i) :=
    continuous_finsetSum _ fun i _ => ((continuous_samples n sm i).comp
      (show Continuous (Prod.fst : Y × Coords n → Y) from continuous_fst)).const_smul (t^i.val)
  have hs : Continuous (fun x : Y × Coords n => ∑ i : Fin (2*n+1), t^i.val * x.2 i) := by
    fun_prop
  exact Bethe.transfer_spectrum_of_tendsto (hc.continuousAt.tendsto.comp ht)
    (hs.continuousAt.tendsto.comp ht) (.of_forall fun j =>
    (spectrum_iff (sm _ (b j).1.property) (b j).2).mp (hb j) t)

theorem graph_compact (n : ℕ) (hc : IsCompact Y)
    (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) : IsCompact (graph n Y) := by
  let : CompactSpace Y := isCompact_iff_compactSpace.mp hc
  have bnd (i : Fin (2*n+1)) : ∃ R : ℝ, ∀ y : Y, ‖samples n y.val i‖ * ‖(1 : Sq n ℂ)‖ ≤ R := by
    obtain ⟨R,hR⟩ := isCompact_univ.bddAbove_image
      (((continuous_samples n sm i).norm.mul (continuous_const (y := ‖(1 : Sq n ℂ)‖))).continuousOn)
    exact ⟨R,fun y => hR ⟨y,mem_univ _,rfl⟩⟩
  choose R hR using bnd
  apply (isCompact_univ.prod (isCompact_univ_pi (fun i =>
    isCompact_closedBall (0:ℂ) (R i)))).of_isClosed_subset (graph_closed n sm)
  rintro ⟨y,c⟩ h
  obtain ⟨v,hv,he⟩ := (sample_iff (sm _ y.property) c).mp h
  refine ⟨mem_univ _,fun i _ => mem_closedBall_zero_iff.mpr ?_⟩
  have hi : c i ∈ spectrum ℂ (samples n y.val i) :=
    (WallExchange.spectrum_mulVec_iff _ _).mpr ⟨v,hv,he i⟩
  exact (spectrum.norm_le_norm_mul_of_mem hi).trans (hR i y)

def proj (x : graph n Y) : Y := x.val.1

theorem finite_fiber (y : Y) : ((proj (n := n)) ⁻¹' {y}).Finite := by
  let S := ((baxter n y.val).charpoly.roots.toFinset : Set ℂ[X])
  have fs : S.Finite := Finset.finite_toSet _
  apply ((fs.image (fun P => (y,encode n P))).preimage Subtype.val_injective.injOn).subset
  rintro x hx
  obtain ⟨P,hP,rfl⟩ := atChar_of_point x y hx
  exact ⟨P,Multiset.mem_toFinset.mpr (member hP),rfl⟩

theorem projection_open (n : ℕ) (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) :
    IsOpenMap (proj (n := n) (Y := Y)) := by
  let : Nonempty (Word n) := Fintype.card_pos_iff.mp (by
    rw [show Fintype.card (Word n) = (2*n).choose n from sector_card _ _]
    exact Nat.choose_pos (by omega))
  intro U hu
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨x,hx,rfl⟩
  by_contra bad
  have cl : proj x ∈ closure (proj '' U)ᶜ := by
    rw [closure_compl,mem_compl_iff,mem_interior_iff_mem_nhds]
    exact bad
  obtain ⟨c,hc,ht⟩ := mem_closure_iff_seq_limit.mp cl
  obtain ⟨v,hv,he⟩ := (sample_iff (sm _ x.val.1.property) x.val.2).mp x.property
  obtain ⟨φ,b,w,hφ,hw,ht'⟩ := Bethe.subsequence_joint_spectrum_tendsto
    (fun j => samples n (c j).val) (samples n (proj x).val)
    (fun m i j => commutes (value_mem n (sm _ (c m).property) _) (value_mem n (sm _ (c m).property) _))
    (fun i => (continuous_samples n sm i).continuousAt.tendsto.comp ht) x.val.2 v hv he
  let f (j : ℕ) : graph n Y :=
    ⟨(c (φ j),b j),(sample_iff (sm _ (c (φ j)).property) (b j)).mpr ⟨w j,hw j⟩⟩
  have lim : Tendsto f atTop (𝓝 x) := tendsto_subtype_rng.mpr
    ((ht.comp hφ.tendsto_atTop).prodMk_nhds (tendsto_pi_nhds.mpr ht'))
  obtain ⟨j,hj⟩ := (lim.eventually (hu.eventually_mem hx)).exists
  exact hc (φ j) ⟨f j,hj,rfl⟩

/-- Specialization of the old FusionPhysicalSeedTransport.hits. -/
theorem hit (hc : IsCompact Y) (hp : IsPreconnected Y)
    (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1) (x : graph n Y) (b : Y) :
    ∃ Q : ℂ[X], ∃ q : PhysicalLine n b.val Q,
      atChar b.property q ∈ connectedComponent x := by
  let : CompactSpace (graph n Y) := isCompact_iff_compactSpace.mp (graph_compact n hc sm)
  let : PreconnectedSpace Y := isPreconnected_iff_preconnectedSpace.mp hp
  have cp : Continuous (proj (n := n) (Y := Y)) := continuous_fst.comp continuous_subtype_val
  suffices ∃ a ∈ connectedComponent x, proj a = b by
    obtain ⟨a,ha,eq⟩ := this
    obtain ⟨Q,q,hq⟩ := atChar_of_point a b eq
    exact ⟨Q,q,hq.symm ▸ ha⟩
  by_contra! missing
  let F := (proj (n := n)) ⁻¹' {b}
  let : Finite F := (finite_fiber b).to_subtype
  have exclude (v : F) : ∃ s : Set (graph n Y), IsClopen s ∧ x ∈ s ∧ v.val ∉ s := by
    have notall : v.val ∉ connectedComponent x := fun h => missing _ h v.property
    rw [connectedComponent_eq_iInter_isClopen,mem_iInter,not_forall] at notall
    obtain ⟨s,hs⟩ := notall
    exact ⟨s.val,s.property.1,s.property.2,hs⟩
  choose U hU hx miss using exclude
  let V : Set (graph n Y) := ⋂ v : F, U v
  have c : IsClopen V := isClopen_iInter_of_finite hU
  have xv : x ∈ V := mem_iInter.mpr hx
  have image : IsClopen (proj '' V) := ⟨(c.1.isCompact.image cp).isClosed,projection_open n sm _ c.2⟩
  have all := image.eq_univ ⟨proj x,x,xv,rfl⟩
  obtain ⟨a,ha,eq⟩ : b ∈ proj '' V := all ▸ mem_univ b
  exact miss ⟨a,eq⟩ ((mem_iInter.mp ha) ⟨a,eq⟩)

/-- Consequence of separating the anchor points by connected components.
There is no hypothesis on the multiplicities at the target. -/
theorem distinct_of_components {a : ℝ} {b : ℂ}
    (hc : IsCompact Y) (hp : IsPreconnected Y) (sm : ∀ z ∈ Y, ‖exp (-z)‖ < 1)
    (hy : b ∈ Y) (haY : (a:ℂ) ∈ Y)
    (hs : ∀ (A B : ℂ[X]) (p : PhysicalLine n a A) (q : PhysicalLine n a B),
      connectedComponent (atChar haY p) = connectedComponent (atChar haY q) → A = B) :
    ∃ Q : Word n → ℂ[X], Function.Injective Q ∧ ∀ i, PhysicalLine n b (Q i) := by
  have pa := sm _ haY
  rw [norm_exp,neg_re,ofReal_re,Real.exp_lt_one_iff,neg_lt_zero] at pa
  obtain ⟨A,hi,hl⟩ := anchor n pa
  choose Q hQ hm using fun i =>
    hit hc hp sm (atChar haY (hl i)) ⟨b,hy⟩
  refine ⟨Q,?_,hQ⟩
  intro i j e
  have he : atChar hy (hQ i) = atChar hy (hQ j) :=
    Subtype.ext (Prod.ext rfl (congrArg (encode n) e))
  have hh := hm i
  rw [he] at hh
  exact hi (hs _ _ (hl i) (hl j)
    ((connectedComponent_eq hh).trans (connectedComponent_eq (hm j)).symm))

variable {R : Test}

theorem Legacy.distinct (h : Legacy R) (hn : 0 < n) {b : ℂ}
    (hb : ‖exp (-b)‖ ≤ 1/4294967296) :
    ∃ Q : Word n → ℂ[X], Function.Injective Q ∧ ∀ i, PhysicalLine n b (Q i) := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp (h.separated hn)
  obtain ⟨Y,hc,hp,sm,hy,a,ha,haY,cmp⟩ := h.transport_eleven hn hb t
  have hs := ht a ha.le
  exact distinct_of_components hc hp sm hy haY fun A B p q same =>
    hs A B p q (cmp A B p q same)

/-- The part of StepTenMoving.Numbered used here. For each contour, take
its winding number and use SmoothContour.local_number. -/
def Numbered (n : ℕ) (Δ : ℂ) : Prop :=
  ∃ (b : ℂ) (Y : Set ℂ) (a : ℝ) (ha : (a:ℂ) ∈ Y),
    cosh b = Δ ∧ b ∈ Y ∧ IsCompact Y ∧ IsPreconnected Y ∧
    (∀ z ∈ Y, ‖exp (-z)‖ < 1) ∧
    ∃ (I : Type) (label : I → graph n Y → ℂ), (∀ i, IsLocallyConstant (label i)) ∧
      ∀ (A B : ℂ[X]) (p : PhysicalLine n a A) (q : PhysicalLine n a B), A ≠ B →
        ∃ i, label i (atChar ha p) ≠ label i (atChar ha q)

theorem Numbered.distinct {Δ : ℂ} (h : Numbered n Δ) :
    ∃ b : ℂ, cosh b = Δ ∧ ‖exp (-b)‖ < 1 ∧
      ∃ Q : Word n → ℂ[X], Function.Injective Q ∧ ∀ i, PhysicalLine n b (Q i) := by
  obtain ⟨b,Y,a,ha,rfl,hb,hc,hp,sm,I,label,loc,sep⟩ := h
  refine ⟨b,rfl,sm b hb,distinct_of_components hc hp sm hb ha ?_⟩
  intro A B p q same
  by_contra ne
  obtain ⟨i,hd⟩ := sep A B p q ne
  apply hd
  apply (loc i).apply_eq_of_isPreconnected isPreconnected_connectedComponent mem_connectedComponent
  rw [same]
  exact mem_connectedComponent

end XXZ.Arithmetic.Exterior
