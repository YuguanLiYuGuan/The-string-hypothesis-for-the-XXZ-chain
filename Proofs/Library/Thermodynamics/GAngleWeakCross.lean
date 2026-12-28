import XXZ.PhaseFourGAngleWeakDistinct

/-! Step 70, step70_assignment.md §5. Remove every centre that
is within 2/n² of a centre of a different row in a fixed enlarged
window. Each row loses o(n) centres. Every subsystem left after
these deletions gives distinct polynomial roots. -/
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase Volume

variable {α a l M : ℝ} {j k N : ℕ} {Z Y : ℕ → Finset ℝ} {R : ℕ → DetRow}

def conflicts (N k : ℕ) (Z : ℕ → Finset ℝ) (j : ℕ) :=
  ((Finset.range k).erase j).biUnion (fun u => Booking.hits (Z j) (Z u) id id N)

def kept (N k : ℕ) (Z : ℕ → Finset ℝ) (j : ℕ) := Z j \ conflicts N k Z j

theorem kept_subset (N k : ℕ) (Z : ℕ → Finset ℝ) (j : ℕ) : kept N k Z j ⊆ Z j :=
  Finset.sdiff_subset

theorem conflicts_subset (N k : ℕ) (Z : ℕ → Finset ℝ) (j : ℕ) : conflicts N k Z j ⊆ Z j := by
  intro x hx
  obtain ⟨u,_,hu⟩ := Finset.mem_biUnion.mp hx
  exact (Finset.mem_filter.mp hu).1

def Within (N : ℕ) (U : Finset ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, |x-y| ≤ 2/(N:ℝ)^2 → x = y

theorem kept_separated (h : ∀ j < k, Within N (Z j)) (hy : ∀ j < k, Y j ⊆ kept N k Z j)
    (i u : StringIndex k Y) (hne : i ≠ u) : 2/(N:ℝ)^2 < |i.2.val-u.2.val| := by
  by_contra! hc
  have hi := Finset.mem_sdiff.mp (hy _ i.1.isLt i.2.property)
  have hu := Finset.mem_sdiff.mp (hy _ u.1.isLt u.2.property)
  by_cases he : u.1 = i.1
  · apply hne
    rcases i with ⟨j,x⟩
    rcases u with ⟨v,y⟩
    change v = j at he
    subst v
    exact congrArg (Sigma.mk j) (Subtype.ext (h _ j.isLt _ hi.1 _ hu.1 hc))
  exact hi.2 (Finset.mem_biUnion.mpr ⟨u.1,Finset.mem_erase.mpr
    ⟨fun hu' => he (Fin.ext hu'),Finset.mem_range.mpr u.1.isLt⟩,
    Finset.mem_filter.mpr ⟨hi.1,_,hu.1,hc⟩⟩)

theorem error_power (r : ℕ) : ∀ᶠ n : ℕ in atTop, assignmentError n < 1/(n:ℝ)^r := by
  filter_upwards [(assignmentError_limit r).eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with n hn hp
  rwa [lt_div_iff₀ (by positivity : 0 < (n:ℝ)^r),mul_comm]

namespace WindowRows

variable {β : ℕ → ℝ} {E : ∀ n, Finset (Word n)}
  {d : ∀ n, Step65.Physical.Data n (β n)}
  {hα : α ∈ Ioo (0:ℝ) 1} {hi : Irrational α} {S : CentreSets}
  {n : ℕ → ℕ} {w : ∀ i, Word (n i)}
  (h : WindowRows d hα hi l M E S)
  (hn : Tendsto n atTop atTop) (hw : ∀ᶠ i in atTop, w i ∉ E (n i))

def rowSets (S : CentreSets) {N : ℕ} (v : Word N) (j : ℕ) := S j N v

include h hn hw

theorem conflicts_limit (k j : ℕ) :
    Tendsto (fun i => ((conflicts (n i) k (rowSets S (w i)) j).card:ℝ)/n i) atTop (𝓝 0) := by
  exact Booking.finite_hits_limit
    (U:=fun u i => Booking.hits (S j (n i) (w i)) (S u (n i) (w i)) id id (n i))
    ((Finset.range k).erase j) (fun _ hu => h.hits hn hw (Finset.mem_erase.mp hu).1.symm)

theorem kept_limit (k j : ℕ) :
    Tendsto (fun i => ((kept (n i) k (rowSets S (w i)) j).card:ℝ)/n i)
      atTop (𝓝 (targetRow α l M j)) := by
  have ht := (h.count hn hw j).sub (h.conflicts_limit hn hw k j)
  rw [sub_zero] at ht
  refine ht.congr fun i => ?_
  rw [kept,Finset.card_sdiff_of_subset (conflicts_subset _ _ _ _),
    Nat.cast_sub (Finset.card_le_card (conflicts_subset _ _ _ _)),sub_div]
  rfl

theorem within (j : ℕ) : ∀ᶠ i in atTop, Within (n i) (S j (n i) (w i)) := by
  obtain ⟨C,hC,hs⟩ := h.spacing hn hw j
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hn
  filter_upwards [hs,ht.eventually (eventually_gt_atTop (4*C))] with i h₁ h₂ x hx y hy hxy
  exact Booking.unique_target h₁ hC.le h₂ hx hy (a:=y) hxy (by simp; positivity)

theorem separated (k : ℕ) (hβ : Tendsto β atTop (𝓝 α)) :
    ∀ᶠ i in atTop, ∀ Y : ℕ → Finset ℝ, (∀ j < k, Y j ⊆ kept (n i) k (rowSets S (w i)) j) →
      Separated (n i) (ordinaryRow α) k Y (β (n i)) l := by
  have h₀ : Tendsto (fun n : ℕ => assignmentError n) atTop (𝓝 0) := by
    simpa only [pow_zero,one_mul] using assignmentError_limit 0
  have h₁ : ∀ᶠ i in atTop, ∀ j ∈ Finset.range k, Within (n i) (S j (n i) (w i)) :=
    (eventually_all_finset _).mpr fun j _ => h.within hn hw j
  have h₂ : ∀ᶠ i in atTop, ∀ j ∈ Finset.range k, ∀ x ∈ S j (n i) (w i), x ∈ Icc l M :=
    (eventually_all_finset _).mpr fun j _ => h.mem hn hw j
  filter_upwards [h₁,h₂,hn.eventually (h₀.eventually_lt_const (half_pos h.lower)),
    hn.eventually (h₀.eventually_lt_const pi_pos),hn.eventually (error_power 2),
    hn.eventually (error_power 4),hn.eventually (angular_separation hi hβ k (ordinaryRow α))]
    with i h₁ h₂ hl hp hs hf ha Y hy
  refine ⟨?_,hl,hp,hs,hf,ha,kept_separated (fun j hj => h₁ j (Finset.mem_range.mpr hj)) hy⟩
  intro t
  exact (h₂ _ (Finset.mem_range.mpr t.1.isLt) _
    (kept_subset _ _ _ _ (hy _ t.1.isLt t.2.property))).1

theorem lifts (k : ℕ) :
    ∀ᶠ i in atTop, ∀ Y : ℕ → Finset ℝ, (∀ j < k, Y j ⊆ kept (n i) k (rowSets S (w i)) j) →
      ∃ z, Lifted (n i) (ordinaryRow α) k Y (β (n i)) (Q (n i) ((d (n i)).w (w i))) z := by
  have h₁ := (eventually_all_finset (Finset.range k)).mpr (fun j _ => h.inside j)
  filter_upwards [hn.eventually h₁,hw] with i h₁ h₂ Y hy
  exact accepted_members hα hi (d (n i)) (w i) (l:=l) (M:=M) fun j hj x hx =>
    (h₁ j (Finset.mem_range.mpr hj) _ h₂ x (kept_subset _ _ _ _ (hy _ hj hx))).2

theorem kept_total (k : ℕ) :
    Tendsto (fun i => (Fintype.card
      (Member (ordinaryRow α) k (kept (n i) k (rowSets S (w i)))):ℝ)/n i)
      atTop (𝓝 (∑ j ∈ Finset.range k, (ordinaryRow α j).len*targetRow α l M j)) := by
  have ht := tendsto_finsetSum (Finset.range k) (fun j _ =>
    (h.kept_limit hn hw k j).const_mul ((ordinaryRow α j).len:ℝ))
  refine ht.congr fun i => ?_
  rw [member_total,Nat.cast_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul,mul_div_assoc]

end WindowRows
end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5. Shrink an auxiliary window,
taking entire strings. A root that was assigned in the auxiliary
window can only re-enter the complement by removal of its whole
string. Multiset subtraction also detects repeated roots. -/
noncomputable section
open Set Filter Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Harmonic Fusion
attribute [local instance] XXZ.Step70.Harmonic.period

variable {a l : ℝ} {k m n : ℕ} {Z Y : ℕ → Finset ℝ} {R : ℕ → DetRow}
  {P : ℂ[X]} {z : Member R m Z → ℂ}

def listed {I : Type} [Fintype I] (z : I → ℂ) := Finset.univ.val.map (Phase.X ∘ z)

def residual {I : Type} [Fintype I] (P : ℂ[X]) (z : I → ℂ) := P.roots - listed z

def abscissa (y : ℂ) := |(pointOf y).1|

theorem abscissa_X {w : ℂ} (hw : 0 < w.re) : abscissa (Phase.X w) = w.re := by
  let y := Phase.X w
  have hc : cylinder w.re w.im = cylinder (pointOf y).1 (pointOf y).2 := by
    rw [point_spec,cylinder_coe,Complex.re_add_im]
    rfl
  rw [cylinder_iff,Prod.mk.injEq,Prod.mk.injEq] at hc
  change |(pointOf y).1| = w.re
  rcases hc with he|he
  · rw [← he.1,abs_of_pos hw]
  rw [←abs_neg,←he.1,abs_of_pos hw]

theorem Lifted.listed_le (h : Lifted n R m Z a P z) (hs : Separated n R m Z a l)
    (hp : P ≠ 0) : listed z ≤ P.roots := by
  refine (Multiset.le_iff_subset (Multiset.Nodup.map (h.injective hs)
    Finset.univ.nodup)).mpr ?_
  intro y hy
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hy
  exact (mem_roots hp).mpr (h i).1

theorem Lifted.residual_count (h : Lifted n R m Z a P z) (hs : Separated n R m Z a l)
    (hp : P.Monic) (hd : P.natDegree = n) :
    n = Fintype.card (Member R m Z) + (residual P z).card := by
  have he : P.roots = listed z + residual P z := by
    rw [add_comm]
    exact (Multiset.sub_add_cancel (h.listed_le hs hp.ne_zero)).symm
  rw [←hd,(IsAlgClosed.splits P).natDegree_eq_card_roots,he,Multiset.card_add]
  simp [listed]

def includeString (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j)
    (i : StringIndex k Y) : StringIndex m Z :=
  ⟨⟨i.1,i.1.isLt.trans_le hk⟩,⟨i.2.val,hy _ i.1.isLt i.2.property⟩⟩

def includeMember (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j)
    (i : Member R k Y) : Member R m Z := ⟨includeString hk hy i.1,i.2⟩

theorem includeString_injective (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j) :
    Function.Injective (includeString hk hy) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  have hrow : i = j := Fin.ext (congrArg (fun t : StringIndex m Z => t.1.val) he)
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext (congrArg (fun t : StringIndex m Z => t.2.val) he))

theorem Separated.restrict (hs : Separated n R m Z a l)
    (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j) :
    Separated n R k Y a l :=
  ⟨fun i => hs.lower (includeString hk hy i),hs.small,hs.period,hs.square,hs.fourth,
    fun j hj => hs.angular j (hj.trans_le hk),fun i j hne =>
      hs.real (includeString hk hy i) (includeString hk hy j)
        (fun he => hne (includeString_injective hk hy he))⟩

theorem Lifted.restrict (h : Lifted n R m Z a P z)
    (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j) :
    Lifted n R k Y a P (z ∘ includeMember hk hy) :=
  fun i => h (includeMember hk hy i)

theorem residual_old {I J : Type} [Fintype I] [Fintype J]
    {u : I → ℂ} {v : J → ℂ} {y : ℂ} (hn : (listed u).Nodup)
    (hy : y ∈ residual P v) (hy' : y ∉ residual P u) :
    y ∈ listed u ∧ y ∉ listed v := by
  have hu := Multiset.nodup_iff_count_le_one.mp hn y
  rw [residual,←Multiset.count_pos,Multiset.count_sub] at hy hy'
  rw [←Multiset.count_pos,←Multiset.count_pos]
  omega

def Isolated (n : ℕ) (R : ℕ → DetRow) (k : ℕ) (Y : ℕ → Finset ℝ)
    (P : ℂ[X]) (v : Member R k Y → ℂ) :=
  ∀ i : StringIndex k Y, ∀ y ∈ residual P v, 1/(n:ℝ)^2 < |i.2.val-abscissa y|

theorem Lifted.isolated (h : Lifted n R m Z a P z) (hs : Separated n R m Z a l)
    (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j)
    (hu : ∀ i : StringIndex k Y, ∀ y ∈ residual P z, 1/(n:ℝ)^2 < |i.2.val-abscissa y|) :
    Isolated n R k Y P (z ∘ includeMember hk hy) := by
  intro i y hy'
  by_cases he : y ∈ residual P z
  · exact hu i y he
  have hn : (listed z).Nodup := Multiset.Nodup.map (h.injective hs) Finset.univ.nodup
  obtain ⟨h₁,h₂⟩ := residual_old hn hy' he
  obtain ⟨⟨j,t⟩,_,rfl⟩ := Multiset.mem_map.mp h₁
  have hne : includeString hk hy i ≠ j := by
    intro he
    subst j
    exact h₂ (Multiset.mem_map.mpr ⟨⟨i,t⟩,Finset.mem_univ _,rfl⟩)
  change 1/(n:ℝ)^2 < |i.2.val-abscissa (Phase.X (z ⟨j,t⟩))|
  rw [abscissa_X (h.pos hs _)]
  have hm : 2/(n:ℝ)^2 < |i.2.val-j.2.val| := hs.real _ _ hne
  have hr : |(z ⟨j,t⟩).re - j.2.val| < 1/(n:ℝ)^2 :=
    (h.re ⟨j,t⟩).trans_lt hs.square
  rw [show 2/(n:ℝ)^2 = 2*(1/(n:ℝ)^2) by ring] at hm
  linarith [abs_sub_le i.2.val (z ⟨j,t⟩).re j.2.val]

theorem Isolated.restrict {v : Member R m Z → ℂ}
    (h : Isolated n R m Z P v) (hz : Lifted n R m Z a P v)
    (hs : Separated n R m Z a l)
    (hk : k ≤ m) (hy : ∀ j < k, Y j ⊆ Z j) :
    Isolated n R k Y P (v ∘ includeMember hk hy) :=
  hz.isolated hs hk hy (fun i => h (includeString hk hy i))

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5 and step70_det.md §3.
Delete the target centres within c/n of a root omitted by the
auxiliary window. The constant c depends on the target spacing
alone. Each omitted root removes at most one centre per target
row, including repeated polynomial roots. -/
noncomputable section
open Real Set Filter Metric Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Assignment Harmonic

variable {a l C : ℝ} {m k n : ℕ} {X Y Z : ℕ → Finset ℝ}
  {R : ℕ → DetRow} {P : ℂ[X]} {v : Member R m Z → ℂ}
  {T : Finset ℝ} {J : Multiset ℂ}

def danger (C : ℝ) (n : ℕ) (J : Multiset ℂ) (T : Finset ℝ) :=
  J.toFinset.biUnion (fun y => T.filter (fun x => |x-abscissa y| ≤ 1/(4*C)/n))

theorem danger_card (hC : 0 < C) (hn : 0 < n)
    (hT : Spaced T (fun _ => ()) id (n*C)) :
    (danger C n J T).card ≤ J.card := by
  let D := fun y => T.filter (fun x => |x-abscissa y| ≤ 1/(4*C)/n)
  have h (y : ℂ) : (D y).card ≤ 1 := by
    have hs := hT.subset (Finset.filter_subset (fun x => |x-abscissa y| ≤ 1/(4*C)/n) _)
    have ht := hs.count (by positivity) (a:=abscissa y) (r:=1/(4*C)/n) (by positivity)
      (fun x hx => (Finset.mem_filter.mp hx).2)
    have he : 2*(n*C)*(1/(4*C)/n)+1 = (3:ℝ)/2 := by field_simp;ring
    simp only [he,Fintype.card_unit,Nat.cast_one,one_mul] at ht
    have h₂ : ((D y).card:ℝ) < 2 := ht.trans_lt (by norm_num)
    have h₃ : (D y).card < 2 := by exact_mod_cast h₂
    omega
  calc
    _ ≤ ∑ y ∈ J.toFinset, (D y).card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ J.toFinset, 1 := Finset.sum_le_sum fun y _ => h y
    _ = J.toFinset.card := by simp
    _ ≤ J.card := Multiset.toFinset_card_le _

theorem not_danger {x : ℝ} (hx : x ∈ T) (h : x ∉ danger C n J T) :
    ∀ y ∈ J, 1/(4*C)/n < |x-abscissa y| := by
  intro y hy
  by_contra! he
  exact h (Finset.mem_biUnion.mpr ⟨y,Multiset.mem_toFinset.mpr hy,Finset.mem_filter.mpr ⟨hx,he⟩⟩)

theorem danger_scale (hC : 0 < C) (hn : 4*C < n) : 1/(n:ℝ)^2 < 1/(4*C)/n := by
  have hp : 0 < (n:ℝ) := by linarith
  rw [sq,←div_div]
  exact div_lt_div_of_pos_right (one_div_lt_one_div_of_lt (by positivity) hn) hp

def shielded (C : ℝ) (n : ℕ) (J : Multiset ℂ) (X Z : ℕ → Finset ℝ) (j : ℕ) :=
  (X j ∩ Z j) \ danger C n J (X j)

theorem shielded_target (C : ℝ) (n : ℕ) (J : Multiset ℂ) (X Z : ℕ → Finset ℝ) (j : ℕ) :
    shielded C n J X Z j ⊆ X j :=
  Finset.sdiff_subset.trans Finset.inter_subset_left

theorem shielded_large (C : ℝ) (n : ℕ) (J : Multiset ℂ) (X Z : ℕ → Finset ℝ) (j : ℕ) :
    shielded C n J X Z j ⊆ Z j :=
  Finset.sdiff_subset.trans Finset.inter_subset_right

theorem shielded_dist {j : ℕ} {x : ℝ} (hx : x ∈ shielded C n J X Z j) :
    ∀ y ∈ J, 1/(4*C)/n < |x-abscissa y| :=
  not_danger (shielded_target _ _ _ _ _ _ hx) (Finset.mem_sdiff.mp hx).2

theorem shielded_isolated (hk : k ≤ m) (hC : 0 < C) (hn : 4*C < n)
    (hz : Lifted n R m Z a P v) (hs : Separated n R m Z a l) :
    let Y := shielded C n (residual P v) X Z
    ∃ u, Lifted n R k Y a P u ∧ Separated n R k Y a l ∧ Isolated n R k Y P u := by
  let Y := shielded C n (residual P v) X Z
  have hy : ∀ j < k, Y j ⊆ Z j := fun j _ => shielded_large _ _ _ _ _ j
  refine ⟨_,hz.restrict hk hy,hs.restrict hk hy,hz.isolated hs hk hy ?_⟩
  intro i y hy'
  exact (danger_scale hC hn).trans (shielded_dist i.2.property y hy')

theorem shielded_loss (hC : 0 < C) (hn : 0 < n) (j : ℕ)
    (hT : Spaced (X j) (fun _ => ()) id (n*C)) (hX : X j ⊆ Y j) :
    (X j).card ≤ (shielded C n J X (kept n m Y) j).card +
      (conflicts n m Y j).card + J.card := by
  have he : X j ⊆ (shielded C n J X (kept n m Y) j ∪ conflicts n m Y j) ∪
      danger C n J (X j) := by
    intro x hx
    by_cases h₁ : x ∈ danger C n J (X j)
    · exact Finset.mem_union_right _ h₁
    refine Finset.mem_union_left _ ?_
    by_cases h₂ : x ∈ conflicts n m Y j
    · exact Finset.mem_union_right _ h₂
    exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_inter.mpr
      ⟨hx,Finset.mem_sdiff.mpr ⟨hX hx,h₂⟩⟩,h₁⟩)
  exact (Finset.card_le_card he).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (Finset.card_union_le _ _) (danger_card hC hn hT)))

end XXZ.Step70.Angles.Potential
end
