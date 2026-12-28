import XXZ.PhaseFourGAngleWeakRows
import XXZ.PhaseFourMinorChain
import XXZ.PhaseFourDetGramMahler
import XXZ.PhaseFourGAngleAssignmentIsolation

/-! Step 70, step70_assignment.md §§1,5 and step70_det.md §4.
A string is indexed by its row and real centre. Its members are
indexed from zero, as in the determinant chain. Translating the
complex lifts by an integer multiple of 2πi puts the actual roots
in the same angular convention as DetRow.member. -/
noncomputable section
open Set Filter MeasureTheory Metric Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase Volume
attribute [local instance] XXZ.Step70.Harmonic.period

abbrev StringIndex (k : ℕ) (Z : ℕ → Finset ℝ) := Σ j : Fin k, ↥(Z j)

def stringSize (R : ℕ → DetRow) {k : ℕ} {Z : ℕ → Finset ℝ} (i : StringIndex k Z) :=
  (R i.1).len

abbrev Member (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ) :=
  Volume.Mark (stringSize R (k:=k) (Z:=Z))

def ideal {R : ℕ → DetRow} {k : ℕ} {Z : ℕ → Finset ℝ}
    (a : ℝ) (i : Member R k Z) : ℂ :=
  (i.1.2.val:ℂ) + ((R i.1.1).member a i.2.val:ℂ)*Complex.I

variable {α a l M : ℝ} {j k n q : ℕ} {Z : ℕ → Finset ℝ} {R : ℕ → DetRow}

theorem size_pos (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α) (i : StringIndex k Z) :
    0 < stringSize (ordinaryRow α) i := by
  change 0 < (state α i.1).rowLength α
  rw [←(atRow_data hα hi i.1).1]
  exact (atRow hα hi i.1).hu

theorem members_sum (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ)
    (f : ℕ → ℕ → ℝ → ℝ) :
    (∑ i : Member R k Z, f i.1.1 i.2.val i.1.2.val) =
      ∑ j ∈ Finset.range k, ∑ h ∈ Finset.range (R j).len, ∑ x ∈ Z j, f j h x := by
  rw [Fintype.sum_sigma,Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (∑ x : ↥(Z j), ∑ h : Fin (R j).len, f j h x) = _
  rw [Finset.sum_comm,←Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (Z j) (f j i)

theorem member_total (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ) :
    Fintype.card (Member R k Z) = ∑ j ∈ Finset.range k, (R j).len*(Z j).card := by
  have h := members_sum R k Z (fun _ _ _ => 1)
  simp only [Finset.sum_const,Finset.card_univ,Finset.card_range,nsmul_eq_mul,mul_one] at h
  exact_mod_cast h

theorem member_period (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (j r : ℕ) (a : ℝ) :
    let t := atRow hα hi j
    memberAngle t a (r+1)+t.m*(2*π) = (ordinaryRow α j).member a r := by
  let t := atRow hα hi j
  have hu : t.u = (ordinaryRow α j).len := (atRow_data hα hi j).1
  have hm : π*t.m = (ordinaryRow α j).phase := (atRow_data hα hi j).2.1
  change memberAngle t a (r+1)+t.m*(2*π) = _
  unfold memberAngle tAngle evalAngle DetRow.member
  rw [←hu,←hm]
  push_cast
  ring

theorem accepted_lift (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (s : Step65.Physical.Data n a) (v : Word n)
    (h : ∀ j < k, ∀ x ∈ Z j, accepted (atRow hα hi j) s v l M x)
    (i : Member (ordinaryRow α) k Z) :
    ∃ z : ℂ, (Q n (s.w v)).eval (Phase.X z) = 0 ∧ dist z (ideal a i) ≤ assignmentError n := by
  let t := atRow hα hi i.1.1
  have hu : t.u = (ordinaryRow α i.1.1).len := (atRow_data hα hi i.1.1).1
  have hl : i.2.val < (ordinaryRow α i.1.1).len := i.2.isLt
  obtain ⟨z,hz,hd⟩ := (h _ i.1.1.isLt _ i.1.2.property).1.2.2
    (i.2.val+1) (Nat.succ_pos _) (show i.2.val+1 ≤ t.u by rw [hu]; exact hl)
  let y := (t.m:ℂ)*(2*π*Complex.I)
  refine ⟨z+y,?_,?_⟩
  · rw [X_cosh,Complex.cosh_periodic.int_mul t.m z,←X_cosh]
    exact hz
  have he : ideal a i = ((i.1.2.val:ℂ) + memberAngle t a (i.2.val+1)*Complex.I)+y := by
    rw [ideal,←member_period hα hi i.1.1 i.2.val a]
    change (i.1.2.val:ℂ)+((memberAngle t a (i.2.val+1)+t.m*(2*π):ℝ):ℂ)*Complex.I = _
    unfold y
    push_cast
    ring
  rw [he,dist_add_right]
  exact hd

theorem ideal_re (a : ℝ) (i : Member R k Z) : (ideal a i).re = i.1.2.val := by
  simp [ideal]

theorem ideal_im (a : ℝ) (i : Member R k Z) :
    (ideal a i).im = (R i.1.1).member a i.2.val := by simp [ideal]

def Lifted (n : ℕ) (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ)
    (a : ℝ) (P : ℂ[X]) (z : Member R k Z → ℂ) :=
  ∀ i, P.eval (Phase.X (z i)) = 0 ∧ dist (z i) (ideal a i) ≤ assignmentError n

theorem accepted_members (hα : α ∈ Ioo (0:ℝ) 1) (hi : Irrational α)
    (s : Step65.Physical.Data n a) (v : Word n)
    (h : ∀ j < k, ∀ x ∈ Z j, accepted (atRow hα hi j) s v l M x) :
    ∃ z, Lifted n (ordinaryRow α) k Z a (Q n (s.w v)) z := by
  choose z hz hd using accepted_lift hα hi s v h
  exact ⟨z,fun i => ⟨hz i,hd i⟩⟩

end XXZ.Step70.Angles.Potential
end

noncomputable section
open Polynomial
open scoped Classical
namespace XXZ.Step70.Angles.Potential
open Step68.Shift Volume

variable {n q : ℕ} {P : ℂ[X]} {v : Fin q → ℂ}

def markedRoots (v : Fin q → ℂ) := Finset.univ.val.map (Step68.Shift.base ∘ v)

theorem marked_count (v : Fin q → ℂ) : (markedRoots v).card = q := by
  simp [markedRoots]

theorem marked_sub (hm : P.Monic) (h : ∀ i, P.eval (Step68.Shift.base (v i)) = 0)
    (hi : Function.Injective (Step68.Shift.base ∘ v)) : markedRoots v ≤ P.roots := by
  refine (Multiset.le_iff_subset (Multiset.Nodup.map hi Finset.univ.nodup)).mpr ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  exact (mem_roots hm.ne_zero).mpr (h i)

theorem marked_product (v : Fin q → ℂ) :
    ((markedRoots v).map fun z => X-C z).prod = block v := by
  rw [markedRoots,Multiset.map_map]
  rfl

theorem unmarked_product (s : Multiset ℂ) :
    (s.map fun z => X-C z).prod = monicProduct (fun i : Fin s.toList.length => s.toList[i.val]) := by
  rw [monicProduct,←Fin.prod_ofFn,List.ofFn_getElem_eq_map s.toList (fun z => X-C z)]
  change _ = (Multiset.map (fun z => X-C z) (↑s.toList : Multiset ℂ)).prod
  rw [Multiset.coe_toList]

theorem split_roots (hm : P.Monic) (hd : P.natDegree = n)
    (h : ∀ i, P.eval (Step68.Shift.base (v i)) = 0)
    (hi : Function.Injective (Step68.Shift.base ∘ v)) :
    ∃ (b : ℕ) (r : Fin b → ℂ), n = q+b ∧ P = monicProduct r * block v ∧
      P.roots = markedRoots v + Finset.univ.val.map r := by
  let s := P.roots - markedRoots v
  have hs : P.roots = s + markedRoots v :=
    (Multiset.sub_add_cancel (marked_sub hm h hi)).symm
  refine ⟨s.toList.length,fun i => s.toList[i.val],?_,?_,?_⟩
  · rw [←hd,(IsAlgClosed.splits P).natDegree_eq_card_roots,hs,Multiset.card_add,marked_count,
      Multiset.length_toList,add_comm]
  · conv_lhs => rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hm,hs,
      Multiset.map_add,Multiset.prod_add,marked_product,unmarked_product]
  -- Number the complement as in FcSitesRoots.number_roots.
  change P.roots = markedRoots v + Finset.univ.val.map s.toList.get
  rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList,hs,add_comm]

end XXZ.Step70.Angles.Potential
end

/-! Step 70, step70_assignment.md §5. Distinct centres are
separated on the real axis. For different members of one string
use irrationality of the limiting angle, uniformly over each
finite set of rows. The lifts therefore give distinct roots of Q. -/
noncomputable section
open Set Filter MeasureTheory Metric Real Polynomial
open scoped Topology Classical
namespace XXZ.Step70.Angles.Potential
open Step33 Step37.FcWronskian Assignment Harmonic Fusion
open Contour Contour.Extension Phase Volume
attribute [local instance] XXZ.Step70.Harmonic.period

variable {α a l M : ℝ} {j k n q : ℕ} {Z : ℕ → Finset ℝ} {R : ℕ → DetRow}
  {P : ℂ[X]} {z : Member R k Z → ℂ}

def AngularSeparation (n : ℕ) (k : ℕ) (R : ℕ → DetRow) (a : ℝ) :=
  ∀ j < k, ∀ i h : Fin (R j).len, i ≠ h →
    10/(n:ℝ)^4 < dist ((R j).member a i.val : CircleAngle) ((R j).member a h.val : CircleAngle)

theorem member_sub (r : DetRow) (a : ℝ) (i j : ℕ) :
    (r.member a i:CircleAngle) - (r.member a j:CircleAngle) = angleShift i j a := by
  rw [← AddCircle.coe_sub,angleShift]
  unfold DetRow.member
  congr 1
  push_cast
  ring

theorem angular_separation (hi : Irrational α) {β : ℕ → ℝ} (hβ : Tendsto β atTop (𝓝 α))
    (k : ℕ) (R : ℕ → DetRow) :
    ∀ᶠ n : ℕ in atTop, AngularSeparation n k R (β n) := by
  suffices h : ∀ᶠ n : ℕ in atTop, ∀ j ∈ Finset.range k, ∀ i h : Fin (R j).len, i ≠ h →
      10/(n:ℝ)^4 < dist ((R j).member (β n) i.val : CircleAngle)
        ((R j).member (β n) h.val : CircleAngle) by
    filter_upwards [h] with n hn j hj using hn j (Finset.mem_range.mpr hj)
  refine (eventually_all_finset _).mpr fun j _ => ?_
  let J := (Finset.range (R j).len).image (fun x : ℕ => (x:ℤ))
  have hJ (i : Fin (R j).len) : (i.val:ℤ) ∈ J :=
    Finset.mem_image.mpr ⟨i.val,Finset.mem_range.mpr i.isLt,rfl⟩
  filter_upwards [external_separation hi hβ J] with n hn i h hne
  have he := hn _ (hJ i) _ (hJ h) (fun e => hne (Fin.ext (Int.ofNat_inj.mp e))) (state α j)
  rw [dist_eq_norm,Pair.extendedAngle_sub] at he
  rw [dist_eq_norm,member_sub]
  exact he

structure Separated (n : ℕ) (R : ℕ → DetRow) (k : ℕ) (Z : ℕ → Finset ℝ)
    (a l : ℝ) : Prop where
  lower : ∀ i : StringIndex k Z, l ≤ i.2.val
  small : assignmentError n < l / 2
  period : assignmentError n < π
  square : assignmentError n < 1/(n:ℝ)^2
  fourth : assignmentError n < 1/(n:ℝ)^4
  angular : AngularSeparation n k R a
  real : ∀ i h : StringIndex k Z, i ≠ h → 2/(n:ℝ)^2 < |i.2.val-h.2.val|

theorem Lifted.re (h : Lifted n R k Z a P z) (i : Member R k Z) :
    |(z i).re-i.1.2.val| ≤ assignmentError n := by
  have ht := (Complex.abs_re_le_norm (z i-ideal a i))
  rw [Complex.sub_re,ideal_re,←dist_eq_norm] at ht
  exact ht.trans (h i).2

theorem Lifted.im (h : Lifted n R k Z a P z) (i : Member R k Z) :
    |(z i).im-(R i.1.1).member a i.2.val| ≤ assignmentError n := by
  have ht := (Complex.abs_im_le_norm (z i-ideal a i))
  rw [Complex.sub_im,ideal_im,←dist_eq_norm] at ht
  exact ht.trans (h i).2

theorem Lifted.pos (h : Lifted n R k Z a P z) (hs : Separated n R k Z a l) (i : Member R k Z) :
    0 < (z i).re := by
  linarith [hs.lower i.1,hs.small,(abs_le.mp (h.re i)).1,(abs_nonneg _).trans (h.re i)]

theorem Lifted.dist_angle (h : Lifted n R k Z a P z) (hs : Separated n R k Z a l)
    (i : Member R k Z) :
    dist ((z i).im:CircleAngle) ((R i.1.1).member a i.2.val:CircleAngle) ≤ assignmentError n := by
  rw [dist_eq_norm,← AddCircle.coe_sub,Discs.norm_small two_pi_pos (by linarith [h.im i,hs.period])]
  exact h.im i

theorem Lifted.same_cylinder (h : Lifted n R k Z a P z) (hs : Separated n R k Z a l)
    {i j : Member R k Z} (he : Phase.X (z i) = Phase.X (z j)) :
    (z i).re = (z j).re ∧ ((z i).im:CircleAngle) = ((z j).im:CircleAngle) := by
  have hc : cylinder (z i).re (z i).im = cylinder (z j).re (z j).im := by
    rw [cylinder_coe,cylinder_coe,Complex.re_add_im,Complex.re_add_im]
    exact he
  rw [cylinder_iff,Prod.mk.injEq,Prod.mk.injEq] at hc
  exact hc.resolve_right (fun hn => by linarith [hn.1,h.pos hs i,h.pos hs j])

theorem Lifted.same_centre (h : Lifted n R k Z a P z) (hs : Separated n R k Z a l)
    {i j : Member R k Z} (he : (z i).re = (z j).re) : i.1 = j.1 := by
  by_contra hne
  have hb := abs_sub_le i.1.2.val (z i).re j.1.2.val
  rw [abs_sub_comm _ (z i).re,he] at hb
  have hi := h.re i
  rw [he] at hi
  have hd := hs.real i.1 j.1 hne
  rw [show 2/(n:ℝ)^2 = 2*(1/(n:ℝ)^2) by ring] at hd
  exact hd.not_ge ((hb.trans (add_le_add hi (h.re j))).trans (by linarith [hs.square]))

theorem Lifted.injective (h : Lifted n R k Z a P z) (hs : Separated n R k Z a l) :
    Function.Injective (Phase.X ∘ z) := by
  intro i j he
  obtain ⟨hr,hi⟩ := h.same_cylinder hs (i:=i) (j:=j) he
  have hc := h.same_centre hs hr
  rcases i with ⟨u,i⟩
  rcases j with ⟨v,j⟩
  change u = v at hc
  subst v
  suffices i = j from congrArg (Sigma.mk u) this
  by_contra hne
  have hu := h.dist_angle hs ⟨u,i⟩
  have hv := h.dist_angle hs ⟨u,j⟩
  rw [hi] at hu
  have hb := dist_triangle_left ((R u.1).member a i.val:CircleAngle)
    ((R u.1).member a j.val:CircleAngle) ((z ⟨u,j⟩).im:CircleAngle)
  have hd := hs.angular u.1 u.1.isLt i j hne
  change dist ((z ⟨u,j⟩).im:CircleAngle) ((R u.1).member a i.val:CircleAngle) ≤ _ at hu
  change dist ((z ⟨u,j⟩).im:CircleAngle) ((R u.1).member a j.val:CircleAngle) ≤ _ at hv
  rw [show 10/(n:ℝ)^4 = 10*(1/(n:ℝ)^4) by ring] at hd
  exact hd.not_ge ((hb.trans (add_le_add hu hv)).trans
    (by linarith [hs.fourth,show 0 < assignmentError n from exp_pos _]))

end XXZ.Step70.Angles.Potential
end
