import XXZ.PhaseFourGAngleLightProjection

/-! Step 70, step70_assignment.md §3. Form the finite family of
planar discs for all desired angular shifts at once. The two sets
of small discs correspond to Q roots and zeros of 1+Ψ. An index
for each root allows multiplicities. -/
noncomputable section
open Metric Set
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

structure Family (p : ℝ) (ι : Type*) where
  shifts : Finset (AddCircle p)
  large : Finset ((ℝ × AddCircle p) × ℝ)
  small : Finset ι
  atom : ι → ℝ × AddCircle p
  extra : Finset ℂ
  pad : ℝ
  eta : ℝ

namespace Family
variable {p : ℝ} {ι : Type*} (F : Family p ι) {K : Set ℂ} {z : ℂ}

abbrev Label (p : ℝ) (ι : Type*) :=
  (AddCircle p × ((ℝ × AddCircle p) × ℝ)) ⊕ ((AddCircle p × ι) ⊕ ℂ)

def indices : Finset (Label p ι) :=
  (F.shifts ×ˢ F.large).disjSum ((F.shifts ×ˢ F.small).disjSum F.extra)

def big : Finset (Label p ι) := (F.shifts ×ˢ F.large).map (Function.Embedding.inl)

def pos : Label p ι → ℂ :=
  Sum.elim (fun d => center d.1 d.2.1) (Sum.elim (fun x => center x.1 (F.atom x.2)) id)

def radius : Label p ι → ℝ :=
  Sum.elim (fun d => 10*d.2.2+F.pad) (fun _ => 2*F.eta)

def pieces : Finset (Set ℂ) := components F.indices F.pos F.radius

def Exceptional (K : Set ℂ) : Prop := ∃ i ∈ labels F.indices F.pos K, i ∈ F.big

structure Valid : Prop where
  period : 0 < p
  positive : 0 < F.eta
  padded : 0 < F.pad
  narrow : F.eta ≤ p/8
  range : ∀ d ∈ F.large, 0 ≤ d.2 ∧ 5*d.2 ≤ p/8

theorem big_card : F.big.card = F.shifts.card * F.large.card := by
  rw [big,Finset.card_map,Finset.card_product]

theorem index_card :
    F.indices.card = F.shifts.card*F.large.card + (F.shifts.card*F.small.card+F.extra.card) := by
  simp only [indices,Finset.card_disjSum,Finset.card_product]

theorem radius_sum :
    (∑ i ∈ F.indices, F.radius i) =
      (F.shifts.card:ℝ)*(10*(∑ d ∈ F.large, d.2)+F.large.card*F.pad) +
      ((F.shifts.card:ℝ)*F.small.card+F.extra.card)*(2*F.eta) := by
  rw [indices,Finset.sum_disjSum,Finset.sum_disjSum,Finset.sum_product]
  simp only [radius,Sum.elim_inl,Sum.elim_inr,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul,Finset.card_product,Nat.cast_mul]
  ring

theorem small_card : (F.indices \ F.big).card = F.shifts.card*F.small.card + F.extra.card := by
  have hs : F.big ⊆ F.indices := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact Finset.inl_mem_disjSum.mpr hj
  rw [Finset.card_sdiff_of_subset hs,index_card,big_card]
  omega

theorem small_radius {i : Label p ι} (hi : i ∈ F.indices) (hb : i ∉ F.big) :
    F.radius i = 2*F.eta := by
  rcases i with i|i
  · exact (hb (Finset.mem_map.mpr ⟨i,Finset.inl_mem_disjSum.mp hi,rfl⟩)).elim
  rfl

theorem ordinary_sum (hp : 0 ≤ F.eta) (h : ¬ F.Exceptional K) :
    (∑ i ∈ labels F.indices F.pos K, F.radius i) ≤
      (F.shifts.card*F.small.card+F.extra.card:ℝ)*(2*F.eta) := by
  have hs : labels F.indices F.pos K ⊆ F.indices \ F.big := by
    intro i hi
    exact Finset.mem_sdiff.mpr ⟨labels_subset hi,fun hh => h ⟨i,hi,hh⟩⟩
  have he := Finset.sum_congr (s₁:=labels F.indices F.pos K) rfl
    (fun i hi => F.small_radius (labels_subset hi) (Finset.mem_sdiff.mp (hs hi)).2)
  rw [he,Finset.sum_const,nsmul_eq_mul]
  have hh := Finset.card_le_card hs
  rw [F.small_card] at hh
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)

variable {F} (hv : F.Valid)
include hv

theorem Valid.radius_nonneg (i : Label p ι) (hi : i ∈ F.indices) : 0 ≤ F.radius i := by
  rcases i with ⟨a,d⟩|i
  · have h := (hv.range d (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hi)).2).1
    exact add_nonneg (mul_nonneg (by norm_num) h) hv.padded.le
  exact mul_nonneg zero_le_two hv.positive.le

theorem Valid.compact (hK : K ∈ F.pieces) : IsCompact K := Discs.compact hv.radius_nonneg hK

theorem Valid.contains_atom {a : AddCircle p} {i : ι} (ha : a ∈ F.shifts) (hi : i ∈ F.small)
    (hz : |z.im| ≤ p/8) (he : F.atom i = project a z) :
    ∃ K ∈ F.pieces, z ∈ K := by
  have he' := project_mem_ball hv.period hz hv.narrow
    (show project a z ∈ closedBall (F.atom i) F.eta by rw [←he];exact mem_closedBall_self hv.positive.le)
  exact component_cover hv.radius_nonneg (mem_carrier_iff.mpr
    ⟨Sum.inr (Sum.inl (a,i)),Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
      (Finset.mem_product.mpr ⟨ha,hi⟩)),he'⟩)

theorem Valid.contains_extra (hz : z ∈ F.extra) : ∃ K ∈ F.pieces, z ∈ K :=
  component_cover hv.radius_nonneg (mem_carrier_iff.mpr
    ⟨Sum.inr (Sum.inr z),Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hz),
      mem_closedBall_self (mul_nonneg zero_le_two hv.positive.le)⟩)

theorem Valid.frontier_large (hK : K ∈ F.pieces) (hf : z ∈ frontier K)
    (hz : |z.im| ≤ p/8) {a : AddCircle p} (ha : a ∈ F.shifts)
    {d : (ℝ × AddCircle p) × ℝ} (hd : d ∈ F.large) :
    project a z ∉ closedBall d.1 (5*d.2) :=
  frontier_project hv.period hz hv.radius_nonneg hK hf (hv.range d hd).2
    ⟨Sum.inl (a,d),Finset.inl_mem_disjSum.mpr (Finset.mem_product.mpr ⟨ha,hd⟩),rfl,
      by change 2*(5*d.2) < 10*d.2+F.pad; linarith [hv.padded]⟩

theorem Valid.frontier_atom (hK : K ∈ F.pieces) (hf : z ∈ frontier K)
    (hz : |z.im| ≤ p/8) {a : AddCircle p} (ha : a ∈ F.shifts) {i : ι} (hi : i ∈ F.small) :
    F.eta ≤ dist (F.atom i) (project a z) :=
  frontier_project_le hv.period hz hv.radius_nonneg hK hf hv.narrow
    ⟨Sum.inr (Sum.inl (a,i)),Finset.inr_mem_disjSum.mpr (Finset.inl_mem_disjSum.mpr
      (Finset.mem_product.mpr ⟨ha,hi⟩)),rfl,le_rfl⟩

theorem Valid.frontier_extra (hK : K ∈ F.pieces) (hf : z ∈ frontier K)
    {w : ℂ} (hw : w ∈ F.extra) : F.eta ≤ dist w z :=
  frontier_plane_le hv.radius_nonneg hK hf
    ⟨Sum.inr (Sum.inr w),Finset.inr_mem_disjSum.mpr (Finset.inr_mem_disjSum.mpr hw),rfl,
      by change F.eta ≤ 2*F.eta;linarith [hv.positive]⟩

end Family
end XXZ.Step70.Angles.Assignment.Discs
end
