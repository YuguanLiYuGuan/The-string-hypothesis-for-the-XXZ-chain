import XXZ.PhaseFourGAngleLightSize

/-! Step 70, step70_assignment.md §5. Select the components
that meet the open rectangle of half-width r/2. A component of
diameter at most r/4 stays within the outer rectangle, also after
changing the angle by r/4. Project every root with its label so
that the estimates retain all multiplicities. -/
noncomputable section
open Metric Set
open scoped Classical
namespace XXZ.Step70.Angles.Assignment.Discs

variable {p : ℝ} {z w : ℂ} {a θ : AddCircle p} {l M r : ℝ}

theorem center_project (hp : 0 < p) (a : AddCircle p) (hz : |z.im| ≤ p/8) :
    center a (project a z) = z := by
  have he := project_distance (u:=project a z) (a:=a) hp hz
    (by rw [dist_self]; positivity)
  rw [dist_self,mul_zero] at he
  exact (dist_le_zero.mp he).symm

theorem project_distance_angle (hp : 0 < p) (a : AddCircle p) (hz : |z.im| ≤ p/8) :
    dist (project a z).2 a = |z.im| := by
  rw [project,dist_eq_norm,add_sub_cancel_right,norm_small hp (by linarith)]

theorem center_inner {q : ℝ × AddCircle p}
    (ha : dist a θ ≤ r/4) (hq : q ∈ Ioo l M ×ˢ ball θ (r/4)) :
    (center a q).re ∈ Ioo l M ∧ |(center a q).im| < r/2 := by
  have he : dist q.2 θ < r/4 := mem_ball.mp hq.2
  have hh := dist_triangle q.2 θ a
  rw [dist_comm θ a] at hh
  simp only [center,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.mul_I_re,Complex.mul_I_im,neg_zero,add_zero,zero_add,argument_norm,←dist_eq_norm]
  exact ⟨hq.1,by linarith⟩

theorem transfer_rectangle (hz : z.re ∈ Ioo l M) (hv : |z.im| < r/2)
    (hd : dist w z ≤ r/4) :
    w.re ∈ Icc (l-r/4) (M+r/4) ∧ |w.im| < 3*r/4 := by
  rw [dist_eq_norm] at hd
  have h₁ := (Complex.abs_re_le_norm (w-z)).trans hd
  have h₂ := (Complex.abs_im_le_norm (w-z)).trans hd
  rw [Complex.sub_re,abs_le] at h₁
  rw [Complex.sub_im,abs_le] at h₂
  rw [abs_lt] at hv ⊢
  exact ⟨⟨by linarith [hz.1],by linarith [hz.2]⟩,by constructor <;> linarith⟩

theorem project_outer (hp : 0 < p) (hr : r ≤ p/8) (ha : dist a θ ≤ r/4)
    (hz : z.re ∈ Icc (l-r/4) (M+r/4)) (hv : |z.im| < 3*r/4) :
    project a z ∈ Icc (l-r) (M+r) ×ˢ closedBall θ r := by
  have h₀ := abs_nonneg z.im
  have hq := dist_triangle (project a z).2 a θ
  rw [project_distance_angle hp a (by linarith)] at hq
  exact ⟨⟨show l-r ≤ z.re by linarith [hz.1],show z.re ≤ M+r by linarith [hz.2]⟩,
    mem_closedBall.mpr (by linarith)⟩

namespace Family
variable {ι : Type*} {F : Family p ι} {K L : Set ℂ} {i : ι}

def chosen (F : Family p ι) (l M r : ℝ) : Finset (Set ℂ) :=
  F.pieces.filter fun K => ∃ z ∈ K, z.re ∈ Ioo l M ∧ |z.im| < r/2

def indicesAt (F : Family p ι) (a : AddCircle p) (K : Set ℂ) : Finset ι :=
  F.small.filter fun i => center a (F.atom i) ∈ K

def short (F : Family p ι) (r : ℝ) : Prop :=
  ∀ K ∈ F.pieces, ∀ z ∈ K, ∀ y ∈ K, dist z y ≤ r/4

theorem chosen_subset : F.chosen l M r ⊆ F.pieces := Finset.filter_subset _ _

theorem mem_indicesAt :
    i ∈ F.indicesAt a K ↔ i ∈ F.small ∧ center a (F.atom i) ∈ K :=
  Finset.mem_filter

theorem disjoint_indicesAt (hK : K ∈ F.pieces) (hL : L ∈ F.pieces) (hne : K ≠ L) :
    Disjoint (F.indicesAt a K) (F.indicesAt a L) :=
  Finset.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (disjoint hK hL hne) (mem_indicesAt.mp hi).2 (mem_indicesAt.mp hj).2

theorem pairwise_indicesAt (F : Family p ι) (a : AddCircle p) (l M r : ℝ) :
    (↑(F.chosen l M r) : Set (Set ℂ)).PairwiseDisjoint (F.indicesAt a) :=
  fun _ hK _ hL hne => disjoint_indicesAt (chosen_subset hK) (chosen_subset hL) hne

theorem short.location (hs : F.short r) (hK : K ∈ F.chosen l M r) (hz : z ∈ K) :
    z.re ∈ Icc (l-r/4) (M+r/4) ∧ |z.im| < 3*r/4 := by
  obtain ⟨hK',w,hw,hre,him⟩ := Finset.mem_filter.mp hK
  exact transfer_rectangle hre him (hs K hK' z hz w hw)

theorem Valid.inner_subset (hv : F.Valid) (hr : r ≤ p/8)
    (ha : a ∈ F.shifts) (ht : dist a θ ≤ r/4) :
    F.small.filter (fun i => F.atom i ∈ Ioo l M ×ˢ ball θ (r/4)) ⊆
      (F.chosen l M r).biUnion (F.indicesAt a) := by
  intro i hi
  obtain ⟨hi',hq⟩ := Finset.mem_filter.mp hi
  obtain ⟨hre,him⟩ := center_inner ht hq
  have h₀ := hv.period
  obtain ⟨K,hK,hz⟩ := hv.contains_atom ha hi' (by linarith : |(center a (F.atom i)).im| ≤ p/8)
    (project_center _ _).symm
  exact Finset.mem_biUnion.mpr ⟨K,Finset.mem_filter.mpr ⟨hK,_,hz,hre,him⟩,
    mem_indicesAt.mpr ⟨hi',hz⟩⟩

theorem Valid.outer_subset (hv : F.Valid) (hs : F.short r) (hr : r ≤ p/8)
    (ht : dist a θ ≤ r/4) :
    (F.chosen l M r).biUnion (F.indicesAt a) ⊆
      F.small.filter (fun i => F.atom i ∈ Icc (l-r) (M+r) ×ˢ closedBall θ r) := by
  intro i hi
  obtain ⟨K,hK,hz⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hi',hz'⟩ := mem_indicesAt.mp hz
  obtain ⟨hre,him⟩ := hs.location hK hz'
  have he := project_outer hv.period hr ht hre him
  rw [project_center] at he
  exact Finset.mem_filter.mpr ⟨hi',he⟩

theorem Valid.count_between (hv : F.Valid) (hs : F.short r) (hr : r ≤ p/8)
    (ha : a ∈ F.shifts) (ht : dist a θ ≤ r/4) (l M : ℝ) :
    (F.small.filter (fun i => F.atom i ∈ Ioo l M ×ˢ ball θ (r/4))).card ≤
      (∑ K ∈ F.chosen l M r, (F.indicesAt a K).card) ∧
    (∑ K ∈ F.chosen l M r, (F.indicesAt a K).card) ≤
      (F.small.filter (fun i => F.atom i ∈ Icc (l-r) (M+r) ×ˢ closedBall θ r)).card := by
  rw [←Finset.card_biUnion (F.pairwise_indicesAt a l M r)]
  exact ⟨Finset.card_le_card (hv.inner_subset hr ha ht),
    Finset.card_le_card (hv.outer_subset hs hr ht)⟩

end Family
end XXZ.Step70.Angles.Assignment.Discs
end
