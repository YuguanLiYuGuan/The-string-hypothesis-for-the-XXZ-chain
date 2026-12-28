import XXZ.PhaseThreeWallMatchCore
import XXZ.EndpointSlope
import XXZ.PhaseThreeWeightWords

/-! A bounded change on inserting one occupied site gives the same
bound on the difference of two consecutive sector averages. Count
pairs of subsets of sizes k and k+1 one of which contains the other. -/

noncomputable section
open Finset
namespace XXZ.Step42.WallMatch

variable {α : Type*} [DecidableEq α]

def slice (S : Finset α) (f : Finset α → ℝ) (k : ℕ) : ℝ :=
  (∑ s ∈ S.powersetCard k, f s) / (S.card.choose k : ℝ)

private def edges (S : Finset α) (k : ℕ) : ℝ :=
  S.card.choose k * ((S.card - k : ℕ) : ℝ)

private theorem at_smaller (S : Finset α) (f : Finset α → ℝ) {k : ℕ} (hk : k < S.card) :
    (∑ s ∈ S.powersetCard k, ∑ t ∈ S.powersetCard (k+1),
      if s ⊆ t then f s else 0) = edges S k * slice S f k := by
  have hz : (S.card.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk.le
  rw [edges,slice,mul_comm (S.card.choose k : ℝ),mul_assoc,mul_div_cancel₀ _ hz,mul_sum]
  apply sum_congr rfl
  intro s hs
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hs
  rw [← sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset _ _ _ hs (by omega),
    hc,Nat.add_sub_cancel_left,Nat.choose_one_right]

private theorem at_larger (S : Finset α) (f : Finset α → ℝ) {k : ℕ} (hk : k < S.card) :
    (∑ s ∈ S.powersetCard k, ∑ t ∈ S.powersetCard (k+1),
      if s ⊆ t then f t else 0) = edges S k * slice S f (k+1) := by
  have hz : (S.card.choose (k+1) : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk
  have he : edges S k = (k+1:ℕ) * (S.card.choose (k+1) : ℝ) := by
    unfold edges
    rw [mul_comm ((k+1:ℕ):ℝ)]
    exact_mod_cast (Nat.choose_succ_right_eq S.card k).symm
  rw [he,slice,mul_assoc,mul_div_cancel₀ _ hz,mul_sum,sum_comm]
  apply sum_congr rfl
  intro t ht
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp ht
  have eq : (S.powersetCard k).filter (· ⊆ t) = t.powersetCard k := by
    ext s
    simp only [mem_filter,mem_powersetCard]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans ht,h.2⟩,h.1⟩⟩
  rw [← sum_filter,eq,sum_const,nsmul_eq_mul,card_powersetCard,hc,Nat.choose_succ_self_right]

theorem slice_succ (S : Finset α) (f : Finset α → ℝ) {K : ℝ}
    (hf : ∀ s i, |f (insert i s) - f s| ≤ K) {k : ℕ} (hk : k < S.card) :
    |slice S f (k+1) - slice S f k| ≤ K := by
  have hp : 0 < edges S k := by
    exact mul_pos (by exact_mod_cast Nat.choose_pos hk.le)
      (by exact_mod_cast Nat.sub_pos_of_lt hk)
  have hc : slice S (fun _ => K) k = K := by
    have hz : (S.card.choose k : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hk.le
    rw [slice,sum_const,nsmul_eq_mul,card_powersetCard,mul_div_cancel_left₀ _ hz]
  apply le_of_mul_le_mul_left _ hp
  conv_lhs => lhs; rw [← abs_of_pos hp]
  rw [← abs_mul,mul_sub,← at_larger S f hk,← at_smaller S f hk,
    ← hc,← at_smaller S (fun _ => K) hk,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro s hs
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro t ht
  by_cases h : s ⊆ t
  · simp only [h,ite_true]
    obtain ⟨i,_,rfl⟩ := exists_eq_insert_iff.mpr
      ⟨h,by rw [(mem_powersetCard.mp hs).2,(mem_powersetCard.mp ht).2]⟩
    exact hf s i
  simp [h]

theorem slice_diff (S : Finset α) (f : Finset α → ℝ) {K : ℝ}
    (hf : ∀ s i, |f (insert i s) - f s| ≤ K) {k m : ℕ} (hk : k ≤ S.card) (hm : m ≤ S.card) :
    |slice S f k - slice S f m| ≤ |(k:ℝ)-m| * K := by
  have aux (a b : ℕ) (hab : a ≤ b) (hb : b ≤ S.card) :
      |slice S f b - slice S f a| ≤ ((b:ℝ)-a) * K := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      apply (abs_sub_le _ (slice S f b) _).trans
      apply (add_le_add (slice_succ S f hf hb) (ih (by omega))).trans
      push_cast
      exact le_of_eq (by ring)
  rcases le_total m k with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h : (m:ℝ) ≤ k))]
    exact aux m k h hk
  rw [abs_sub_comm,abs_sub_comm (k:ℝ),abs_of_nonneg (sub_nonneg.mpr
    (Nat.cast_le.mpr h : (k:ℝ) ≤ m))]
  exact aux k m h hm

end XXZ.Step42.WallMatch

/-! Compare a fixed cardinality with the uniform distribution on all subsets.
The only moment used is the variance L/4, computed by finite sums. -/

namespace XXZ.Step42.WallMatch

variable {α : Type*} [DecidableEq α]

def average (S : Finset α) (f : Finset α → ℝ) : ℝ :=
  (∑ s ∈ S.powerset, f s) / 2 ^ S.card

theorem variance (S : Finset α) :
    ∑ s ∈ S.powerset, ((s.card:ℝ)-S.card/2)^2 = (2:ℝ)^S.card * S.card / 4 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have eq (s) (hs : s ∈ S.powerset) :
        ((s.card:ℝ)-(insert a S).card/2)^2 + (((insert a s).card:ℝ)-(insert a S).card/2)^2 =
        2*((s.card:ℝ)-S.card/2)^2 + 1/2 := by
      rw [card_insert_of_notMem ha,card_insert_of_notMem (notMem_mono (mem_powerset.mp hs) ha)]
      push_cast
      ring
    rw [sum_powerset_insert ha,← sum_add_distrib,sum_congr rfl eq,sum_add_distrib,
      ← mul_sum,ih,sum_const,card_powerset,nsmul_eq_mul,card_insert_of_notMem ha,pow_succ]
    push_cast
    ring

theorem deviation (S : Finset α) :
    ∑ s ∈ S.powerset, |(s.card:ℝ)-S.card/2| ≤ (2:ℝ)^S.card * √S.card / 2 := by
  have h := sum_mul_sq_le_sq_mul_sq S.powerset (fun _ => (1:ℝ))
    (fun s => |(s.card:ℝ)-S.card/2|)
  simp only [one_mul,one_pow,sq_abs,variance,sum_const,card_powerset,nsmul_eq_mul,
    Nat.cast_pow,Nat.cast_ofNat] at h
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact h.trans (le_of_eq (by ring))

omit [DecidableEq α] in
theorem sum_slice (S : Finset α) (f : Finset α → ℝ) :
    ∑ s ∈ S.powerset, slice S f s.card = ∑ s ∈ S.powerset, f s := by
  rw [sum_powerset S (fun s => slice S f s.card),sum_powerset S f]
  refine sum_congr rfl fun j hj => ?_
  have hz : (S.card.choose j : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (mem_range_succ_iff.mp hj)
  rw [sum_powersetCard j S (slice S f),nsmul_eq_mul,slice,mul_div_cancel₀ _ hz]

theorem slice_average (S : Finset α) (f : Finset α → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hf : ∀ s i, |f (insert i s) - f s| ≤ K) {m : ℕ} (hm : m ≤ S.card) :
    |slice S f m - average S f| ≤ (|(m:ℝ)-S.card/2| + √S.card/2) * K := by
  have hp : 0 < (2:ℝ)^S.card := by positivity
  have he : (2:ℝ)^S.card * (slice S f m - average S f) =
      ∑ s ∈ S.powerset, (slice S f m - slice S f s.card) := by
    rw [sum_sub_distrib,sum_slice,sum_const,nsmul_eq_mul,card_powerset,average,
      mul_sub,mul_div_cancel₀ _ hp.ne']
    push_cast
    rfl
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,he,abs_of_pos hp]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ s ∈ S.powerset, (|(m:ℝ)-S.card/2| + |(s.card:ℝ)-S.card/2|) * K := by
      refine sum_le_sum fun s hs => (slice_diff S f hf hm (card_le_card (mem_powerset.mp hs))).trans ?_
      exact mul_le_mul_of_nonneg_right
        (by rw [abs_sub_comm (s.card:ℝ)]; exact abs_sub_le _ _ _) hK
    _ ≤ _ := by
      rw [← sum_mul,sum_add_distrib,sum_const,card_powerset,nsmul_eq_mul]
      push_cast
      exact (mul_le_mul_of_nonneg_right (add_le_add_right (deviation S) _) hK).trans
        (le_of_eq (by ring))

end XXZ.Step42.WallMatch

/-! Step 42 §2. Uniform spins and spins at a prescribed filling. -/

namespace XXZ.Step42.WallMatch

/-- Limit of the mean gain divided by the length. -/
def μ (h : ℕ) : ℝ := (h:ℝ)*(h-1)/(4*(h+1))

def full (h L : ℕ) : ℝ :=
  average (univ : Finset (Fin L)) (fun s => B h s)

theorem full_succ (h n : ℕ) :
    full h (n+1) = (total h n false 0 : ℝ)/(2:ℝ)^n := by
  have hu : (univ : Finset (Fin (n+1))).powerset = univ := by ext; simp
  rw [full,average,hu,card_univ,Fintype.card_fin,← Nat.cast_sum]
  rw [show (∑ s : Finset (Fin (n+1)), B h s) = ∑ x : Fin (n+1) → Bool, gain h x
    from Equiv.sum_comp (spins _) (gain h),sum_gain,pow_succ]
  push_cast
  rw [mul_comm ((2:ℝ)^n),mul_div_mul_left _ _ (by norm_num)]

/-- Error from the initial condition, with n edges and n+1 spins. -/
theorem full_estimate (h : ℕ) (hh : 0 < h) (n : ℕ) :
    |full h (n+1) - n * μ h| ≤ h := by
  have hs := congrArg (Nat.cast : ℕ → ℝ) (stationary_sum h hh n)
  push_cast [Nat.cast_sub hh] at hs
  have hl : (h+1:ℝ)*total h n false 0 ≤ weighted h (total h n false) := by
    exact_mod_cast (weighted_bounds h n).1
  have hu : (weighted h (total h n false):ℝ) ≤
      (h+1:ℝ)*((total h n false 0 : ℝ) + (2:ℝ)^n*h) := by
    exact_mod_cast (weighted_bounds h n).2
  rw [full_succ,μ,abs_sub_le_iff]
  constructor
  · apply le_trans _ (Nat.cast_nonneg _)
    field_simp
    linarith only [hs,hl]
  · field_simp
    linarith only [hs,hu]

theorem full_length (h : ℕ) (hh : 0 < h) (L : ℕ) :
    |full h L - L * μ h| ≤ h + |μ h| := by
  cases L with
  | zero =>
    simpa [full,average,B,gain,walls,score] using
      (show (0:ℝ) ≤ h + |μ h| by positivity)
  | succ n =>
    apply (abs_sub_le _ (n * μ h) _).trans
    apply add_le_add (full_estimate h hh n)
    push_cast
    rw [show (n:ℝ)*μ h - (n+1)*μ h = - μ h by ring,abs_neg]

theorem fixed_estimate (h : ℕ) (hh : 0 < h) {L m : ℕ} (hm : m ≤ L) :
    |slice (univ : Finset (Fin L)) (fun s => B h s) m - L * μ h| ≤
      (|(m:ℝ)-L/2| + √L/2) * (2*h) + (h + |μ h|) := by
  apply (abs_sub_le _ (full h L) _).trans
  apply add_le_add _ (full_length h hh L)
  have hle : m ≤ (univ : Finset (Fin L)).card := by simpa using hm
  simpa only [card_univ,Fintype.card_fin,full] using
    slice_average univ (fun s => (B h s : ℝ)) (K := 2*h) (by positivity) (insert_bound h) hle

end XXZ.Step42.WallMatch

/-! The uniform mean over the actual XXZ sector, and its limit
along any sequence approaching half filling. -/

namespace XXZ.Step42.WallMatch

open Filter
open scoped Topology

def mean (h L m : ℕ) : ℝ :=
  (∑ s : Sector L m, (B h s.val : ℝ)) / Fintype.card (Sector L m)

theorem slice_eq_mean (h L m : ℕ) :
    slice (univ : Finset (Fin L)) (fun s => B h s) m = mean h L m := by
  have hc (s : Finset (Fin L)) : s ∈ univ.powersetCard m ↔ s.card = m := by simp
  rw [slice,mean,card_univ,Fintype.card_fin,sector_card,sum_subtype _ hc]

/-- Explicit finite-length estimate. No asymptotic lower bound on the
probability of the sector and no concentration theorem are needed. -/
theorem mean_estimate (h : ℕ) (hh : 0 < h) {L m : ℕ} (hm : m ≤ L) :
    |mean h L m - L * μ h| ≤
      (|(m:ℝ)-L/2| + √L/2) * (2*h) + (h + |μ h|) := by
  rw [← slice_eq_mean]
  exact fixed_estimate h hh hm

theorem mean_estimate_div (h : ℕ) (hh : 0 < h) {L m : ℕ} (hm : m ≤ L) (hl : 0 < L) :
    |mean h L m / L - μ h| ≤
      (|(m:ℝ)/L-1/2| + 1/√L/2) * (2*h) + (h + |μ h|)/L := by
  have hp : (0:ℝ) < L := by positivity
  have hs : (0:ℝ) < √L := by positivity
  have he : √(L:ℝ) / L = 1/√L := by
    rw [div_eq_div_iff hp.ne' hs.ne',one_mul,← sq,Real.sq_sqrt hp.le]
  rw [show mean h L m / L - μ h = (mean h L m - L * μ h) / L by field_simp,
    abs_div,abs_of_pos hp]
  refine (div_le_div_of_nonneg_right (mean_estimate h hh hm) hp.le).trans_eq ?_
  have ha (x : ℝ) : |x|/(L:ℝ) = |x/L| := by rw [abs_div,abs_of_pos hp]
  rw [add_div,mul_div_right_comm,add_div,ha,sub_div,div_right_comm (L:ℝ),
    div_self hp.ne',div_right_comm (√(L:ℝ)),he]

variable {L m : ℕ → ℕ}

theorem mean_limit (h : ℕ) (hh : 0 < h) (ht : Tendsto L atTop atTop)
    (hm : ∀ᶠ i in atTop, m i ≤ L i)
    (hf : Tendsto (fun i => (m i:ℝ)/L i) atTop (𝓝 (1/2))) :
    Tendsto (fun i => mean h (L i) (m i) / L i) atTop (𝓝 (μ h)) := by
  have hl : Tendsto (fun i => (L i:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ht
  have he : Tendsto (fun i => 1/√(L i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hl)
  have hc : Tendsto (fun i => (h + |μ h|)/(L i:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hl
  have hu := (((hf.sub_const (1/2)).abs.add (he.div_const 2)).mul_const (2*h:ℝ)).add hc
  simp only [sub_self,abs_zero,zero_div,zero_add,zero_mul] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · exact Eventually.of_forall fun _ => abs_nonneg _
  · filter_upwards [hm,ht.eventually (eventually_gt_atTop 0)] with i hi hl'
    exact mean_estimate_div h hh hi hl'

theorem half_limit (h : ℕ) (hh : 0 < h) :
    Tendsto (fun n : ℕ => mean h (2*n) n / (2*n:ℕ)) atTop (𝓝 (μ h)) := by
  refine mean_limit (L := fun n => 2*n) (m := id) h hh ?_
    (.of_forall fun n => by change n ≤ 2*n; omega) ?_
  · exact tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n; omega) tendsto_id
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [id_eq,Nat.cast_mul,Nat.cast_ofNat]
    field_simp

end XXZ.Step42.WallMatch

/-! The physical wall count, for arbitrary filling. We extend the
relabeling argument of EndpointSlope.sum_domainWallCount_halfFilling
by counting both orientations of a pair of unlike sites. -/

namespace XXZ.Step42.WallMatch

open Step61.Fixed

theorem walls_count {L : ℕ} (x : Fin L → Bool) :
    (walls (List.ofFn x)).count true = Weight.walls x := by
  induction L with
  | zero => simp [walls,Weight.walls]
  | succ L ih =>
    cases L with
    | zero => simp [List.ofFn_succ,walls,marks,Weight.walls]
    | succ n =>
      let y : Fin (n+1) → Bool := fun i => x i.succ
      have hx : x = Fin.cons (x 0) y := by ext i; cases i using Fin.cases <;> simp [y]
      rw [hx,Weight.walls_cons,List.ofFn_cons,walls,← ih y,List.ofFn_succ (f := y),walls,marks]
      cases x 0 <;> cases y 0 <;> simp [add_comm]

variable {L m : ℕ}

theorem walls_eq_domain (s : Sector L m) :
    (walls (List.ofFn (spins L s.val))).count true = domainWallCount s := by
  rw [walls_count]
  unfold Weight.walls domainWallCount
  refine sum_congr rfl fun j _ => ?_
  let i : Fin L := ⟨j.val,by omega⟩
  let k : Fin L := ⟨j.val+1,by omega⟩
  change (if spins L s.val i = spins L s.val k then 0 else 1 : ℕ) =
    if i ∈ s.val ↔ k ∈ s.val then 0 else 1
  by_cases hi : i ∈ s.val <;> by_cases hk : k ∈ s.val <;> simp [spins,hi,hk]

private def opposite (s : Sector L m) (i j : Fin L) : ℕ :=
  if i ∈ s.val ↔ j ∈ s.val then 0 else 1

private theorem relabel (e : Equiv.Perm (Fin L)) (i j : Fin L) :
    (∑ s : Sector L m, opposite s (e i) (e j)) = ∑ s : Sector L m, opposite s i j := by
  let p : Equiv.Perm (Sector L m) := e.finsetCongr.subtypeEquiv (by simp)
  rw [← Equiv.sum_comp p (fun s : Sector L m => opposite s (e i) (e j))]
  refine sum_congr rfl fun s _ => ?_
  change (if e i ∈ s.val.map e.toEmbedding ↔ e j ∈ s.val.map e.toEmbedding then 0 else 1 : ℕ)
    = opposite s i j
  simp [opposite]

private theorem distinct {i j a b : Fin L} (hij : i ≠ j) (hab : a ≠ b) :
    (∑ s : Sector L m, opposite s i j) = ∑ s : Sector L m, opposite s a b := by
  let p := Equiv.swap i a
  have hpi : p i = a := Equiv.swap_apply_left _ _
  have hj : p j ≠ a := by rw [← hpi]; exact p.injective.ne hij.symm
  let q := Equiv.swap (p j) b
  have hqa : q a = a := Equiv.swap_apply_of_ne_of_ne hj.symm hab
  have hqb : q (p j) = b := Equiv.swap_apply_left _ _
  simpa only [Equiv.trans_apply,hpi,hqa,hqb] using
    (relabel (m := m) (p.trans q) i j).symm

private theorem partners (s : Sector L m) :
    ∑ i, ∑ j, opposite s i j = 2*m*(L-m) := by
  have hp (i : Fin L) : ∑ j, opposite s i j =
      (if i ∈ s.val then L-m else 0) + (if i ∉ s.val then m else 0) := by
    by_cases hi : i ∈ s.val
    · have hc : univ.filter (fun j => j ∉ s.val) = s.valᶜ := by ext; simp
      simp only [opposite,hi,true_iff,ite_true,not_true_eq_false,ite_false,add_zero]
      have he (j : Fin L) : (if j ∈ s.val then 0 else 1 : ℕ) =
          if j ∉ s.val then 1 else 0 := by simp
      simp_rw [he]
      rw [sum_boole,hc,card_compl,Fintype.card_fin,s.property]
      simp
    · have hc : univ.filter (fun j => j ∈ s.val) = s.val := by ext; simp
      simp only [opposite,hi,false_iff,ite_not,ite_false,not_false_eq_true,ite_true,zero_add]
      rw [sum_boole,hc,s.property]
      simp
  have ha : univ.filter (fun j => j ∉ s.val) = s.valᶜ := by ext; simp
  have hb : univ.filter (fun j => j ∈ s.val) = s.val := by ext; simp
  simp_rw [hp]
  rw [sum_add_distrib,← sum_filter,← sum_filter,ha,hb,sum_const,sum_const,smul_eq_mul,
    smul_eq_mul,card_compl,s.property,Fintype.card_fin]
  ring

private theorem total_partners (i : Fin L) :
    (∑ j, ∑ s : Sector L m, opposite s i j) = ∑ s : Sector L m, domainWallCount s := by
  by_cases hl : 1 < L
  · let a : Fin L := ⟨0,by omega⟩
    let b : Fin L := ⟨1,hl⟩
    have hab : a ≠ b := fun he => by have := congrArg Fin.val he; simp [a,b] at this
    let C := ∑ s : Sector L m, opposite s a b
    have he (j : Fin L) : ∑ s : Sector L m, opposite s i j = if j ≠ i then C else 0 := by
      by_cases hj : j = i
      · subst j; simp [opposite]
      rw [ite_eq_left hj]
      exact distinct (Ne.symm hj) hab
    have hc : univ.filter (fun j => j ≠ i) = univ.erase i := by ext; simp
    simp_rw [he]
    rw [← sum_filter,hc,sum_const,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin]
    unfold domainWallCount
    rw [sum_comm]
    conv_lhs => rw [← Fintype.card_fin (L-1),← card_univ,← sum_const]
    refine sum_congr rfl fun j _ => ?_
    exact (distinct (m := m) (i := ⟨j.val,by omega⟩) (j := ⟨j.val+1,by omega⟩)
      (fun h => by have := congrArg Fin.val h; simp at this) hab).symm
  let _ : IsEmpty (Fin (L-1)) := ⟨fun j => by have := j.isLt; omega⟩
  have he (j : Fin L) : j = i := Fin.ext (by omega)
  simp [he,opposite,domainWallCount]

theorem sum_walls (L m : ℕ) :
    L * ∑ s : Sector L m, domainWallCount s =
      Fintype.card (Sector L m) * (2*m*(L-m)) := by
  have he := sum_congr (s₁ := (univ : Finset (Fin L))) rfl
    (fun i _ => total_partners (m := m) i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at he
  rw [← he]
  simp_rw [sum_comm (s := (univ : Finset (Fin L))) (t := (univ : Finset (Sector L m)))]
  simp_rw [partners]
  rw [sum_const,card_univ,smul_eq_mul]

end XXZ.Step42.WallMatch
