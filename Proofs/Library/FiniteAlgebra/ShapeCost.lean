import XXZ.PhaseThreeValuationPrefix

/-! Step 42 §3. Encode the ascending row lengths of a shape by adding
0,1,… to obtain a subset. Bound the exceptional subsets by a finite
exponential moment and sum over all prefixes. -/

noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42.Shape

private theorem moment {α : Type*} [DecidableEq α] (w : α → ℝ)
    (hw : ∀ i, w i ^ 2 ≤ 1) (δ : ℝ) (S : Finset α) :
    (∑ s ∈ S.powerset, exp (δ * (2 * (∑ i ∈ s, w i) - ∑ i ∈ S, w i))) ≤
      (2:ℝ)^S.card * exp (S.card * (δ^2/2)) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    let f (s : Finset α) := exp (δ * (2 * (∑ i ∈ s, w i) - ∑ i ∈ S, w i))
    have he (s : Finset α) (hs : s ∈ S.powerset) :
        exp (δ * (2 * (∑ i ∈ s, w i) - ∑ i ∈ insert a S, w i)) +
        exp (δ * (2 * (∑ i ∈ insert a s, w i) - ∑ i ∈ insert a S, w i)) =
        f s * (2*cosh (δ*w a)) := by
      rw [sum_insert ha,sum_insert (notMem_mono (mem_powerset.mp hs) ha),cosh_eq,
        mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_add (f s)]
      unfold f
      rw [← exp_add,← exp_add,add_comm]
      congr 2 <;> ring
    rw [sum_powerset_insert ha,← sum_add_distrib,sum_congr rfl he,← sum_mul]
    have hu : cosh (δ*w a) ≤ exp (δ^2/2) := by
      apply (cosh_le_exp_half_sq _).trans
      apply exp_le_exp.mpr
      rw [mul_pow]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) (hw a))
        (by norm_num)
    apply (mul_le_mul ih (mul_le_mul_of_nonneg_left hu (by norm_num))
      (by positivity) (by positivity)).trans_eq
    rw [card_insert_of_notMem ha,pow_succ,Nat.cast_add,Nat.cast_one,add_mul,one_mul,exp_add]
    ring

def excess {L : ℕ} (s : Finset (Fin L)) (k : ℕ) : ℝ :=
  2 * ((s.filter fun i => i.val < k).card : ℝ) -
    ((univ.filter fun i : Fin L => i.val < k).card : ℝ)

def exceptionalAt (L k : ℕ) (δ : ℝ) : Finset (Finset (Fin L)) := by
  classical
  exact univ.filter fun s => δ*L < excess s k

theorem exceptionalAt_card (L k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((exceptionalAt L k δ).card : ℝ) ≤ 2^L * exp (-(δ^2/2)*L) := by
  let w (i : Fin L) : ℝ := if i.val < k then 1 else 0
  have hw (i : Fin L) : w i ^ 2 ≤ 1 := by unfold w; split <;> norm_num
  have hm : (∑ s : Finset (Fin L), exp (δ * excess s k)) ≤
      (2:ℝ)^L * exp (L * (δ^2/2)) := by
    have hu : (univ : Finset (Fin L)).powerset = univ := by ext; simp
    have h := moment w hw δ univ
    rw [hu,card_univ,Fintype.card_fin] at h
    simpa only [w,sum_boole,excess] using h
  apply le_of_mul_le_mul_right _ (exp_pos (δ*(δ*L)))
  calc
    _ = ∑ _ ∈ exceptionalAt L k δ, exp (δ*(δ*L)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ s ∈ exceptionalAt L k δ, exp (δ*excess s k) := by
      exact sum_le_sum fun _ hs => exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (mem_filter.mp hs).2.le hδ.le)
    _ ≤ ∑ s : Finset (Fin L), exp (δ*excess s k) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => (exp_pos _).le)
    _ ≤ _ := hm.trans_eq (by rw [mul_assoc,← exp_add]; congr 2; ring)

/-- The subset contains all data of the shape including its number of
rows, so one union suffices for every allowed rectangle. -/
def exceptional (L : ℕ) (δ : ℝ) : Finset (Finset (Fin L)) :=
  (range (L+1)).biUnion fun k => exceptionalAt L k δ

theorem exceptional_card (L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((exceptional L δ).card : ℝ) ≤ (L+1:ℝ) * (2^L * exp (-(δ^2/2)*L)) := by
  have he : (exceptional L δ).card ≤ ∑ k ∈ range (L+1), (exceptionalAt L k δ).card :=
    card_biUnion_le
  apply (Nat.cast_le.mpr he : (_:ℝ) ≤ _).trans
  rw [Nat.cast_sum]
  refine (sum_le_sum fun k _ => exceptionalAt_card L k hδ).trans_eq ?_
  rw [sum_const,card_range,nsmul_eq_mul]
  push_cast
  rfl

theorem good_prefix {L k : ℕ} {δ : ℝ} {s : Finset (Fin L)}
    (hs : s ∉ exceptional L δ) (hk : k ≤ L) :
    2 * ((s.filter fun i => i.val < k).card : ℝ) ≤ k + δ*L := by
  have hu : excess s k ≤ δ*L := by
    by_contra! h
    exact hs (mem_biUnion.mpr ⟨k,mem_range_succ_iff.mpr hk,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
  have hc : (univ.filter fun i : Fin L => i.val < k).card ≤ k := by
    simpa only [card_range] using card_le_card_of_injOn (s := univ.filter fun i : Fin L => i.val < k)
      (t := range k) Fin.val (fun _ hi => mem_range.mpr (mem_filter.mp hi).2)
      Fin.val_injective.injOn
  unfold excess at hu
  linarith only [hu, (Nat.cast_le.mpr hc : ((_ : ℕ) : ℝ) ≤ k)]

/-- With H layers beyond the first the paper's cutoff is
T = (H+3)L². Both auxiliary exponents run from 0 to T. -/
def slots (L H : ℕ) : ℕ := (H+3) * L^2 + 1

abbrev Label (L H : ℕ) :=
  Finset (Fin L) × Fin (slots L H) × Fin (slots L H)

def bad (L H : ℕ) (δ : ℝ) : Finset (Label L H) :=
  exceptional L δ ×ˢ univ

theorem bad_card (L H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ((bad L H δ).card : ℝ) ≤ (L+1:ℝ) * (2^L * exp (-(δ^2/2)*L)) * (slots L H:ℝ)^2 := by
  rw [bad,card_product,card_univ,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_mul,← sq]
  exact mul_le_mul_of_nonneg_right (exceptional_card _ hδ) (sq_nonneg _)

open Step33

private theorem central (n : ℕ) :
    (2:ℝ)^(2*n) ≤ ((2*n:ℕ)+1:ℝ) * dimR n := by
  rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num,dimR,← Nat.centralBinom_eq_two_mul_choose]
  exact_mod_cast Nat.four_pow_le_two_mul_add_one_mul_centralBinom n

private theorem bad_ratio {L n H : ℕ} (hl : L = 2*n) (hp : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ((bad L H δ).card : ℝ) ≤
      (4*(H+4:ℝ)^2 * (L:ℝ)^6 * exp (-(δ^2/2)*L)) * dimR n := by
  have ho : (1:ℝ) ≤ L := by exact_mod_cast hp
  have hl' : (L:ℝ)+1 ≤ 2*L := by linarith
  have hs : (slots L H:ℝ) ≤ (H+4:ℝ) * (L:ℝ)^2 := by
    unfold slots
    push_cast
    nlinarith only [ho]
  have hd : (2:ℝ)^L ≤ 2*L*dimR n := by
    apply (show (2:ℝ)^L ≤ (L+1:ℝ)*dimR n from hl.symm ▸ central n).trans
    exact mul_le_mul_of_nonneg_right hl' (by unfold dimR; positivity)
  refine (bad_card _ _ hδ).trans ?_
  calc
    _ ≤ (2*(L:ℝ)) * (2*L*dimR n * exp (-(δ^2/2)*L)) * ((H+4:ℝ)*(L:ℝ)^2)^2 := by
      gcongr
      unfold dimR
      positivity
    _ = _ := by ring

theorem few_bad (H : ℕ) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((bad (2*n) H δ).card : ℝ) ≤ ε * dimR n := by
  have hl : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp
      (tendsto_atTop_mono (f := id) (fun n => by change n ≤ 2*n; omega) tendsto_id)
  have he := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((6:ℕ):ℝ) (δ^2/2)
    (by positivity)).comp hl).const_mul (4*(H+4:ℝ)^2)
  simp only [Function.comp_def,Real.rpow_natCast,← mul_assoc,mul_zero] at he
  filter_upwards [he.eventually_le_const hε,eventually_gt_atTop 0] with n hn hn'
  exact (bad_ratio (H := H) rfl (by omega) hδ).trans
    (mul_le_mul_of_nonneg_right hn (by unfold dimR; positivity))

end XXZ.Step42.Shape

/-! Equation (7) of Step 42. The set of entries in each column of
a semistandard Young tableau has size equal to the column height.
No other restriction on the entries is needed for a lower bound. -/

namespace XXZ.Step42.Shape

variable {L a : ℕ} {s : Finset (Fin L)}

/-- Ascending row lengths, numbered from zero. -/
def width (s : Finset (Fin L)) (i : ℕ) :=
  if hi : i < s.card then (s.orderEmbOfFin rfl ⟨i,hi⟩).val - i else 0

def shortest (s : Finset (Fin L)) (r : ℕ) := ∑ i ∈ range r, width s i

theorem width_mono {i k : ℕ} (hik : i ≤ k) (hk : k < s.card) :
    width s i ≤ width s k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    apply (ih (by omega)).trans
    have ht : (s.orderEmbOfFin rfl ⟨k,by omega⟩).val <
        (s.orderEmbOfFin rfl ⟨k+1,hk⟩).val :=
      (s.orderEmbOfFin rfl).strictMono (by simp)
    rw [width,dite_eq_left (by omega),width,dite_eq_left hk]
    omega

theorem width_lower {δ : ℝ} (hs : s ∉ exceptional L δ) {i : ℕ} (hi : i < s.card) :
    (i:ℝ)+1 - δ*L ≤ width s i := by
  let e := s.orderEmbOfFin rfl
  let j : Fin s.card := ⟨i,hi⟩
  let k := (e j).val + 1
  have hc : i+1 ≤ (s.filter fun t => t.val < k).card := by
    rw [show i+1 = (Iic j).card by simp [j]]
    apply card_le_card_of_injOn e _ e.injective.injOn
    intro t ht
    exact mem_filter.mpr ⟨orderEmbOfFin_mem _ _ t,Nat.lt_succ_of_le
      (show (e t).val ≤ (e j).val from e.monotone (mem_Iic.mp ht))⟩
  have he := (mul_le_mul_of_nonneg_left
    (show (↑(i+1:ℕ):ℝ) ≤ _ from Nat.cast_le.mpr hc)
    (by norm_num : (0:ℝ) ≤ 2)).trans (good_prefix hs (show k ≤ L from (e j).isLt))
  have hl : (k:ℝ) ≤ width s i + (i:ℝ) + 1 := by
    exact_mod_cast (show k ≤ width s i + i + 1 by
      rw [width,dite_eq_left hi]
      change (e j).val + 1 ≤ (e j).val - i + i + 1
      omega)
  push_cast at he
  linarith

theorem shortest_lower {δ : ℝ} (hδ : 0 ≤ δ) (hs : s ∉ exceptional L δ)
    {r : ℕ} (hr : r ≤ s.card) :
    (r:ℝ)^2 / 2 - δ * L^2 ≤ shortest s r := by
  have ha : (r:ℝ) ≤ L := by
    exact_mod_cast hr.trans (by simpa using s.card_le_univ)
  have hb : (r:ℝ)^2 / 2 - r*(δ*L) ≤ shortest s r := by
    induction r with
    | zero => simp [shortest]
    | succ r ih =>
      have hrL : r+1 ≤ L := by exact_mod_cast ha
      have hi := ih (by omega) (by exact_mod_cast (show r ≤ L by omega))
      rw [shortest,sum_range_succ,Nat.cast_add,Nat.cast_add,Nat.cast_one]
      unfold shortest at hi
      linarith only [hi,width_lower hs (show r < s.card from hr)]
  have he := mul_le_mul_of_nonneg_right ha (show 0 ≤ δ*L by positivity)
  linarith only [hb,he]

def tall (s : Finset (Fin L)) (j : Fin L) :=
  (range s.card).filter fun i => j.val < width s i

/-- Each T j is the set of entries in column j. In the application
the number a of different available labels equals the number of rows. -/
structure Fills (s : Finset (Fin L)) (T : Fin L → Finset (Fin a)) : Prop where
  rows : s.card = a
  size : ∀ j, (T j).card = (tall s j).card

def count (T : Fin L → Finset (Fin a)) (x : Fin a) : ℕ :=
  ∑ j, if x ∈ T j then 1 else 0

variable {T : Fin L → Finset (Fin a)}

theorem Fills.one_column (h : Fills s T) (A : Finset (Fin a)) (j : Fin L) :
    ((range A.card).filter fun i => j.val < width s i).card ≤ (A ∩ T j).card := by
  let U := (range A.card).filter fun i => j.val < width s i
  have hr : A.card ≤ s.card := by rw [h.rows]; simpa using A.card_le_univ
  by_cases hu : U.Nonempty
  · obtain ⟨i,hi⟩ := hu
    obtain ⟨hi,hij⟩ := mem_filter.mp hi
    rw [mem_range] at hi
    have hd : Disjoint U (Ico A.card s.card) := by
      refine disjoint_left.mpr fun x hx hx' => ?_
      exact (not_le.mpr (mem_range.mp (mem_filter.mp hx).1)) (mem_Ico.mp hx').1
    have hsub : U ∪ Ico A.card s.card ⊆ tall s j := by
      intro k hk
      rcases mem_union.mp hk with hk|hk
      · obtain ⟨hk,hj⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr ((mem_range.mp hk).trans_le hr),hj⟩
      obtain ⟨hk,hl⟩ := mem_Ico.mp hk
      exact mem_filter.mpr ⟨mem_range.mpr hl,hij.trans_le (width_mono (by omega) hl)⟩
    have he := card_le_card hsub
    rw [card_union_of_disjoint hd,Nat.card_Ico,← h.size j] at he
    have hcap : (A ∪ T j).card ≤ a := by simpa using (A ∪ T j).card_le_univ
    have hadd := card_union_add_card_inter A (T j)
    change U.card ≤ _
    have := h.rows
    omega
  exact le_of_eq_of_le (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hu)) (Nat.zero_le _)

private theorem width_sum (s : Finset (Fin L)) (i : ℕ) :
    width s i = ∑ j : Fin L, if j.val < width s i then 1 else 0 := by
  have hle : width s i ≤ L := by
    unfold width
    split <;> omega
  have he : (range L).filter (· < width s i) = range (width s i) := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [Fin.sum_univ_eq_sum_range (fun j => if j < width s i then 1 else (0:ℕ)),
    sum_boole,he,card_range]
  simp

theorem Fills.area (h : Fills s T) (A : Finset (Fin a)) :
    shortest s A.card ≤ ∑ x ∈ A, count T x := by
  unfold shortest count
  conv_lhs => arg 2; ext i; rw [width_sum]
  rw [sum_comm,sum_comm (s := A)]
  refine sum_le_sum fun j _ => ?_
  have he : A.filter (· ∈ T j) = A ∩ T j := by ext; simp
  rw [sum_boole,sum_boole,he]
  simpa using h.one_column A j

/-- A finite form of the integral over one layer in (7). For
u_i in [0,1], set c = ∑u_i. The set of exponents less than c
is bounded by the shortest rows. Completing the square gives
the same lower bound as integrating first and applying Jensen. -/
theorem Fills.weighted (h : Fills s T) {δ : ℝ} (hδ : 0 ≤ δ) (hs : s ∉ exceptional L δ)
    (u : Fin a → ℝ) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    (∑ i, u i)^2 / 2 - δ * L^2 ≤ ∑ i, (count T i:ℝ)*u i := by
  let c := ∑ i, u i
  let A := univ.filter fun i => (count T i:ℝ) < c
  have ha : A.card ≤ s.card := by rw [h.rows]; simpa using A.card_le_univ
  have hw : (A.card:ℝ)^2/2 - δ * L^2 ≤ ∑ i ∈ A, (count T i:ℝ) := by
    rw [← Nat.cast_sum]
    exact (shortest_lower hδ hs ha).trans (Nat.cast_le.mpr (h.area A))
  have hi (i : Fin a) : c * u i - (count T i:ℝ)*u i ≤
      if (count T i:ℝ) < c then c - count T i else 0 := by
    rw [← sub_mul]
    split
    · next hlt => exact mul_le_of_le_one_right (sub_nonneg.mpr hlt.le) (hu i).2
    · next hge => exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt hge)) (hu i).1
  have he := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_sub_distrib,← mul_sum,← sum_filter,sum_sub_distrib,sum_const,nsmul_eq_mul] at he
  change c*c - _ ≤ (A.card:ℝ)*c - ∑ i ∈ A, (count T i:ℝ) at he
  change c^2/2 - _ ≤ _
  linarith only [he,hw,sq_nonneg (c - A.card)]

end XXZ.Step42.Shape

/-! Step 42 (7). Average the lower bounds for every row, including
the area bound with r=a. This uses the exact mean a=L/2 and avoids
having to discard any rows before applying Jensen. -/

namespace XXZ.Step42.Shape

open Step33 Step22

/-- The H layers lie between heights 1 and H+1. The variable u w k i
is the contribution of root i of row w in layer k. -/
structure Profile (n H : ℕ) where
  a : Word n → ℕ
  le : ∀ w, a w ≤ 2*n
  total : (∑ w, (a w:ℝ)) = dimR n * n
  u : ∀ w, ℕ → Fin (a w) → ℝ
  interval : ∀ w k, k < H → ∀ i, u w k i ∈ Set.Icc (0:ℝ) 1
  mass : ∀ k < H, (∑ w, ∑ i, u w k i) = dimR n * (lengthR n * increment n k)

variable {n H : ℕ}

theorem card_word (n : ℕ) : (Fintype.card (Word n):ℝ) = dimR n := by
  exact congrArg (Nat.cast : ℕ → ℝ) (sector_card (2*n) n)

theorem cast_length (n : ℕ) : ((2*n:ℕ):ℝ) = lengthR n := by
  simp [lengthR]

namespace Profile
variable (p : Profile n H)

def rootCost (w : Word n) (i : Fin (p.a w)) : ℝ :=
  1 + ∑ k ∈ range H, p.u w k i

def rowCost (w : Word n) : ℝ :=
  ((p.a w:ℝ)^2 + ∑ k ∈ range H, (∑ i, p.u w k i)^2) / 2

theorem rootCost_nonneg (w : Word n) (i : Fin (p.a w)) : 0 ≤ p.rootCost w i :=
  add_nonneg zero_le_one (sum_nonneg fun k hk => (p.interval w k (mem_range.mp hk) i).1)

/-- Each column determines a collection of monomial exponents.
The bound survives addition with arbitrary bounded coefficients. -/
theorem cost {δ : ℝ} (hδ : 0 ≤ δ) {s : Finset (Fin (2*n))} (hs : s ∉ exceptional (2*n) δ)
    (w : Word n) {T : Fin (2*n) → Finset (Fin (p.a w))} (ht : Fills s T) :
    p.rowCost w - (H+1:ℝ)*δ*lengthR n^2 ≤
      ∑ i, (count T i:ℝ)*p.rootCost w i := by
  have ha := ht.weighted hδ hs (fun _ => 1) (by simp)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,cast_length] at ha
  have hu := sum_le_sum (s := range H) fun k hk =>
    ht.weighted hδ hs (p.u w k) (p.interval w k (mem_range.mp hk))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,sum_comm (s := range H)] at hu
  simp only [cast_length,← mul_sum,← sum_div] at hu
  simp only [rootCost,mul_add,mul_one,sum_add_distrib,rowCost]
  linarith only [ha,hu]

theorem row_upper (w : Word n) :
    p.rowCost w ≤ (H+1:ℝ)*lengthR n^2 := by
  have hw : (p.a w:ℝ) ≤ lengthR n := by
    rw [← cast_length]
    exact_mod_cast p.le w
  have hi (k : ℕ) (hk : k ∈ range H) :
      (∑ i, p.u w k i)^2 ≤ lengthR n^2 := by
    have hc := p.interval w k (mem_range.mp hk)
    have hp : 0 ≤ ∑ i, p.u w k i := sum_nonneg fun i _ => (hc i).1
    have hq : ∑ i, p.u w k i ≤ p.a w := by
      simpa using sum_le_sum (s := univ) fun i _ => (hc i).2
    exact pow_le_pow_left₀ hp (hq.trans hw) _
  have hs := sum_le_sum hi
  rw [sum_const,card_range,nsmul_eq_mul] at hs
  unfold rowCost
  have hd : 0 ≤ (H+1:ℝ)*lengthR n^2 := by positivity
  linarith only [hd,hs,pow_le_pow_left₀ (Nat.cast_nonneg _) hw 2]

private theorem mean_sq {x : Word n → ℝ} {c : ℝ} (he : ∑ w, x w = dimR n * c) :
    dimR n*c^2 ≤ ∑ w, x w^2 := by
  have h := sum_nonneg (s := univ) fun w _ => sq_nonneg (x w-c)
  simp only [sub_sq,sum_add_distrib,sum_sub_distrib,← sum_mul,← mul_sum,he,sum_const,
    card_univ,nsmul_eq_mul,card_word] at h
  linarith only [h]

theorem total_cost :
    (1/4 + (∑ k ∈ range H, increment n k ^ 2)) * scale n ≤ 2 * ∑ w, p.rowCost w := by
  have hb := mean_sq p.total
  have hl := sum_le_sum (s := range H) fun k hk => mean_sq (p.mass k (mem_range.mp hk))
  simp only [mul_pow,← mul_sum] at hl
  rw [sum_comm] at hl
  simp only [rowCost,← sum_div,sum_add_distrib]
  unfold scale lengthR
  unfold lengthR at hl
  linarith only [hb,hl]

end Profile

abbrev Tag (n H : ℕ) := Label (2*n) H ⊕ Word n

def rejected (n H : ℕ) (δ : ℝ) : Finset (Tag n H) :=
  (bad (2*n) H δ).image Sum.inl

theorem rejected_small (H : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ((rejected n H δ).card : ℝ) ≤ δ * dimR n := by
  filter_upwards [few_bad H hδ hδ] with n hn
  exact (Nat.cast_le.mpr card_image_le).trans hn

/-- Error and exceptional terms to subtract from the cost of row w
when the selected column is indexed by t. -/
def Profile.charge (p : Profile n H) (δ : ℝ) (w : Word n) (t : Tag n H) : ℝ :=
  p.rowCost w - (H+1:ℝ)*δ*lengthR n^2 -
    if t ∈ rejected n H δ then (H+1:ℝ)*lengthR n^2 else 0

def target (n H : ℕ) (ε : ℝ) : ℝ :=
  ((1/4 + (∑ i ∈ range H, increment n i ^ 2) - ε) * scale n) / 2

theorem Profile.permutation (p : Profile n H) (δ : ℝ) (σ : Equiv.Perm (Word n))
    (t : Word n → Tag n H) (ht : Function.Injective t)
    (he : ((rejected n H δ).card : ℝ) ≤ δ * dimR n) :
    target n H (4*(H+1:ℝ)*δ) ≤ ∑ w, p.charge δ (σ w) (t w) := by
  have hc : (univ.filter fun w => t w ∈ rejected n H δ).card ≤ (rejected n H δ).card :=
    card_le_card_of_injOn t (fun _ hx => (mem_filter.mp hx).2) ht.injOn
  have hu := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans he)
    (by positivity : 0 ≤ (H+1:ℝ)*lengthR n^2)
  simp only [charge,sum_sub_distrib,Equiv.sum_comp σ p.rowCost,← sum_filter,sum_const,
    card_univ,nsmul_eq_mul,card_word]
  have ha := p.total_cost
  unfold target scale
  unfold scale at ha
  linarith only [hu,ha]

end XXZ.Step42.Shape
