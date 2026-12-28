import Mathlib
import XXZ.Step33Local
import XXZ.EndpointSlope
import Mathlib.Order.Interval.Set.Infinite

/-! Follow both real half-axes on the normalization. Index each family of
arcs by its wall configuration at infinity. Interior points on different
arcs are distinct even at coincident energies. -/
noncomputable section
open Finset
namespace XXZ.Step33

abbrev Word (n : ℕ) := Sector (2*n) n
abbrev Ray (n : ℕ) := Bool × Word n
def dimR (n : ℕ) : ℝ := ((2*n).choose n : ℝ)

/-- Original unformalized input. The slopes include the derivative of the
scalar shift (L-1)z/2, so their values at infinity are wall numbers.
The finite exceptional set can include all constant slopes. -/
structure RealData (n : ℕ) (b : LocalFamily n) where
  Point : Type
  point : Ray n → ℝ → Point
  separate : ∀ i j t u, t ∈ Set.Ioo (0:ℝ) 1 → u ∈ Set.Ioo (0:ℝ) 1 →
    point i t = point j u → i = j
  slope : Ray n → ℝ → ℝ
  continuous : ∀ i, ContinuousOn (slope i) (Set.Icc 0 1)
  limit : ∀ i, slope i 1 = domainWallCount i.2
  exceptional : Finset ℝ
  divisor : ∀ s ∉ exceptional, ∃ Z : Finset Point, ∃ ord : Point → ℕ,
    (∀ i t, t ∈ Set.Ioo (0:ℝ) 1 → slope i t = s → point i t ∈ Z) ∧
    (∀ p ∈ Z, 1 ≤ ord p) ∧ (∑ p ∈ Z, ord p) = b.degree

variable {n : ℕ} {b : LocalFamily n}

def crossings (d : RealData n b) (s : ℝ) : Finset (Ray n) :=
  univ.filter fun i => d.slope i 0 < s ∧ s < (domainWallCount i.2 : ℝ)

theorem crossings_le_total (d : RealData n b) {s : ℝ} (hs : s ∉ d.exceptional) :
    (crossings d s).card ≤ weightedTotal n := by
  classical
  obtain ⟨Z,ord,mem,pos,eq⟩ := d.divisor s hs
  have hit (i : ↥(crossings d s)) :
      ∃ t ∈ Set.Ioo (0:ℝ) 1, d.slope i.val t = s := by
    apply intermediate_value_Ioo zero_le_one (d.continuous i.val)
    rw [d.limit]
    exact (mem_filter.mp i.property).2
  choose t ht he using hit
  have inj : Function.Injective (fun i => d.point i.val (t i)) := by
    intro i j h
    exact Subtype.ext (d.separate _ _ _ _ (ht i) (ht j) h)
  calc
    _ = (crossings d s).attach.card := card_attach.symm
    _ ≤ Z.card := card_le_card_of_injOn (fun i => d.point i.val (t i))
      (fun i _ => mem _ _ (ht i) (he i)) inj.injOn
    _ = ∑ _p ∈ Z, 1 := by simp
    _ ≤ ∑ p ∈ Z, ord p := sum_le_sum pos
    _ = b.degree := eq
    _ ≤ _ := b.degree_le_total

/-- The two histogram hypotheses only concern the actual word basis.
Symmetry implies the first. The second bounds the mass of one integer. -/
structure Walls (n : ℕ) (cap : ℝ) : Prop where
  half : dimR n ≤ 2 * ∑ w : Word n, if n ≤ domainWallCount w then (1:ℝ) else 0
  atom : ∀ k : ℕ, (∑ w : Word n, if domainWallCount w = k then (1:ℝ) else 0) ≤ cap

/-- With a threshold below n+m, only m wall values can be lost from
the upper half of the histogram. The bound works for m=0 as well. -/
theorem many_walls {cap : ℝ} (h : Walls n cap) (m : ℕ) {s : ℝ}
    (hs : s < (n:ℝ) + m) :
    dimR n ≤ (∑ i : Ray n, if s < (domainWallCount i.2 : ℝ) then (1:ℝ) else 0)
      + 2 * m * cap := by
  let bad (w : Word n) (j : ℕ) := if domainWallCount w = n+j then (1:ℝ) else 0
  have hb : (∑ w : Word n, ∑ j ∈ range m, bad w j) ≤ (m:ℝ)*cap := by
    rw [sum_comm]
    simpa [bad] using sum_le_sum (s := range m) (fun j _ => h.atom (n+j))
  have hi (w : Word n) :
      (if n ≤ domainWallCount w then (1:ℝ) else 0) ≤
      (if s < (domainWallCount w : ℝ) then (1:ℝ) else 0) + ∑ j ∈ range m, bad w j := by
    have nn (j : ℕ) : 0 ≤ bad w j := by unfold bad; split <;> norm_num
    have hn := sum_nonneg (s := range m) (fun j _ => nn j)
    split_ifs with h₁ h₂ h₂
    · linarith
    · have lt : domainWallCount w < n+m := by
        exact_mod_cast (show (domainWallCount w : ℝ) < (n:ℝ)+(m:ℝ) from
          lt_of_le_of_lt (le_of_not_gt h₂) hs)
      have hj : domainWallCount w - n ∈ range m := mem_range.mpr (by omega)
      have e : bad w (domainWallCount w - n) = 1 := if_pos (by omega)
      rw [zero_add,← e]
      exact single_le_sum (fun j _ => nn j) hj
    · linarith
    · linarith
  have hh := sum_le_sum (s := univ) (fun w _ => hi w)
  rw [sum_add_distrib] at hh
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  linarith [h.half]

/-- A second moment bound for the two copies of the free slopes together. -/
def Moment (d : RealData n b) (B : ℝ) : Prop :=
  (∑ i, (d.slope i 0 - n)^2) ≤ 2 * B * dimR n

theorem few_free (d : RealData n b) {B : ℝ} (h : Moment d B)
    {r s : ℝ} (hr : 0 < r) (hs : (n:ℝ)+r < s) :
    (∑ i : Ray n, if s < (domainWallCount i.2 : ℝ) then (1:ℝ) else 0) ≤
      ((crossings d s).card : ℝ) + 2 * B * dimR n / r^2 := by
  have hi (i : Ray n) :
      (if s < (domainWallCount i.2 : ℝ) then (1:ℝ) else 0) ≤
      (if d.slope i 0 < s ∧ s < (domainWallCount i.2 : ℝ) then (1:ℝ) else 0) +
        (d.slope i 0 - n)^2 / r^2 := by
    have nn : 0 ≤ (d.slope i 0 - n)^2 / r^2 := by positivity
    split_ifs with hw hc hc
    · linarith
    · have le : s ≤ d.slope i 0 := le_of_not_gt (fun lt => hc ⟨lt,hw⟩)
      rw [zero_add,le_div_iff₀ (by positivity : 0 < r^2),one_mul]
      exact pow_le_pow_left₀ hr.le (by linarith) _
    · linarith
    · linarith
  have hsum := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_add_distrib, sum_boole (R := ℝ) (fun i : Ray n =>
    d.slope i 0 < s ∧ s < (domainWallCount i.2 : ℝ)), ← sum_div] at hsum
  exact hsum.trans (add_le_add le_rfl (div_le_div_of_nonneg_right h (sq_nonneg r)))

/-- The finite-size estimate before optimizing the threshold. -/
theorem weighted_lower (d : RealData n b) {B cap : ℝ} (hm : Moment d B)
    (hw : Walls n cap) {r : ℝ} {m : ℕ} (hr : 0 < r) (hlt : r < m) :
    dimR n ≤ weightedTotal n + 2 * m * cap + 2 * B * dimR n / r^2 := by
  obtain ⟨s,⟨lo,hi⟩,hs⟩ := (Set.Ioo_infinite (show (n:ℝ) + r < (n:ℝ) + m by linarith)).exists_notMem_finset
    d.exceptional
  have hc : ((crossings d s).card : ℝ) ≤ weightedTotal n := by
    exact_mod_cast crossings_le_total d hs
  linarith [many_walls hw m hi, few_free d hm hr lo]

end XXZ.Step33

