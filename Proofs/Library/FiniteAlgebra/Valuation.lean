import Mathlib.Algebra.BigOperators.Module
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import XXZ.PhaseThreeWeightGram
import XXZ.PhaseThreeGreedyTop
import XXZ.PhaseThreeBounds
import XXZ.PhaseThreeNearGram
import XXZ.PhaseThreePrimitiveLift
import XXZ.PhaseThreeParameterPositive
section
-- PhaseThreeValuationSums

/-! Step 42 §3. Index 0 corresponds to the layer (1,2].
Only information about cumulative multiplicities is used. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42

def weight (k : ℕ) : ℝ := 1 / ((k+2:ℝ)*(k+3))
theorem weight_pos (k : ℕ) : 0 < weight k := by unfold weight; positivity
theorem weight_decreasing (k : ℕ) : weight (k+1) ≤ weight k := by
  unfold weight
  push_cast
  gcongr <;> linarith

theorem weight_sum (H : ℕ) :
    ∑ i ∈ range H, weight i = (H+1:ℝ)/(H+2)-1/2 := by
  induction H with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,ih,weight]
    push_cast
    field_simp
    ring

theorem weighted_nonneg (H : ℕ) (g : ℕ → ℝ)
    (hp : ∀ j ≤ H, 0 ≤ ∑ i ∈ range j, g i) :
    0 ≤ ∑ i ∈ range H, weight i * g i := by
  have h := sum_range_by_parts weight g H
  simp only [smul_eq_mul] at h
  rw [h]
  apply sub_nonneg.mpr
  refine le_trans ?_ (mul_nonneg (weight_pos _).le (hp H le_rfl))
  refine sum_nonpos fun j hj => mul_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (weight_decreasing j)) (hp _ ?_)
  rw [mem_range] at hj
  omega

theorem total_loss (x : ℕ → ℝ) (H : ℕ) {ε : ℝ} (he : 0 ≤ ε)
    (hp : ∀ j ≤ H, (j+1:ℝ)/(j+2)-1/2 - ε ≤ ∑ i ∈ range j, x i) :
    (∑ i ∈ range H, weight i ^ 2) - ε ≤ ∑ i ∈ range H, (x i)^2 := by
  have h := weighted_nonneg H (fun i => x i - weight i + ε) (by
    intro j hj
    simp only [sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,weight_sum]
    by_cases h : j = 0
    · simp [h]
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith only [hp j hj,le_mul_of_one_le_left he hj'])
  have hl : 0 ≤ ∑ i ∈ range H, (x i-weight i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  simp only [mul_add,mul_sub,←sq,sum_add_distrib,sum_sub_distrib] at h
  rw [←sum_mul,weight_sum] at h
  have hle : (H+1:ℝ)/(H+2)-1/2 ≤ 1/2 := by
    have := (div_le_one (show (0:ℝ) < H+2 by positivity)).mpr
      (show (H+1:ℝ) ≤ H+2 by linarith)
    linarith
  have hq : ∀ i, (x i-weight i)^2 = x i^2 - 2*(weight i*x i) + weight i^2 := by
    intro i;ring
  simp only [hq,sum_add_distrib,sum_sub_distrib,←mul_sum] at hl
  linarith only [hl,h,mul_le_mul_of_nonneg_right hle he]

theorem weights_sq (n : ℕ) :
    ∑ i ∈ range n, weight i ^ 2 =
      2*(∑ k ∈ range (n+2), (1:ℝ)/(k:ℝ)^2) - 13/4 +
        1/(n+2:ℝ)^2 + 2/(n+2:ℝ) := by
  induction n with
  | zero => norm_num [sum_range_succ]
  | succ n ih =>
    rw [sum_range_succ,ih,show n.succ+2=(n+2)+1 by omega,sum_range_succ _ (n+2),weight]
    push_cast
    rw [show (n+1:ℝ)+2=n+3 by ring]
    field_simp
    ring

theorem cutoff {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, π^2/3 - 13/4 - ε < ∑ i ∈ range H, weight i ^ 2 := by
  have t := hasSum_zeta_two.tendsto_sum_nat
  obtain ⟨H,h⟩ := ((t.comp (tendsto_add_atTop_nat 2)).eventually_const_lt
    (show π^2/6-ε/2 < π^2/6 by linarith)).exists
  refine ⟨H,?_⟩
  rw [weights_sq]
  change π^2/6-ε/2 < ∑ k ∈ range (H+2), (1:ℝ)/(k:ℝ)^2 at h
  linarith only [h,show (0:ℝ) < 1/(H+2:ℝ)^2 by positivity, show (0:ℝ) < 2/(H+2:ℝ) by positivity]

end XXZ.Step42

end
end
section
-- PhaseThreeValuationBounds

/-! Two limits taken in order. H is fixed before taking L to infinity.
The assumptions are the layer mass and the determinant estimate of
step42_degree (4)–(7), not estimates for differences of two lower bounds. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42

def Prefix (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ j : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    (j+1:ℝ)/(j+2)-1/2 - ε ≤ ∑ i ∈ range j, x n i

def Cost (x : ℕ → ℕ → ℝ) (v : ℕ → ℝ) : Prop :=
  ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    v n ≤ 1/4 - (∑ i ∈ range H, x n i^2) + ε

theorem Prefix.at_cutoff {x : ℕ → ℕ → ℝ} (p : Prefix x)
    (H : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, (∑ i ∈ range H, weight i ^ 2) - ε ≤ ∑ i ∈ range H, x n i^2 := by
  have he' : ∀ᶠ n in atTop, ∀ j ∈ range (H+1),
      (j+1:ℝ)/(j+2)-1/2 - ε ≤ ∑ i ∈ range j, x n i := by
    rw [eventually_all_finset]
    exact fun j _ => p j ε he
  filter_upwards [he'] with n hn
  exact total_loss _ _ he.le (fun j hj => hn j (mem_range.mpr (by omega)))

theorem Cost.bound {x : ℕ → ℕ → ℝ} {v : ℕ → ℝ} (c : Cost x v) (p : Prefix x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, v n ≤ 7/2 - π^2/3 + ε := by
  have he' : 0 < ε/3 := by positivity
  obtain ⟨H,h⟩ := cutoff he'
  filter_upwards [c H _ he',p.at_cutoff H he'] with n hn hp
  linarith

theorem Cost.two_ninths {x : ℕ → ℕ → ℝ} {v : ℕ → ℝ} (c : Cost x v) (p : Prefix x)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, v n ≤ 2/9 + ε := by
  have he' : 0 < ε/2 := by positivity
  filter_upwards [c 1 _ he',p.at_cutoff 1 he'] with n hn hp
  norm_num [weight] at hp hn
  linarith

end XXZ.Step42

end
end
section
-- PhaseThreeValuationGram


/-! Step 42 (5). Use the same greedy family as in PhaseThreeHalf.
This time keep the full order at q=0 of its polynomial Gram determinant. -/
noncomputable section
open Polynomial Matrix Finset
namespace XXZ.Step37
open Step33 Reduce Reduce.Greedy Arithmetic.Near Step61.Fixed.Comparison

def twiceWeight {n : ℕ} (l : WordIndex n → List ℕ) :=
  2 * ∑ i, (l i).sum

structure Allowed (n : ℕ) (l : WordIndex n → List ℕ) : Prop where
  nonzero : integralGram l ≠ 0
  cost : 2 * twiceWeight l ≤ (2*n).choose n * (2*n * (2*n-1))
  length : ∀ i, (l i).length ≤ 2*n

theorem choose_allowed (n : ℕ) (hn : 2 ≤ n) : ∃ l, Allowed n l := by
  let η := (1:ℝ)
  have hp : 0 < η := by norm_num [η]
  let x := 2*Complex.cosh (η:ℂ)
  have hd := specialized_rank_of_physical hp (paired_physical n hp)
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_cosh] at hd
  obtain ⟨B,hi,he⟩ := exists_inversion (2*n) n hp
  have hm : Matches n η B := he
  have R : Rules (2*n) x B :=
    ⟨hi,hm.first hp (by omega),hm.last hp,fun i hi j hj =>
      commute_shortSpan (hm.commute hp) (mem_shortSpan_forwardCoeff x B hi)
        (mem_shortSpan_forwardCoeff x B hj)⟩
  have hlo := R.lower
  rw [hm.coeff_eq hp] at hlo
  let S := good (2*n) B
  let A := fun k => (transferCoeff n k).map (eval₂RingHom (algebraMap ℚ ℂ) x)
  let y (s : ↥S) := word A (indices s.val)
  have hlin : LinearIndependent ℂ y := by
    have h := chosen_independent (2*n) B x
    unfold x at h
    rw [hm.coeff_eq hp] at h
    exact h
  have hspan : Submodule.span ℂ (Set.range y) ≤ (fcAlgebra n x).toSubmodule := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨s,rfl⟩
    suffices ∀ l, word A l ∈ fcAlgebra n x from this (indices s.val)
    intro l
    induction l with
    | nil => exact Subalgebra.one_mem _
    | cons i l ih =>
      rw [word_cons]
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) ih
  have hcard : S.card = (2*n).choose n := by
    refine le_antisymm ?_ (hd.trans hlo)
    have ht := (Submodule.finrank_mono hspan).trans ((fc_specialization_le n x).trans
      (joint_finrank_le n))
    rw [finrank_span_eq_card hlin,Fintype.card_coe] at ht
    exact ht
  have ho : (orderBasis n).1 = (2*n).choose n := by
    simpa only [Fintype.card_fin,Word,sector_card] using rb_card n (fullRank_all n)
  let e : Fin (orderBasis n).1 ≃ ↥S :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hcard,ho])
  let l (j : Fin (orderBasis n).1) := indices (e j).val
  have hw (j : Fin (orderBasis n).1) : (l j).sum = valence (e j).val := by
    have eq := List.sum_toFinset (fun i : ℕ => i) ((e j).val.sort_nodup (· ≤ ·))
    simpa [l,indices,valence] using eq.symm

  refine ⟨l,?_,?_,?_⟩
  · let A' : WordIndex n → order n := fun j => ⟨_,Upper.product_mem n (l j)⟩
    let φ := eval₂RingHom (algebraMap ℚ ℂ) x
    have hli : LinearIndependent ℂ (fun j => (A' j).val.map φ) := by
      simpa only [A',Upper.product_eval] using! (hlin.comp e e.injective)
    have hd' := Upper.transition_ne (orderBasis n).2 A' φ hli
    intro hz
    have h := integralGram_map l
    rw [hz, Polynomial.map_zero] at h
    change 0 = traceGram (fun i => (A' i).val) at h
    rw [grm_traceGram_family (jointAlgebra n) (orderBasis n).2 A'] at h
    exact mul_ne_zero (pow_ne_zero _ hd') (grm_tracePoly_ne_zero n (coeffCommute_all n)) h.symm
  · unfold twiceWeight
    simp_rw [hw]
    rw [Equiv.sum_comp e (fun s => valence s.val)]
    have hg := R.valence_bound
    change 4 * ∑ s : ↥S, valence s.val ≤ S.card * _ at hg
    rw [hcard] at hg
    rwa [← mul_assoc]
  · intro i
    simp only [l,indices,Finset.length_sort]
    exact (card_le_card ((mem_good _).mp (show (e i).val ∈ good (2*n) B from
      (e i).property)).1).trans (card_range _).le

def gramLoss {n : ℕ} (l : WordIndex n → List ℕ) : ℕ :=
  (Step61.Fixed.Comparison.lift (twiceWeight l) (integralGram l)).natTrailingDegree

theorem Allowed.degree {n : ℕ} {l : WordIndex n → List ℕ} (h : Allowed n l) :
    2 * (M n + gramLoss l) ≤ (2*n).choose n * (2*n * (2*n-1)) := by
  have hm : M n ≤ (integralGram l).natDegree := by
    rw [←Arithmetic.xxzPoly_degree]
    exact natDegree_le_of_dvd (xxzPoly_dvd_gram l) h.nonzero
  have hw : (integralGram l).natDegree ≤ twiceWeight l := by
    rw [← Polynomial.natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ)
      (by exact Int.cast_injective),integralGram_map]
    exact Upper.gram_degree_sum _ _ fun i => Upper.product_degree_sum n (l i)
  have hp : gramLoss l ≤ twiceWeight l - (integralGram l).natDegree := by
    apply natTrailingDegree_le_of_ne_zero
    rw [lift_coeff hw]
    exact leadingCoeff_ne_zero.mpr h.nonzero
  exact (Nat.mul_le_mul_left 2 (show M n + gramLoss l ≤ twiceWeight l by omega)).trans h.cost

end XXZ.Step37
end
end
section
-- PhaseThreeValuationLoss

/-! Connect the actual Gram determinant at infinity with the
last step of the cumulative bound. At this stage the large-L shape
and layer estimates remain explicit assumptions. -/
noncomputable section
open Finset Filter Real
open scoped Topology
namespace XXZ.Step42

open Step37 Step33 Step22 Step61.Fixed Arithmetic Arithmetic.Near

def scale (n : ℕ) := dimR n * lengthR n ^ 2

def normDegree (n : ℕ) := (M n:ℝ) / scale n

def Loss (x : ℕ → ℕ → ℝ) : Prop :=
  ∀ H : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ l : WordIndex n → List ℕ, Allowed n l →
    (1/4 + (∑ i ∈ range H, x n i^2) - ε) * scale n ≤ (gramLoss l:ℝ)

theorem scale_pos {n : ℕ} (hn : 2 ≤ n) : 0 < scale n := by
  have hd : 0 < dimR n := states_pos _
  unfold scale lengthR; positivity

theorem upper_loss {n : ℕ} {l : WordIndex n → List ℕ} (h : Allowed n l) :
    (M n:ℝ) + gramLoss l ≤ scale n / 2 := by
  have ha : 2 * (M n + gramLoss l) ≤ (2*n).choose n * (2*n * (2*n)) :=
    h.degree.trans (by gcongr; omega)
  have hb : 2 * ((M n:ℝ)+gramLoss l) ≤ dimR n * (2*(n:ℝ)*(2*n)) := by
    unfold dimR; exact_mod_cast ha
  unfold scale lengthR
  linarith

theorem Loss.cost {x : ℕ → ℕ → ℝ} (l : Loss x) : Cost x normDegree := by
  intro H ε he
  filter_upwards [l H _ he,eventually_ge_atTop 2] with n h hn
  obtain ⟨a,ha⟩ := choose_allowed n hn
  rw [normDegree,div_le_iff₀ (scale_pos hn)]
  linarith only [h a ha, upper_loss ha]

theorem Loss.degree {x : ℕ → ℕ → ℝ} (l : Loss x) (p : Prefix x) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, (M n:ℝ) ≤ (C_M+ε)*dimR n*n^2 := by
  filter_upwards [l.cost.bound p (show 0 < ε/4 by positivity),
    eventually_ge_atTop 2] with n h hn
  rw [normDegree,div_le_iff₀ (scale_pos hn),scale,lengthR] at h
  unfold C_M
  linarith only [h]

theorem Loss.angle {x : ℕ → ℕ → ℝ} (l : Loss x) (p : Prefix x) :
    ∀ᶠ n in atTop, ∀ s : ℕ, 3 ≤ s →
      0.00000000075 ≤ angleValue (xxzPoly n) s / (↑(s-1:ℕ):ℝ) :=
  Uniform.sharp_of_degree (l.degree p)

end XXZ.Step42

end
end
