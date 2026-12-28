import AnnalsGibbs.ClaudeTBAGapD
import Mathlib.MeasureTheory.Integral.Prod

/-!
The exceptional sets of an infinite table (Section 5.1, 09_segments.tex).  ED, EU, EV are the limits of (rL)⁻¹ log|Z_ij| at
the lengths D_r, u_r and v_r.  Suppose that for almost every (x,y) at most one of the two children of the segment of length D_r
has E ≠ 0, and that E ≠ 0 for a child implies E ≠ 0 for the segment.  Let a_r be the area of the sets where E ≠ 0 at the lengths
u_r and v_r, with x in a bounded set B.  On each half of |y| < πc_r the offsets of the two children are translations of y, and
together they cover |y'| < πc_r and πd_r < |y''| < πA_r.  Hence a_r ≤ a_{r+1}.  Since a_r ≤ 4π|B|A_r and A_r → 0, all these sets
have measure zero, which is (5.3).
-/

set_option linter.unusedSectionVars false

noncomputable section
open MeasureTheory Set Filter
open scoped Topology Real ENNReal

namespace XXZ.AnnalsGibbs.TBA.Ang
open Axis Lim Plane Smooth Seg

variable {α : ℝ} {H : ℕ → ℝ → ℝ} {V : ℝ → ℝ → ℝ}

namespace Exc

/-! ### Measurability in (x,y) -/

/-- The transform is continuous for integrable f and zero otherwise. -/
theorem ft_meas (f : ℝ → ℝ) : Measurable (ft f) := by
  by_cases hf : Integrable f
  · exact (ft_cont hf).measurable
  · have e : ft f = fun _ => 0 := funext fun k => integral_undef fun h => hf (by
      refine (osc_bdd h k).re.congr (Eventually.of_forall fun w => ?_)
      have e1 : Complex.exp (k * w * Complex.I) * f w * Complex.exp (-(w * k * Complex.I)) = (f w : ℂ) := by
        rw [mul_right_comm, ← Complex.exp_add, show (k * w * Complex.I + -(w * k * Complex.I) : ℂ) = 0 by ring,
          Complex.exp_zero, one_mul]
      change (Complex.exp (k * w * Complex.I) * f w * Complex.exp (-(w * k * Complex.I))).re = f w
      rw [e1, Complex.ofReal_re])
    rw [e]; exact measurable_const

theorem Sh_meas (c : ℝ) : Measurable fun κ => ((Sh c κ : ℝ) : ℂ) := by
  refine Complex.measurable_ofReal.comp ?_
  unfold Sh
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

theorem Ch_meas (c : ℝ) : Measurable fun κ => ((Ch c κ : ℝ) : ℂ) := by unfold Ch; fun_prop

theorem hh_meas (H : ℕ → ℝ → ℝ) (j : ℕ) : Measurable fun κ => hh H κ j := by
  unfold hh
  split_ifs
  · exact measurable_const
  · exact ft_meas _

theorem XDh_meas (α : ℝ) (H : ℕ → ℝ → ℝ) (r : ℕ) : Measurable (XDh α H r) := by
  have hF := hh_meas H
  have hR : Measurable fun κ => Rb α κ (hh H κ) r := by
    unfold Rb
    refine ((Sh_meas α).div (Ch_meas α)).sub (Finset.measurable_fun_sum _ fun i _ => ?_)
    split_ifs
    · exact (measurable_const.mul (hF i)).div ((Ch_meas _).mul (Ch_meas _))
    · exact measurable_const
  unfold XDh XD fD
  exact (((Ch_meas _).mul hR).sub ((measurable_const.mul (hF r)).div (Ch_meas _))).add (measurable_const.mul (Sh_meas _))

theorem XUV_meas (α : ℝ) (H : ℕ → ℝ → ℝ) :
    ∀ r : ℕ, 1 ≤ r → Measurable (XUh α H r) ∧ Measurable (XVh α H r)
  | 0 => fun h => absurd h (by norm_num)
  | 1 => fun _ => by
    have e1 : XUh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).1
    have e2 : XVh α H 1 = fun _ => 0 := funext fun κ => (X_one κ _).2
    rw [e1, e2]
    exact ⟨measurable_const, measurable_const⟩
  | r+2 => fun _ => by
    have h1 : 1 ≤ r+1 := by omega
    have ih := XUV_meas α H (r+1) h1
    have hD := XDh_meas α H (r+1)
    by_cases hs : (row α (r+1)).d < (row α (r+1)).c
    · obtain ⟨-, -, ⟨e1, e2⟩, -⟩ := nxt_sw (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2]; exact ⟨ih.2, hD⟩
    · obtain ⟨-, -, ⟨e1, e2⟩, -⟩ := nxt_not (H := H) (V := fun _ => 0) h1 hs
      rw [e1, e2]; exact ⟨hD, ih.2⟩

theorem shc_meas2 : Measurable fun q : ℝ × ℝ => shc q.1 q.2 := by
  unfold shc
  exact Measurable.ite (measurable_snd (measurableSet_singleton 0)) measurable_fst (by fun_prop)

theorem Jf_meas {Φ : ℝ → ℂ} (h : Measurable Φ) : Measurable fun p : ℝ × ℝ => Jf Φ p.1 p.2 := by
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => shc q.1.2 q.2 :=
    shc_meas2.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2))
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => Φ q.2 := h.comp measurable_snd
  have h3 : Measurable fun q : (ℝ × ℝ) × ℝ =>
      ((π * shc q.1.2 q.2 : ℝ) : ℂ) * Φ q.2 * Complex.exp (-(q.2 * q.1.1 * Complex.I)) := by fun_prop
  exact Complex.measurable_re.comp (h3.stronglyMeasurable.integral_prod_right'.measurable.const_mul _)

/-- ED, EU and EV are of this form. -/
theorem E_meas (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2) {Φ : ℝ → ℂ} (h : Measurable Φ) (a b : ℝ) :
    Measurable fun p : ℝ × ℝ => Jf Φ p.1 p.2 - (V p.1 (p.2 - a - b) - V p.1 (p.2 + a + b)) :=
  (Jf_meas h).sub ((hV.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 - a - b))).sub
    (hV.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 + a + b))))

theorem E_meas' (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2) {Φ : ℝ → ℂ} (h : Measurable Φ) (a b : ℝ) :
    Measurable fun p : ℝ × ℝ => Jf Φ p.1 p.2 - (V p.1 (p.2 + a - b) - V p.1 (p.2 - a + b)) :=
  (Jf_meas h).sub ((hV.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 + a - b))).sub
    (hV.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 - a + b))))

/-! ### A segment and its two children -/

/-- The part x ∈ B, |y| < R of the set where f ≠ 0. -/
def exc (B : Set ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ B ∧ |p.2| < R ∧ f p.1 p.2 ≠ 0}

variable {B : Set ℝ}

theorem exc_meas (hB : MeasurableSet B) {f : ℝ → ℝ → ℝ} (hf : Measurable fun p : ℝ × ℝ => f p.1 p.2) (R : ℝ) :
    MeasurableSet (exc B f R) :=
  (measurable_fst hB).inter ((measurableSet_lt (by fun_prop) measurable_const : MeasurableSet {p : ℝ × ℝ | |p.2| < R}).inter
    (hf (measurableSet_singleton 0).compl))

theorem exc_le (B : Set ℝ) (f : ℝ → ℝ → ℝ) (R : ℝ) : volume (exc B f R) ≤ volume B * ENNReal.ofReal (2 * R) := by
  have h : exc B f R ⊆ B ×ˢ Ioo (-R) R := fun p hp => ⟨hp.1, abs_lt.1 hp.2.1⟩
  refine (measure_mono h).trans (le_of_eq ?_)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_neg_eq_add, two_mul]

theorem vol_shift {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (t : ℝ) :
    volume {p : ℝ × ℝ | (p.1, p.2 - t) ∈ S} = volume S := by
  rw [Measure.volume_eq_prod]
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (measurePreserving_sub_right (volume : Measure ℝ) t)).measure_preimage hS.nullMeasurableSet

/-- Two almost disjoint parts of D. -/
theorem add_le_vol {S W D : Set (ℝ × ℝ)} (hW : MeasurableSet W)
    (h : ∀ᵐ p : ℝ × ℝ, (p ∈ S → p ∈ D ∧ p ∉ W) ∧ (p ∈ W → p ∈ D)) : volume S + volume W ≤ volume D := by
  have h1 : AEDisjoint volume S W := by
    rw [AEDisjoint, measure_eq_zero_iff_ae_notMem]
    filter_upwards [h] with p hp hq
    exact (hp.1 hq.1).2 hq.2
  rw [← measure_union₀ hW.nullMeasurableSet h1]
  refine measure_mono_ae ?_
  filter_upwards [h] with p hp hq
  exact hq.elim (fun h => (hp.1 h).1) hp.2

/-- The translation y ↦ y - sA with s = ±1 maps 0 < sy < c onto A - c < -sy' < A. -/
theorem shift_mem {s y c A : ℝ} (hs : s = 1 ∨ s = -1) (h1 : |y - s * A| < A) (h2 : s * (y - s * A) < -(A - c)) :
    0 < s * y ∧ |y| < c := by
  rw [abs_lt] at h1 ⊢
  rcases hs with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The strip |y| < A up to a null set: the inner part |y| < A - c and the two outer parts. -/
theorem outer (B : Set ℝ) (f : ℝ → ℝ → ℝ) (A c : ℝ) : volume (exc B f A) ≤ volume (exc B f (A - c)) +
    (volume (exc B f A ∩ {p | 1 * p.2 < -(A - c)}) + volume (exc B f A ∩ {p | -1 * p.2 < -(A - c)})) := by
  have h0 : ∀ a : ℝ, ∀ᵐ p : ℝ × ℝ, p.2 ≠ a := fun a => Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume a)
  refine (measure_mono_ae ?_).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _)))
  filter_upwards [h0 (A - c), h0 (-(A - c))] with p h1 h2 hq
  by_cases h3 : |p.2| < A - c
  · exact Or.inl ⟨hq.1, h3, hq.2.2⟩
  rcases le_abs.1 (not_lt.1 h3) with h4 | h4
  · have h5 := lt_of_le_of_ne h4 h1.symm
    exact Or.inr (Or.inr ⟨hq, show -1 * p.2 < -(A - c) by linarith⟩)
  · have h5 := lt_of_le_of_ne (show p.2 ≤ -(A - c) by linarith) h2
    exact Or.inr (Or.inl ⟨hq, show 1 * p.2 < -(A - c) by linarith⟩)

variable {fU fV fD : ℝ → ℝ → ℝ} {A c : ℝ}

/-- For almost every (x,y) with 0 < sy < c the two children have the offsets y - sc and y - sA; at most one of them is
exceptional, and none if (x,y) is not. -/
def Fam (fU fV fD : ℝ → ℝ → ℝ) (A c s : ℝ) : Prop := ∀ᵐ p : ℝ × ℝ, 0 < s * p.2 → |p.2| < c →
  (fU p.1 (p.2 - s * c) = 0 ∨ fV p.1 (p.2 - s * A) = 0) ∧
    (fD p.1 p.2 = 0 → fU p.1 (p.2 - s * c) = 0 ∧ fV p.1 (p.2 - s * A) = 0)

/-- One half of the strip |y| < c. -/
theorem half_le (hB : MeasurableSet B) (mU : Measurable fun p : ℝ × ℝ => fU p.1 p.2)
    (mV : Measurable fun p : ℝ × ℝ => fV p.1 p.2) {s : ℝ} (hs : s = 1 ∨ s = -1) (h : Fam fU fV fD A c s) :
    volume (exc B fU c ∩ {p | s * p.2 < -(c - c)}) + volume (exc B fV A ∩ {p | s * p.2 < -(A - c)}) ≤
      volume (exc B fD c ∩ {p | 0 < s * p.2}) := by
  have mN : ∀ a : ℝ, MeasurableSet {p : ℝ × ℝ | s * p.2 < a} := fun a => measurableSet_lt (by fun_prop) measurable_const
  have eV := (exc_meas hB mV A).inter (mN (-(A - c)))
  rw [← vol_shift ((exc_meas hB mU c).inter (mN _)) (s * c), ← vol_shift eV (s * A)]
  refine add_le_vol ((by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, p.2 - s * A)) eV) ?_
  filter_upwards [h] with p hp
  refine ⟨fun ⟨⟨q1, q2, q3⟩, q4⟩ => ?_, fun ⟨⟨q1, q2, q3⟩, q4⟩ => ?_⟩ <;> obtain ⟨q5, q6⟩ := shift_mem hs q2 q4 <;>
    obtain ⟨j1, j2⟩ := hp q5 q6
  · exact ⟨⟨⟨q1, q6, fun e => q3 (j2 e).1⟩, q5⟩, fun hw => hw.1.2.2 (j1.resolve_left q3)⟩
  · exact ⟨⟨q1, q6, fun e => q3 (j2 e).2⟩, q5⟩

/-- The exceptional sets of the children against those of the segment. -/
theorem kids_le (hB : MeasurableSet B) (mU : Measurable fun p : ℝ × ℝ => fU p.1 p.2)
    (mV : Measurable fun p : ℝ × ℝ => fV p.1 p.2) (mD : Measurable fun p : ℝ × ℝ => fD p.1 p.2)
    (h : ∀ s : ℝ, s = 1 ∨ s = -1 → Fam fU fV fD A c s) :
    volume (exc B fU c) + volume (exc B fV A) ≤ volume (exc B fD c) + volume (exc B fV (A - c)) := by
  have e : exc B fU (c - c) = ∅ := eq_empty_of_forall_notMem fun p hp => by
    have h1 := hp.2.1
    rw [sub_self] at h1; exact absurd (abs_nonneg p.2) (not_le.2 h1)
  have u1 := outer B fU c c
  rw [e, measure_empty, zero_add] at u1
  have p1 := half_le hB mU mV (Or.inl rfl) (h 1 (Or.inl rfl))
  have p2 := half_le hB mU mV (Or.inr rfl) (h (-1) (Or.inr rfl))
  have p3 := add_le_vol (S := exc B fD c ∩ {p | 0 < 1 * p.2}) (D := exc B fD c)
    ((exc_meas hB mD c).inter (measurableSet_lt measurable_const (by fun_prop) : MeasurableSet {p : ℝ × ℝ | 0 < -1 * p.2}))
    (Eventually.of_forall fun p => ⟨fun ⟨h1, h2⟩ => ⟨h1, fun ⟨_, h3⟩ => by
      rw [mem_ofPred_eq] at h2 h3; linarith⟩, fun h1 => h1.1⟩)
  refine (add_le_add u1 (outer B fV A c)).trans (le_trans (le_of_eq ?_) (add_le_add ((add_le_add p1 p2).trans p3) le_rfl))
  ring

/-! ### The areas of the exceptional sets -/

/-- a_r, the area of the exceptional sets at the lengths u_r and v_r. -/
def area (α : ℝ) (H : ℕ → ℝ → ℝ) (V : ℝ → ℝ → ℝ) (B : Set ℝ) (r : ℕ) : ℝ≥0∞ :=
  volume (exc B (fun x => EU α H (V x) r x) (π * (row α r).c)) +
    volume (exc B (fun x => EV α H (V x) r x) (π * (row α r).A))

/-- The lengths u_{r+1}, v_{r+1} are D_r and v_r, in one of the two orders. -/
theorem area_succ (B : Set ℝ) {r : ℕ} (h1 : 1 ≤ r) : area α H V B (r+1) =
    volume (exc B (fun x => ED α H (V x) r x) (π * (row α r).c)) +
      volume (exc B (fun x => EV α H (V x) r x) (π * (row α r).d)) := by
  unfold area
  by_cases hs : (row α r).d < (row α r).c
  · have e := fun x => nxt_sw (H := H) (V := V x) h1 hs
    obtain ⟨⟨-, -, e1, e2, -⟩, -⟩ := e 0
    rw [e1, e2, funext fun x => congrFun (e x).2.2.2.2.1 x, funext fun x => congrFun (e x).2.2.2.2.2 x, add_comm]
  · have e := fun x => nxt_not (H := H) (V := V x) h1 hs
    obtain ⟨⟨-, -, e1, e2, -⟩, -⟩ := e 0
    rw [e1, e2, funext fun x => congrFun (e x).2.2.2.2.1 x, funext fun x => congrFun (e x).2.2.2.2.2 x]

/-- The assumption on the children at the row r. -/
def Kids (α : ℝ) (H : ℕ → ℝ → ℝ) (V : ℝ → ℝ → ℝ) (r : ℕ) : Prop := ∀ s : ℝ, s = 1 ∨ s = -1 →
  Fam (fun x => EU α H (V x) r x) (fun x => EV α H (V x) r x) (fun x => ED α H (V x) r x)
    (π * (row α r).A) (π * (row α r).c) s

/-- a_r ≤ a_{r+1}. -/
theorem area_mono (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2) (hB : MeasurableSet B) {r : ℕ} (h1 : 1 ≤ r)
    (h : Kids α H V r) : area α H V B r ≤ area α H V B (r+1) := by
  have eA : π * (row α r).d = π * (row α r).A - π * (row α r).c := by unfold Step.d; ring
  obtain ⟨mU, mV⟩ := XUV_meas α H r h1
  rw [area_succ B h1, eA]
  exact kids_le hB (E_meas hV mU _ _) (E_meas' hV mV _ _) (E_meas hV (XDh_meas α H r) _ _) h

/-- All a_r vanish, because they increase with r and a_r ≤ 4π|B|A_r. -/
theorem area_zero (hL : IsLen α ⊤) (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2) (hB : MeasurableSet B)
    (hB' : volume B ≠ ∞) (h : ∀ r, 1 ≤ r → Kids α H V r) {r : ℕ} (h1 : 1 ≤ r) : area α H V B r = 0 := by
  have hm : ∀ k : ℕ, area α H V B r ≤ area α H V B (r+k) := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (area_mono hV hB (by omega) (h (r+k) (by omega)))
  have ht : Tendsto (fun ε : ℝ => volume B * ENNReal.ofReal (2 * (π * ε))) (𝓝[>] 0) (𝓝 0) := by
    have h2 := ((by fun_prop : Continuous fun ε : ℝ => 2 * (π * ε)).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 := ENNReal.Tendsto.const_mul (a := volume B) (ENNReal.tendsto_ofReal h2) (Or.inr hB')
    simpa using h3
  have ht2 := ht.add ht
  rw [add_zero] at ht2
  refine le_antisymm (ge_of_tendsto ht2 ?_) zero_le
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨s, hs⟩ := exists_A_lt hL hε
  have hA : (row α (r+s)).A ≤ ε := by
    rcases (show s + 1 ≤ r + s by omega).eq_or_lt with e | e
    · rw [← e]; exact hs.le
    · exact ((hL.A_strict (by omega) e le_top).trans hs).le
  have hc := ((hL.adm (show 1 ≤ r+s by omega) le_top).inv (r+s) le_rfl).c_le.trans hA
  exact (hm s).trans (add_le_add ((exc_le _ _ _).trans (by gcongr)) ((exc_le _ _ _).trans (by gcongr)))

end Exc

open Exc in
/-- (5.3) at the lengths D_r of all rows, from the comparison of every segment with its two children. -/
theorem exc_zero (hL : IsLen α ⊤) {V : ℝ → ℝ → ℝ} (hV : Measurable fun p : ℝ × ℝ => V p.1 p.2)
    (h : ∀ r, 1 ≤ r → ∀ᵐ p : ℝ × ℝ, p.2 ≠ 0 → |p.2| < π * (row α r).c →
      (0 < (row α r).σ * p.2 →
        (0 ≤ ED α H (V p.1) r p.1 p.2 → EU α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).c) = 0) ∧
        (ED α H (V p.1) r p.1 p.2 ≤ 0 → EV α H (V p.1) r p.1 (p.2 - (row α r).σ * π * (row α r).A) = 0)) ∧
      ((row α r).σ * p.2 < 0 →
        (0 ≤ ED α H (V p.1) r p.1 p.2 → EV α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).A) = 0) ∧
        (ED α H (V p.1) r p.1 p.2 ≤ 0 → EU α H (V p.1) r p.1 (p.2 + (row α r).σ * π * (row α r).c) = 0))) :
    ∀ r, 1 ≤ r → ∀ᵐ p : ℝ × ℝ, |p.2| < π * (row α r).c → ED α H (V p.1) r p.1 p.2 = 0 := by
  have hk : ∀ r, 1 ≤ r → Kids α H V r := by
    intro r h1 s hs
    have e : s = (row α r).σ ∨ s = -(row α r).σ := by
      rcases hs with rfl | rfl <;> rcases sg_cases α r with h2 | h2 <;> rw [h2] <;> norm_num
    filter_upwards [h r h1] with p hp h2 h3
    obtain ⟨a1, a2⟩ := hp (right_ne_zero_of_mul h2.ne') h3
    rcases e with rfl | rfl
    · obtain ⟨a3, a4⟩ := a1 h2
      rw [mul_assoc] at a3 a4
      exact ⟨(le_total 0 _).imp a3 a4, fun h4 => ⟨a3 h4.ge, a4 h4.le⟩⟩
    · obtain ⟨a3, a4⟩ := a2 (by linarith)
      have e1 : ∀ t : ℝ, p.2 + (row α r).σ * π * t = p.2 - -(row α r).σ * (π * t) := fun t => by ring
      rw [e1] at a3 a4
      exact ⟨(le_total _ 0).imp a4 a3, fun h4 => ⟨a4 h4.le, a3 h4.ge⟩⟩
  intro r h1
  have key : ∀ n : ℕ, volume (exc (Icc (-(n:ℝ)) n) (fun x => ED α H (V x) r x) (π * (row α r).c)) = 0 := fun n => by
    have h2 := area_zero hL hV (measurableSet_Icc (a := -(n:ℝ)) (b := n)) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
      hk (show 1 ≤ r+1 by omega)
    rw [area_succ _ h1, add_eq_zero] at h2
    exact h2.1
  filter_upwards [ae_all_iff.2 fun n => measure_eq_zero_iff_ae_notMem.1 (key n)] with p hp hy
  by_contra h0
  obtain ⟨n, hn⟩ := exists_nat_ge |p.1|
  exact hp n ⟨abs_le.1 hn, hy, h0⟩

#print axioms Exc.area_mono
#print axioms Exc.area_zero
#print axioms exc_zero
end XXZ.AnnalsGibbs.TBA.Ang
end
