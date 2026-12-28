import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
Annals §§6.10 and 7.4. A group g is one row on one short interval.
Each member of this row specifies its rectangle. The same rectangle
can occur several times in one row and in several different rows.
Root labels count copies, so their coordinates may coincide.

The finite construction uses Function.Embedding.nonempty_of_card_le
and the weak limit uses the closed-set bound for finite measures
in mathlib4 v4.36.0 (Apache-2.0).
-/

noncomputable section
open Filter MeasureTheory Finset
open scoped Classical Topology
namespace XXZ.Annals.Matching
set_option maxHeartbeats 750000

variable {G C R Ω : Type}

/-- Requests are counted by row and interval. The mass is the requested
limiting centre mass before thinning by a factor of 1 - δ. -/
structure Layout (G C : Type) where
  len : G → ℕ
  pos : ∀ g, 0 < len g
  box : ∀ g, Fin (len g) → C
  mass : G → ℝ
  nonneg : ∀ g, 0 ≤ mass g

namespace Layout
variable (A : Layout G C) (q : G → ℕ)

abbrev Member := Σ g : G, Fin (A.len g) × Fin (q g)

def tag (d : A.Member q) := A.box d.1 d.2.1

def occurrences (g : G) (c : C) : ℕ :=
  Fintype.card {i // A.box g i = c}

def request (δ : ℝ) (n : ℕ) (g : G) : ℕ :=
  ⌊(1-δ) * (n:ℝ) * A.mass g⌋₊

variable [Fintype G]

def demand (c : C) : ℕ := ∑ g, A.occurrences g c * q g

def weight (c : C) : ℝ := ∑ g, (A.occurrences g c : ℝ) * A.mass g

def covered : ℝ := ∑ g, (A.len g : ℝ) * A.mass g

theorem member_card :
    Fintype.card (A.Member q) = ∑ g, A.len g * q g := by
  simp [Member,Fintype.card_sigma]

private theorem count {T : Type} [Fintype T] (P : T → Prop) [DecidablePred P] :
    Fintype.card {i // P i} = ∑ i, if P i then 1 else 0 := by
  rw [Fintype.card_subtype,← Finset.sum_filter]
  simp

theorem demand_card (c : C) :
    Fintype.card {d : A.Member q // A.tag q d = c} = A.demand q c := by
  rw [count,Fintype.sum_sigma,demand]
  apply sum_congr rfl
  intro g _
  rw [Fintype.sum_prod_type,occurrences,count,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hi : A.box g i = c <;> simp [tag,hi]

theorem demand_le (c : C) {δ : ℝ} (hδ : δ ≤ 1) (n : ℕ) :
    (A.demand (A.request δ n) c : ℝ) ≤ (n:ℝ) * ((1-δ) * A.weight c) := by
  rw [demand,weight,Finset.mul_sum,Finset.mul_sum,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  rw [Nat.cast_mul,request]
  have h := mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ) (Nat.cast_nonneg n)) (A.nonneg g)
  exact (mul_le_mul_of_nonneg_left (Nat.floor_le h) (Nat.cast_nonneg _)).trans_eq (by ring)

/-- The constant term is the loss of at most one string per row and interval. -/
theorem count_lower (δ : ℝ) (n : ℕ) :
    (n:ℝ) * ((1-δ) * A.covered) - ∑ g, (A.len g:ℝ) ≤
      (Fintype.card (A.Member (A.request δ n)) : ℝ) := by
  rw [member_card,covered,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  rw [Nat.cast_mul,request]
  have h := Nat.lt_floor_add_one ((1-δ) * (n:ℝ) * A.mass g)
  have h' := mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg (α:=ℝ) (A.len g))
  linarith only [h']

variable [Fintype R] {B : C → Set Ω} {z : R → Ω}

def supply (z : R → Ω) (B : C → Set Ω) (c : C) : ℕ :=
  Fintype.card {r // z r ∈ B c}

/-- The same injective choice is used on every row and in every rectangle. -/
structure Selection (z : R → Ω) (B : C → Set Ω) where
  root : A.Member q ↪ R
  mem : ∀ d, z (root d) ∈ B (A.tag q d)

theorem select (disj : ∀ c c' y, y ∈ B c → y ∈ B c' → c = c')
    (enough : ∀ c, A.demand q c ≤ supply z B c) :
    Nonempty (A.Selection q z B) := by
  have hall (c : C) :
      Nonempty ({d : A.Member q // A.tag q d = c} ↪ {r // z r ∈ B c}) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [demand_card]
    exact enough c
  let f := fun c => (hall c).some
  let r (d : A.Member q) : R := (f (A.tag q d) ⟨d,rfl⟩).val
  have hm (d : A.Member q) : z (r d) ∈ B (A.tag q d) := (f _ ⟨d,rfl⟩).property
  refine ⟨⟨⟨r,?_⟩,hm⟩⟩
  intro a b he
  have h := disj _ _ _ (hm a) (he.symm ▸ hm b)
  have hr (d : A.Member q) (c : C) (hd : A.tag q d = c) :
      r d = (f c ⟨d,hd⟩).val := by subst c; rfl
  rw [hr a _ h,hr b _ rfl] at he
  exact congrArg Subtype.val ((f _).injective (Subtype.ext he))

/-- Of the nominal m roots, m - #R have no label. These may be lost
degrees of Q or periodic roots at zero or infinity. The remaining
omissions are precisely the unused labels. -/
theorem Selection.omitted_with_loss {A : Layout G C} {n m : ℕ} {δ : ℝ}
    (S : A.Selection (A.request δ n) z B) (hm : Fintype.card R ≤ m) :
    ((m - Fintype.card R : ℕ) : ℝ) +
        ((Fintype.card R - Fintype.card (A.Member (A.request δ n)) : ℕ) : ℝ) ≤
      (n:ℝ) * (1 - (1-δ) * A.covered) + ∑ g, (A.len g:ℝ) + ((m - n : ℕ) : ℝ) := by
  have hmn : (m:ℝ) ≤ (n:ℝ) + ((m - n : ℕ) : ℝ) := by
    exact_mod_cast (show m ≤ n + (m - n) by omega)
  rw [Nat.cast_sub hm,Nat.cast_sub (Fintype.card_le_of_embedding S.root)]
  linarith only [A.count_lower δ n,hmn]

/-- If there are at most n usable labels, count all missing labels
relative to n. Above n, count all unused labels. -/
theorem Selection.omitted {A : Layout G C} {n : ℕ} {δ : ℝ}
    (S : A.Selection (A.request δ n) z B) :
    ((max n (Fintype.card R) - Fintype.card (A.Member (A.request δ n)) : ℕ) : ℝ) ≤
      (n:ℝ) * (1 - (1-δ) * A.covered) + ∑ g, (A.len g:ℝ) +
        ((Fintype.card R - n : ℕ) : ℝ) := by
  have hc := (Fintype.card_le_of_embedding S.root).trans (le_max_right n _)
  rw [Nat.cast_sub hc,show max n (Fintype.card R) = n + (Fintype.card R - n) by omega,
    Nat.cast_add]
  linarith only [A.count_lower δ n]

section Deviation
omit [Fintype G] [Fintype R]

variable {A : Layout G C} {q : G → ℕ} (S : A.Selection q z B)

def Selection.centre (x : Ω → ℝ) (g : G) (k : Fin (q g)) :=
  (∑ i : Fin (A.len g), x (z (S.root ⟨g,i,k⟩))) / (A.len g:ℝ)

/-- A common short interval for all members of a string controls the
distance of each real part from the arithmetic mean. -/
theorem Selection.deviation (x : Ω → ℝ) {mesh : ℝ}
    (hmesh : ∀ g i j y w, y ∈ B (A.box g i) → w ∈ B (A.box g j) → |x y - x w| ≤ mesh)
    (g : G) (k : Fin (q g)) (i : Fin (A.len g)) :
    |x (z (S.root ⟨g,i,k⟩)) - S.centre x g k| ≤ mesh := by
  let v (j : Fin (A.len g)) := x (z (S.root ⟨g,j,k⟩))
  have hlen : 0 < (A.len g:ℝ) := Nat.cast_pos.mpr (A.pos g)
  have hmean : v i - S.centre x g k =
      (∑ j, (v i - v j)) / (A.len g:ℝ) := by
    change v i - (∑ j, v j) / (A.len g:ℝ) = _
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  change |v i - S.centre x g k| ≤ mesh
  rw [hmean,abs_div,abs_of_pos hlen,div_le_iff₀ hlen]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hm (j : Fin (A.len g)) : |v i - v j| ≤ mesh :=
    hmesh g i j _ _ (S.mem ⟨g,i,k⟩) (S.mem ⟨g,j,k⟩)
  exact (sum_le_sum (s:=univ) fun j _ => hm j).trans_eq (by simp [mul_comm])

/-- The angular hypothesis is imposed in the given angular metric,
so arcs that cross a cut need no additional choice of representatives. -/
theorem Selection.bounds {T : Type} [PseudoMetricSpace T]
    (x : Ω → ℝ) (angle : Ω → T) (ideal : ∀ g, Fin (A.len g) → T) {mesh width : ℝ}
    (hmesh : ∀ g i j y w, y ∈ B (A.box g i) → w ∈ B (A.box g j) → |x y - x w| ≤ mesh)
    (harc : ∀ g i y, y ∈ B (A.box g i) → dist (angle y) (ideal g i) ≤ width)
    (g : G) (k : Fin (q g)) (i : Fin (A.len g)) :
    let y := z (S.root ⟨g,i,k⟩)
    |x y - S.centre x g k| ≤ mesh ∧ dist (angle y) (ideal g i) ≤ width :=
  ⟨S.deviation x hmesh g k i,harc g i _ (S.mem ⟨g,i,k⟩)⟩

end Deviation

section CentreTest
omit [Fintype G] [Fintype R]
variable {A : Layout G C} {q : G → ℕ}

theorem Selection.centre_mem (S : A.Selection q z B) (x : Ω → ℝ) (g : G)
    {a b : ℝ} (span : ∀ i y, y ∈ B (A.box g i) → x y ∈ Set.Icc a b)
    (k : Fin (q g)) : S.centre x g k ∈ Set.Icc a b := by
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (A.pos g)
  have h (i : Fin (A.len g)) := span i _ (S.mem ⟨g,i,k⟩)
  unfold Selection.centre
  constructor
  · rw [le_div_iff₀ hp]
    exact (show a * (A.len g:ℝ) = ∑ _i : Fin (A.len g), a by simp [mul_comm]).trans_le
      (sum_le_sum fun i _ => (h i).1)
  rw [div_le_iff₀ hp]
  exact (sum_le_sum (s:=univ) fun i _ => (h i).2).trans_eq (by simp [mul_comm])

/-- On one interval, compare the sum over all selected centres with
the target mass times a representative test value. This includes the
oscillation of the test, thinning and a single rounding error. -/
theorem Selection.test_error {n : ℕ} {δ : ℝ} (S : A.Selection (A.request δ n) z B)
    (hδ : 0 ≤ δ) (hδ' : δ ≤ 1) (f : ℝ → ℝ) (g : G)
    {a b y ω : ℝ} (hω : 0 ≤ ω)
    (coord : Ω → ℝ) (span : ∀ i w, w ∈ B (A.box g i) → coord w ∈ Set.Icc a b)
    (osc : ∀ t ∈ Set.Icc a b, |f t - y| ≤ ω) :
    |(∑ k, f (S.centre coord g k)) - (n:ℝ) * A.mass g * y| ≤
      (n:ℝ) * A.mass g * ω + (δ * n * A.mass g + 1) * |y| := by
  let m := (n:ℝ) * A.mass g
  let r := A.request δ n g
  have hm := mul_nonneg (Nat.cast_nonneg n) (A.nonneg g)
  have hv : (r:ℝ) ≤ (1-δ) * n * A.mass g :=
    Nat.floor_le (mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ') (Nat.cast_nonneg _)) (A.nonneg g))
  have hq : (r:ℝ) ≤ m := hv.trans (by
    rw [mul_assoc]
    exact mul_le_of_le_one_left hm (by linarith))
  have he : m - (r:ℝ) ≤ δ * n * A.mass g + 1 := by
    have hh : (1-δ) * n * A.mass g < (r:ℝ) + 1 := Nat.lt_floor_add_one _
    unfold m
    linarith only [hh]
  let v (k : Fin r) := f (S.centre coord g k)
  change |(∑ k, v k) - m * y| ≤ m * ω + _
  rw [show (∑ k, v k) - m * y = (∑ k, (v k - y)) + (r - m) * y by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hv' (k : Fin r) : |v k - y| ≤ ω := osc _ (S.centre_mem coord g span k)
    exact (sum_le_sum (s:=univ) fun k _ => hv' k).trans
      ((show (∑ _ : Fin r, ω) = (r:ℝ)*ω by simp).trans_le
        (mul_le_mul_of_nonneg_right hq hω))
  rw [abs_mul,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hq)]
  exact mul_le_mul_of_nonneg_right he (abs_nonneg _)

end CentreTest

section WeakLimit
variable [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {ι : Type} {F : Filter ι}
    {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}

/-- Open-set lower bound for an arbitrary finite weak limit. Working
with the interior permits half-open bins whose boundaries are null. -/
theorem eventually_mass_gt {E : Set Ω} {a : ℝ}
    (hμ : Tendsto μ F (𝓝 ν)) (hE : (ν : Measure Ω) (frontier E) = 0)
    (ha : a < (ν : Measure Ω).real E) :
    ∀ᶠ t in F, a < (μ t : Measure Ω).real E := by
  let e := ((ν : Measure Ω).real E - a) / 3
  have he : 0 < e := div_pos (sub_pos.mpr ha) (by norm_num)
  have hmass : Tendsto (fun t => (μ t : Measure Ω).real Set.univ) F
      (𝓝 ((ν : Measure Ω).real Set.univ)) :=
    (NNReal.continuous_coe.tendsto _).comp hμ.mass
  have hclosed := FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ
    (isOpen_interior (s:=E)).isClosed_compl
  have hlt : (ν : Measure Ω) (interior E)ᶜ <
      ENNReal.ofReal ((ν : Measure Ω).real (interior E)ᶜ + e) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).mpr (lt_add_of_pos_right _ he)
  filter_upwards [eventually_lt_of_limsup_lt (hclosed.trans_lt hlt),
    hmass.eventually (lt_mem_nhds (sub_lt_self _ he))] with t htop hlow
  have hu : (μ t : Measure Ω).real (interior E)ᶜ <
      (ν : Measure Ω).real (interior E)ᶜ + e := ENNReal.toReal_lt_of_lt_ofReal htop
  have hi : (ν : Measure Ω).real (interior E) = (ν : Measure Ω).real E :=
    measureReal_congr (interior_ae_eq_of_null_frontier hE)
  rw [measureReal_compl isOpen_interior.measurableSet,
    measureReal_compl isOpen_interior.measurableSet,hi] at hu
  refine lt_of_lt_of_le ?_ (measureReal_mono interior_subset)
  unfold e at hu hlow
  linarith only [hu,hlow,ha]

variable [Fintype C]

/-- One or two units of normalized mass per root may be used.
The aggregate bound counts all occurrences of the same angle.
No assumption on the rate of weak convergence is used. -/
theorem eventual_supply {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < scale)
    (n : ι → ℕ) {Root : ι → Type} [∀ t, Fintype (Root t)] (point : ∀ t, Root t → Ω)
    (hμ : Tendsto μ F (𝓝 ν))
    (boundary : ∀ c, (ν : Measure Ω) (frontier (B c)) = 0)
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (B c))
    (counted : ∀ᶠ t in F, ∀ c, (n t:ℝ) * (μ t : Measure Ω).real (B c) ≤
        scale * supply (point t) B c) :
    ∀ᶠ t in F, ∀ c, A.demand (A.request δ (n t)) c ≤ supply (point t) B c := by
  apply eventually_all.mpr
  intro c
  have hgroup : ∀ᶠ t in F, scale * ((1-δ) * A.weight c) ≤ (μ t : Measure Ω).real (B c) := by
    by_cases hc : A.weight c ≤ 0
    · exact Eventually.of_forall fun t =>
        (mul_nonpos_of_nonneg_of_nonpos hs.le
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hδ') hc)).trans measureReal_nonneg
    have hpos := lt_of_not_ge hc
    have hstrict : scale * ((1-δ) * A.weight c) < scale * A.weight c :=
      mul_lt_mul_of_pos_left (mul_lt_of_lt_one_left hpos (sub_lt_self _ hδ)) hs
    exact (eventually_mass_gt hμ (boundary c) (hstrict.trans_le (capacity c))).mono
      (fun _ h => h.le)
  filter_upwards [hgroup,counted] with t ht hr
  apply Nat.cast_le (α:=ℝ) |>.mp
  apply le_of_mul_le_mul_left _ hs
  calc
    _ ≤ scale * ((n t:ℝ) * ((1-δ) * A.weight c)) :=
        mul_le_mul_of_nonneg_left (A.demand_le c hδ' (n t)) hs.le
    _ = (n t:ℝ) * (scale * ((1-δ) * A.weight c)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)).trans (hr c)

theorem eventual_selection {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1) (hs : 0 < scale)
    (n : ι → ℕ) {Root : ι → Type} [∀ t, Fintype (Root t)] (point : ∀ t, Root t → Ω)
    (hμ : Tendsto μ F (𝓝 ν))
    (disj : ∀ c c' y, y ∈ B c → y ∈ B c' → c = c')
    (boundary : ∀ c, (ν : Measure Ω) (frontier (B c)) = 0)
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (B c))
    (counted : ∀ᶠ t in F, ∀ c, (n t:ℝ) * (μ t : Measure Ω).real (B c) ≤
        scale * supply (point t) B c) :
    ∀ᶠ t in F, Nonempty (A.Selection (A.request δ (n t)) (point t) B) :=
  (A.eventual_supply hδ hδ' hs n point hμ boundary capacity counted).mono
    fun _ ht => A.select _ disj ht

end WeakLimit

section Empirical
variable [MeasurableSpace Ω]

/-- A sum over labels retains repeated roots at the same coordinate. -/
def atoms (scale : ℝ) (n : ℕ) (z : R → Ω) : Measure Ω :=
  ENNReal.ofReal (scale / n) • Measure.sum (fun r => Measure.dirac (z r))

theorem counted_atoms {scale : ℝ} (hs : 0 < scale) {n : ℕ} (hn : 0 < n)
    (c : C) (hc : MeasurableSet (B c)) :
    (n:ℝ) * (atoms scale n z).real (B c) = scale * supply z B c := by
  have h : (Measure.sum (fun r => Measure.dirac (z r))) (B c) =
      (supply z B c : ENNReal) := by
    rw [Measure.sum_apply _ hc,tsum_fintype,supply,count,Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    rw [Measure.dirac_apply' _ hc]
    by_cases h : z i ∈ B c <;> simp [h]
  rw [atoms,Measure.real,smul_apply,smul_eq_mul,h,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),ENNReal.toReal_natCast]
  field_simp

variable [Fintype C] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [HasOuterApproxClosed Ω] {ι : Type} {F : Filter ι}
    {μ : ι → FiniteMeasure Ω} {ν : FiniteMeasure Ω}

/-- It suffices to identify the empirical measure on the tested rectangles.
For open chains these rectangles lie entirely in the positive half-axis,
so the negative lifts do not enter this equality. -/
theorem eventual_selection_of_atoms {δ scale : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hs : 0 < scale) (n : ι → ℕ) (hn : ∀ᶠ t in F, 0 < n t)
    {Root : ι → Type} [∀ t, Fintype (Root t)] (point : ∀ t, Root t → Ω)
    (hμ : Tendsto μ F (𝓝 ν))
    (disj : ∀ c c' y, y ∈ B c → y ∈ B c' → c = c')
    (meas : ∀ c, MeasurableSet (B c))
    (boundary : ∀ c, (ν : Measure Ω) (frontier (B c)) = 0)
    (capacity : ∀ c, scale * A.weight c ≤ (ν : Measure Ω).real (B c))
    (repr : ∀ᶠ t in F, ∀ c, (μ t : Measure Ω) (B c) =
        atoms scale (n t) (point t) (B c)) :
    ∀ᶠ t in F, Nonempty (A.Selection (A.request δ (n t)) (point t) B) := by
  apply A.eventual_selection hδ hδ' hs n point hμ disj boundary capacity
  filter_upwards [hn,repr] with t ht hr c
  rw [Measure.real,hr c]
  exact (counted_atoms (z:=point t) hs ht c (meas c)).le

end Empirical

#print axioms select
#print axioms Selection.bounds
#print axioms Selection.test_error
#print axioms Selection.omitted
#print axioms Selection.omitted_with_loss
#print axioms eventual_selection
#print axioms eventual_selection_of_atoms

end Layout
end XXZ.Annals.Matching
end
