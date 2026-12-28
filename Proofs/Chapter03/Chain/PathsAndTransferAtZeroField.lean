import Mathlib.Data.List.OfFn
import Mathlib.MeasureTheory.Constructions.Pi
import StringsIX.ThermoCosh
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Annals 745498f1, thermal/03_gibbs.tex:27–46,71–87.
Pointwise formulas on admissible paths, before passage to L² classes. -/
noncomputable section
open scoped Classical
namespace XXZ.AnnalsGibbs.Original
open XXZ.AnnalsGibbs.Gibbs.Bond
abbrev Events := List (ℝ × Bool)
def sign (e : ℝ × Bool) : ℤ := if e.2 then 1 else -1
def total (B : Events) : ℤ := (B.map sign).sum
def through (B : Events) (t : ℝ) : ℤ :=
  total (B.filter fun e => decide (e.1 ≤ t))

theorem net_count (B : Events) :
    total B + B.length = 2 * ((B.filter Prod.snd).length : ℤ) := by
  induction B with
  | nil => simp [total]
  | cons e B ih =>
    have he : total (e :: B) = sign e + total B := by simp [total]
    rw [he]
    cases h : e.2 <;> simp [sign,h] <;> omega

theorem even_events {B : Events} (h : total B = 0) : Even B.length := by
  refine ⟨(B.filter Prod.snd).length, ?_⟩
  have := net_count B
  omega

theorem balance {B : ℕ → Events} {L : ℕ} (start : B 0 = [])
    (trace : ∀ i < L, total (B i) - total (B (i+1)) = 0) :
    ∀ i ≤ L, total (B i) = 0 ∧ Even (B i).length := by
  intro i hi
  suffices h : total (B i) = 0 from ⟨h,even_events h⟩
  induction i with
  | zero => simp [start,total]
  | succ i ih => exact (sub_eq_zero.mp (trace i hi)).symm.trans (ih (by omega))

structure Record where
  events : Events
  increasing : events.Pairwise (fun x y => x.1 < y.1)
  times : ∀ e ∈ events, e.1 ∈ Set.Ioo (0:ℝ) 1
  balanced : total events = 0

def empty : Record := ⟨[],by simp, by simp, by simp [total]⟩

theorem positive_weight (B : Record) {b : ℝ} (hb : b ≠ 0) :
    0 < b ^ B.events.length :=
  (even_events B.balanced).pow_pos hb

theorem weight_zero (B : Record) :
    (0:ℝ) ^ B.events.length = if B = empty then 1 else 0 := by
  split
  · subst B; simp [empty]
  · rename_i h
    exact zero_pow (by
      intro he
      apply h
      cases B
      simp [empty] at he ⊢
      exact he)

def admissible (A B : Record) (n : Bool) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    ((if n then 1 else 0) + through A.events t - through B.events t : ℤ)
      ∈ Set.Icc 0 1

structure Site where
  left : Record
  right : Record
  occ : Bool
  ok : admissible left right occ

def atom (n : Bool) : Site :=
  ⟨empty, empty, n, by cases n <;> simp [admissible,empty,through,total]⟩

def nextValue (F : Site → ℂ) (B : Record) (l : Bool) : ℂ :=
  if h : admissible B empty l then F ⟨B, empty, l, h⟩ else 0

def transferZero (w : ℂ) (F : Site → ℂ) (s : Site) : ℂ :=
  nextValue F s.right false + Complex.exp w * nextValue F s.right true

def readAtoms (w : ℂ) (F : Site → ℂ) := F (atom false) + Complex.exp w * F (atom true)
def leading (w : ℂ) := 1 + Complex.exp w
def shape (w : ℂ) := transferZero w (fun _ => 1)

theorem row_empty (w : ℂ) (F : Site → ℂ) (s : Site) (hs : s.right = empty) :
    transferZero w F s = readAtoms w F := by
  unfold transferZero
  rw [hs]
  have ok (l : Bool) : admissible empty empty l := (atom l).ok
  simp only [nextValue, dite_eq_left (ok false), dite_eq_left (ok true)]
  rfl

theorem square (w : ℂ) (F : Site → ℂ) (s : Site) :
    transferZero w (transferZero w F) s = shape w s * readAtoms w F := by
  have term (l : Bool) :
      nextValue (transferZero w F) s.right l =
        nextValue (fun _ => 1) s.right l * readAtoms w F := by
    unfold nextValue
    split
    · rw [one_mul]; exact row_empty w F _ rfl
    · rw [zero_mul]
  rw [transferZero, shape]
  rw [term, term, transferZero]
  ring

theorem on_atom (w : ℂ) (n : Bool) : shape w (atom n) = leading w := by
  unfold shape
  rw [row_empty _ _ _ rfl]
  simp [leading, readAtoms]

theorem eigen (w : ℂ) (s : Site) :
    transferZero w (shape w) s = leading w * shape w s := by
  rw [show shape w = transferZero w (fun _ => 1) from rfl, square]
  simp [readAtoms, leading, mul_comm, shape]

theorem read_transfer (w : ℂ) (F : Site → ℂ) :
    readAtoms w (transferZero w F) = leading w * readAtoms w F := by
  unfold readAtoms
  rw [row_empty w F _ rfl, row_empty w F _ rfl]
  unfold leading readAtoms
  ring

theorem spectral_gap (z θ : ℝ) (ht : 0 < |θ|) (hp : |θ| ≤ Real.pi) :
    ‖leading (z + θ * Complex.I)‖ < 1 + Real.exp z := by
  obtain ⟨hl,hu⟩ := abs_le.mp hp
  have hc : Real.cos θ < 1 := lt_of_le_of_ne (Real.cos_le_one _) fun e =>
    (abs_pos.mp ht) ((Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp e)
  have hn : 0 < Real.exp z * (1 - Real.cos θ) :=
    mul_pos (Real.exp_pos _) (sub_pos.mpr hc)
  have h : ‖leading (z + θ * Complex.I)‖ ^ 2 < (1 + Real.exp z) ^ 2 := by
    rw [Complex.sq_norm, leading, Complex.normSq_add]
    simp [Complex.normSq_eq_norm_sq, Complex.norm_exp, Complex.exp_re]
    nlinarith
  nlinarith [norm_nonneg (leading (z + θ * Complex.I)), Real.exp_pos z]

theorem pressure_zero (Δ z : ℝ) :
    pressure 0 Δ z = Real.log (leading z).re - z/2 := by
  rw [pressure_at_zero]
  have h : (leading z).re = 2 * Real.cosh (z/2) * Real.exp (z/2) := by
    simp [leading, Complex.exp_re, Real.cosh_eq]
    have h₁ := Real.exp_add (z/2) (z/2)
    have h₂ := Real.exp_add (-(z/2)) (z/2)
    rw [show z/2+z/2=z by ring] at h₁
    rw [neg_add_cancel, Real.exp_zero] at h₂
    nlinarith
  rw [h,Real.log_mul (show 2 * Real.cosh (z/2) ≠ 0 by positivity) (Real.exp_pos _).ne',Real.log_exp]
  ring

/-- Every eigenfunction at a nonzero eigenvalue is a multiple of the row sum. -/
theorem eigen_unique (w μ : ℂ) (F : Site → ℂ) (hm : μ ≠ 0) (hf : F ≠ 0)
    (he : ∀ s, transferZero w F s = μ * F s) :
    μ = leading w ∧ ∃ c : ℂ, ∀ s, F s = c * shape w s := by
  have hs (s : Site) : μ^2 * F s = shape w s * readAtoms w F := by
    have h := square w F s
    have lin (l : Bool) :
        nextValue (transferZero w F) s.right l = μ * nextValue F s.right l := by
      unfold nextValue
      split
      · exact he _
      · rw [mul_zero]
    rw [transferZero,lin,lin] at h
    rw [← h, pow_two, mul_assoc, ← he s, transferZero]
    ring
  have hn : readAtoms w F ≠ 0 := by
    intro h
    apply hf
    funext s
    exact (mul_eq_zero.mp (by simpa [h] using hs s : μ^2 * F s = 0)).resolve_left
      (pow_ne_zero _ hm)
  constructor
  · apply mul_right_cancel₀ hn
    rw [← read_transfer]
    unfold readAtoms
    rw [he, he]
    ring
  · refine ⟨readAtoms w F / μ^2, fun s => ?_⟩
    field_simp
    exact (mul_comm _ _).trans ((hs s).trans (mul_comm _ _))

/-- No length-two Jordan chain at a nonzero eigenvalue. -/
theorem no_chain (w μ : ℂ) (F G : Site → ℂ) (hm : μ ≠ 0) (hf : F ≠ 0)
    (he : ∀ s, transferZero w F s = μ * F s)
    (hg : ∀ s, transferZero w G s = μ * G s + F s) : False := by
  obtain ⟨hμ,c,hc⟩ := eigen_unique w μ F hm hf he
  have hz : c ≠ 0 := by
    intro h
    apply hf
    funext s
    simp [hc s,h]
  have hr := read_transfer w G
  unfold readAtoms at hr
  rw [hg, hg, hc, hc, on_atom, on_atom, ← hμ] at hr
  apply mul_ne_zero hz (pow_ne_zero 2 hm)
  have hlead : 1 + Complex.exp w = μ := hμ.symm
  linear_combination hr - c * μ * hlead

/-- Phase equality on the two allowed constant paths forces zero frequency. -/
theorem loops {θ : ℝ} {a u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h0 : u = a * u) (h1 : Complex.exp (θ * Complex.I) * v = a * v)
    (hp : |θ| ≤ Real.pi) : a = 1 ∧ θ = 0 := by
  have ha : a = 1 := mul_right_cancel₀ hu (h0.symm.trans (one_mul _).symm)
  have ht := mul_right_cancel₀ hv h1
  rw [ha] at ht
  have hc := congrArg Complex.re ht
  rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hc
  obtain ⟨hl,hu'⟩ := abs_le.mp hp
  exact ⟨ha, (Real.cos_eq_one_iff_of_lt_of_lt
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])).mp hc⟩

theorem leading_real (z : ℝ) :
    (leading z).re = 1 + Real.exp z ∧ (leading z).im = 0 ∧ leading z ≠ 0 := by
  have h : (leading z).re = 1 + Real.exp z := by simp [leading, Complex.exp_re]
  refine ⟨h, by simp [leading,Complex.exp_im], fun he => ?_⟩
  rw [he, Complex.zero_re] at h
  linarith [Real.exp_pos z]

theorem positive_line (z : ℝ) : shape z ≠ 0 := by
  intro h
  exact (leading_real z).2.2 ((on_atom z false).symm.trans (congrFun h (atom false)))

theorem twisted_eigen_bound (z θ : ℝ) (ht : 0 < |θ|) (hp : |θ| ≤ Real.pi)
    (μ : ℂ) (F : Site → ℂ) (hf : F ≠ 0)
    (he : ∀ s, transferZero (z + θ * Complex.I) F s = μ * F s) :
    ‖μ‖ < (leading z).re := by
  rw [(leading_real z).1]
  by_cases hm : μ = 0
  · rw [hm, norm_zero]; positivity
  · rw [(eigen_unique _ μ F hm hf he).1]
    exact spectral_gap z θ ht hp

section Integral
open MeasureTheory
/-- The record carries its length and the time/sign coordinates up to that length. -/
def recordCode (B : Record) : ℕ × (ℕ → ℝ × Bool) :=
  (B.events.length, fun i => B.events[i]?.getD (0,false))

theorem code_injective : Function.Injective recordCode := by
  intro B D h
  have he : B.events = D.events := by
    apply List.ext_getElem (congrArg Prod.fst h)
    intro i hi hj
    have hh := congrFun (congrArg Prod.snd h) i
    simpa [recordCode, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using hh
  cases B
  cases D
  simp_all

instance recordMeasurable : MeasurableSpace Record :=
  MeasurableSpace.comap recordCode inferInstance

instance recordSingleton : MeasurableSingletonClass Record where
  measurableSet_singleton B := by
    refine ⟨{recordCode B}, measurableSet_singleton _, ?_⟩
    ext D
    simp only [Set.mem_preimage,Set.mem_singleton_iff,code_injective.eq_iff]

def path (A B : Record) (n : Bool) (t : ℝ) : ℝ :=
  (if n then 1 else 0) + (through A.events t : ℝ) - (through B.events t : ℝ)

/-- The summand in the integral in lines 40–42, including the zero
extension to inadmissible paths. The bond measure is kept explicit. -/
def integrand (b Δ w : ℂ) (F : Site → ℂ) (s : Site) (l : Bool) (D : Record) : ℂ :=
  b ^ D.events.length * Complex.exp ((if l then w else 0) - b * Δ *
    ((∫ t in Set.Icc (0:ℝ) 1,
      (path s.left s.right s.occ t - path s.right D l t)^2) : ℝ)) *
    (if h : admissible s.right D l then F ⟨s.right, D, l, h⟩ else 0)

def transfer (ν : Measure Record) (b Δ w : ℂ) (F : Site → ℂ) (s : Site) : ℂ :=
  (∫ D, integrand b Δ w F s false D ∂ν) +
  (∫ D, integrand b Δ w F s true D ∂ν)

variable (ν : Measure Record) (hν : ν {empty} = 1)
include hν

theorem integral_zero (Δ w : ℂ) (F : Site → ℂ) (s : Site) (l : Bool) :
    (∫ D, integrand 0 Δ w F s l D ∂ν) =
      Complex.exp (if l then w else 0) * nextValue F s.right l := by
  have ho : integrand 0 Δ w F s l =
      Set.indicator {empty} (integrand 0 Δ w F s l) := by
    funext D
    by_cases hd : D = empty
    · subst D
      rw [Set.indicator_of_mem (Set.mem_singleton _)]
    · rw [Set.indicator_of_notMem (show D ∉ ({empty} : Set Record) from hd)]
      have hz : (0:ℂ) ^ D.events.length = 0 := by
        have h := weight_zero D
        rw [ite_eq_right hd] at h
        exact_mod_cast h
      simp [integrand,hz]
  rw [ho, integral_indicator (measurableSet_singleton _), integral_singleton]
  have hm : ν.real {empty} = 1 := by simp [measureReal_def, hν]
  rw [hm,one_smul]
  simp [integrand,empty,nextValue]

theorem transfer_at_zero (Δ w : ℂ) (F : Site → ℂ) :
    transfer ν 0 Δ w F = transferZero w F := by
  funext s
  rw [transfer, integral_zero ν hν, integral_zero ν hν]
  simp [transferZero]

theorem integral_square (Δ w : ℂ) (F : Site → ℂ) (s : Site) :
    transfer ν 0 Δ w (transfer ν 0 Δ w F) s = shape w s * readAtoms w F := by
  simp only [transfer_at_zero ν hν, square]

theorem pressure_at_leading (Δ z : ℝ) :
    (∃ F : Site → ℂ, F ≠ 0 ∧ ∀ s, transfer ν 0 Δ z F s = leading z * F s) ∧
    pressure 0 Δ z = Real.log (leading z).re - z/2 ∧
    ∀ θ : ℝ, 0 < |θ| → |θ| ≤ Real.pi →
      ∀ μ : ℂ, ∀ F : Site → ℂ, F ≠ 0 →
        (∀ s, transfer ν 0 Δ (z + θ * Complex.I) F s = μ * F s) →
        ‖μ‖ < (leading z).re := by
  simp only [transfer_at_zero ν hν]
  exact ⟨⟨shape z, positive_line z, eigen z⟩, pressure_zero Δ z, twisted_eigen_bound z⟩

end Integral
section Paths
open MeasureTheory
variable {n : ℕ}

def simplex (σ : Fin n → Bool) : Set (Fin n → ℝ) :=
  {t | StrictMono t ∧ (∀ i, t i ∈ Set.Ioo (0:ℝ) 1) ∧
   total (List.ofFn (fun i => (t i, σ i))) = 0}

theorem measurable_simplex (σ : Fin n → Bool) : MeasurableSet (simplex σ) := by
  have eq : simplex σ = {t : Fin n → ℝ |
      (∀ i j, i < j → t i < t j) ∧ (∀ i, t i ∈ Set.Ioo (0:ℝ) 1) ∧
       (List.ofFn (fun i => if σ i then (1:ℤ) else -1)).sum = 0} := by
    ext t
    simp [simplex, StrictMono,total,List.map_ofFn,Function.comp_def,sign]
  rw [eq]
  simp only [Set.ofPred_and, Set.ofPred_forall]
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.const _))
  · refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i < j
    · simpa [hij] using measurableSet_lt (measurable_pi_apply i :
        Measurable (fun t : Fin n → ℝ => t i)) (measurable_pi_apply j)
    · simp [hij]
  · exact MeasurableSet.iInter (fun i => (measurable_pi_apply i) measurableSet_Ioo)

def fromTimes (σ : Fin n → Bool) (t : simplex σ) : Record where
  events := List.ofFn (fun i => (t.val i, σ i))
  increasing := List.pairwise_ofFn.mpr t.property.1
  times := List.forall_mem_ofFn_iff.mpr t.property.2.1
  balanced := t.property.2.2

theorem measurable_times (σ : Fin n → Bool) : Measurable (fromTimes σ) := by
  apply measurable_comap_iff.mpr
  apply Measurable.prodMk
  · simp [fromTimes]
  · apply Measurable.of_eval
    intro i
    by_cases hi : i < n
    · have he (t : simplex σ) :
          (recordCode (fromTimes σ t)).2 i = (t.val ⟨i,hi⟩, σ ⟨i,hi⟩) := by
        simp [recordCode,fromTimes,hi]
      change Measurable (fun t : simplex σ => (recordCode (fromTimes σ t)).2 i)
      simp only [he]
      exact ((measurable_pi_apply _).comp measurable_subtype_coe).prodMk measurable_const
    · have he (t : simplex σ) :
          (recordCode (fromTimes σ t)).2 i = (0,false) := by
        simp [recordCode,fromTimes,hi]
      change Measurable (fun t : simplex σ => (recordCode (fromTimes σ t)).2 i)
      simp only [he]
      exact measurable_const

/-- Lebesgue measure on each ordered simplex of a balanced sign list.
The zero-event term is kept separate. -/
def pathMeasure : Measure Record :=
  Measure.dirac empty + Measure.sum (fun n : ℕ =>
    Measure.sum (fun σ : Fin (n+1) → Bool =>
      (volume.comap (Subtype.val : simplex σ → Fin (n+1) → ℝ)).map (fromTimes σ)))

theorem empty_mass : pathMeasure {empty} = 1 := by
  have hempty (n : ℕ) (σ : Fin (n+1) → Bool) :
      (fromTimes σ) ⁻¹' ({empty} : Set Record) = ∅ := by
    ext t
    simp only [Set.mem_preimage, Set.mem_singleton_iff,Set.notMem_empty, iff_false]
    intro h
    have := congrArg (fun B => B.events.length) h
    simp [fromTimes,empty] at this
  simp only [pathMeasure, add_apply, Measure.dirac_apply_of_mem
    (Set.mem_singleton empty),Measure.sum_apply _ (measurableSet_singleton _),
    Measure.map_apply (measurable_times _) (measurableSet_singleton _),
    hempty, measure_empty, tsum_zero,add_zero]

theorem zero_coupling (Δ z : ℝ) :
    (∃ F : Site → ℂ, F ≠ 0 ∧ ∀ s, transfer pathMeasure 0 Δ z F s = leading z * F s) ∧
    pressure 0 Δ z = Real.log (leading z).re - z/2 ∧
    ∀ θ : ℝ, 0 < |θ| → |θ| ≤ Real.pi →
      ∀ μ : ℂ, ∀ F : Site → ℂ, F ≠ 0 →
        (∀ s, transfer pathMeasure 0 Δ (z + θ * Complex.I) F s = μ * F s) →
        ‖μ‖ < (leading z).re :=
  pressure_at_leading pathMeasure empty_mass Δ z

end Paths
end XXZ.AnnalsGibbs.Original
