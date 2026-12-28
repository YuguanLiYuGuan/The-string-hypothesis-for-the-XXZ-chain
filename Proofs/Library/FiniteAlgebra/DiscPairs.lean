import XXZ.Step36Pencil
import XXZ.Step22Trace
import XXZ.BetheJointEigenvalue
/-! Step 64, (16). Unordered pairs occur once in a Vandermonde,
twice in the determinant of its trace matrix. Use the existing
XXZ.Pencil.order_prod and Mathlib's Matrix.det_vandermonde. -/
noncomputable section
open Finset Filter Matrix
open scoped Topology
namespace XXZ.Step64.Disc
variable {n : ℕ} {ι : Type*} [DecidableEq ι] (p : Fin n → ι)

def fibre (y : ι) := univ.filter (fun i => p i = y)
def ordered := ∑ i, ((fibre p (p i)).card - 1)
def pairs := ∑ i, ∑ j ∈ Ioi i, if p j = p i then 1 else 0

theorem fibre_mem (y : ι) (i : Fin n) : i ∈ fibre p y ↔ p i = y := by simp [fibre]

theorem split (i : Fin n) :
    (∑ j ∈ Ioi i, if p j = p i then 1 else 0) +
    (∑ j ∈ Iio i, if p j = p i then 1 else 0) = (fibre p (p i)).card-1 := by
  simp only [←sum_filter,sum_const,smul_eq_mul,mul_one]
  let g := fun j => p j = p i
  have hd : Disjoint ((Ioi i).filter g) ((Iio i).filter g) := by
    simp only [disjoint_left,mem_filter,mem_Ioi,mem_Iio]
    exact fun _ h e => (lt_asymm h.1 e.1)
  have he : (Ioi i).filter g ∪ (Iio i).filter g = (fibre p (p i)).erase i := by
    ext j
    simp only [mem_union,mem_filter,g,mem_Ioi,mem_Iio,mem_erase,fibre_mem]
    exact ⟨fun h => h.elim (fun a => ⟨a.1.ne',a.2⟩) (fun a => ⟨a.1.ne,a.2⟩),
      fun h => (lt_or_gt_of_ne h.1).elim (fun e => .inr ⟨e,h.2⟩) (fun e => .inl ⟨e,h.2⟩)⟩
  rw [←card_union_of_disjoint hd,he,card_erase_of_mem ((fibre_mem p _ _).mpr rfl)]

theorem twice : 2*pairs p = ordered p := by
  have hm : pairs p = ∑ i, ∑ j ∈ Iio i, if p j = p i then 1 else 0 := by
    have he (i : Fin n) : Ioi i = univ.filter (fun j => i<j) := by ext; simp
    have hf (i : Fin n) : Iio i = univ.filter (fun j => j < i) := by ext; simp
    simp only [pairs,he,hf,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases q : p i=p j
    · simp only [q]
    · simp [q,Ne.symm q]
  rw [two_mul]
  unfold ordered
  simp_rw [←split p]
  rw [sum_add_distrib,←hm]
  rfl

variable {a : ℂ} {v : Fin n → ℂ → ℂ}
structure Separated (a : ℂ) (p : Fin n → ι) (v : Fin n → ℂ → ℂ) : Prop where
  regular : ∀ i, AnalyticAt ℂ (v i) a
  level : ∀ i j, v i a = v j a ↔ p i = p j
  linear : ∀ i j, i≠j → p i = p j → deriv (v i) a ≠ deriv (v j) a

theorem Separated.order (h : Separated a p v) {i j} (hij : i<j) :
    analyticOrderAt (fun z => v j z-v i z) a =
    ((if p j = p i then 1 else 0 : ℕ):ℕ∞) := by
  have ha := (h.regular j).sub (h.regular i)
  by_cases he : p j = p i
  · rw [ite_eq_left he,Nat.cast_one]
    apply ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (sub_eq_zero.mpr ((h.level _ _).mpr he))
    change deriv (fun z => v j z-v i z) a ≠ 0
    rw [deriv_fun_sub (h.regular j).differentiableAt (h.regular i).differentiableAt]
    exact sub_ne_zero.mpr (h.linear _ _ hij.ne' he)
  rw [ite_eq_right he,Nat.cast_zero]
  exact ha.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr (mt (h.level _ _).mp he))

def powers (v : Fin n → ℂ → ℂ) (z : ℂ) := vandermonde (fun i => v i z)

theorem Separated.powers_order (h : Separated a p v) :
    analyticOrderAt (fun z => (powers v z).det) a = (pairs p:ℕ∞) := by
  simp only [powers,det_vandermonde,pairs, Nat.cast_sum]
  have hf (i j : Fin n) : AnalyticAt ℂ (fun z => v j z-v i z) a :=
    (h.regular j).sub (h.regular i)
  rw [Pencil.order_prod univ (fun i _ => Finset.analyticAt_fun_prod (Ioi i)
    fun j _ => hf i j)]
  refine sum_congr rfl fun i _ => ?_
  rw [Pencil.order_prod (Ioi i) (fun j _ => hf i j)]
  exact sum_congr rfl fun j hj => h.order p (mem_Ioi.mp hj)

end XXZ.Step64.Disc

